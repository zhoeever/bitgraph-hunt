#!/usr/bin/env python3
"""Дифференциальный валидатор v13 fi_tight (лемма T).

Лемма T: для 1-упорядоченного G ребро критично <=> оно мост в G-S для тугого S
(c(G-S)=|S|), либо мост самого G. Значит ncrit из fi_tight обязан совпасть с
ncrit из fi_kriesell_fast (v10) и с числом рёбер D(e)<=0 из fi_kriesell_deficit
(v11) — НО только на 1-упорядоченных графах (в остальных предпосылки нет).

Заодно снимает статистику по тугим наборам (число, размеры) — это и есть
«механизмы минимальности».

Запуск:  python3 work/kri_tightcheck.py [lib] [--seed N] [--maxn 10]
"""
import os
import random
import sys

import ctypes

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import kriesell_geng as KG  # noqa: E402

LIB = sys.argv[1] if len(sys.argv) > 1 and not sys.argv[1].startswith('-') \
    else 'work/tmp/build/fi_v13.so'
MAXN = 10
if '--maxn' in sys.argv:
    MAXN = int(sys.argv[sys.argv.index('--maxn') + 1])


def main():
    lib = ctypes.CDLL(LIB)
    lib.fi_multi_version.restype = ctypes.c_int
    for f in ('fi_tight',):
        getattr(lib, f)
    lib.fi_tight.argtypes = [ctypes.c_int, ctypes.POINTER(ctypes.c_uint32),
                             ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
                             ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
                             ctypes.c_int]
    lib.fi_tight.restype = ctypes.c_int
    have_s = hasattr(lib, 'fi_tight_s')
    if have_s:
        lib.fi_tight_s.argtypes = [ctypes.c_int, ctypes.POINTER(ctypes.c_uint32),
                                   ctypes.c_int, ctypes.POINTER(ctypes.c_int),
                                   ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
                                   ctypes.POINTER(ctypes.c_int), ctypes.c_int,
                                   ctypes.POINTER(ctypes.c_uint64)]
        lib.fi_tight_s.restype = ctypes.c_int
    print('версия библиотеки:', lib.fi_multi_version(), '| fi_tight_s:', have_s)

    import multi_hunt as MH
    B = MH.Bundle(LIB)
    assert B.has_kriesell_fast and B.has_deficit, 'v13-либа обязана нести v10+v11'

    seed = 20261202
    if '--seed' in sys.argv:
        seed = int(sys.argv[sys.argv.index('--seed') + 1])
    rng = random.Random(seed)

    HMAX = 24
    hist = [0] * HMAX
    SCRN, LOSS, TOT5 = {}, {}, {}
    tot = tight_ok = tough_n = 0
    bad = []

    def tight(n, adj):
        buf = (ctypes.c_uint32 * n)(*adj)
        m = ctypes.c_int(0)
        nc = ctypes.c_int(0)
        nt = ctypes.c_int(0)
        hh = (ctypes.c_int * HMAX)()
        if lib.fi_tight(n, buf, ctypes.byref(m), ctypes.byref(nc),
                        ctypes.byref(nt), hh, HMAX) != 0:
            return None
        return int(m.value), int(nc.value), int(nt.value), [int(x) for x in hh]

    def tight_s(n, adj, smax):
        buf = (ctypes.c_uint32 * n)(*adj)
        m = ctypes.c_int(0)
        nc = ctypes.c_int(0)
        nt = ctypes.c_int(0)
        hh = (ctypes.c_int * HMAX)()
        cov = (ctypes.c_uint64 * 4)()
        if lib.fi_tight_s(n, buf, smax, ctypes.byref(m), ctypes.byref(nc),
                          ctypes.byref(nt), hh, HMAX, cov) != 0:
            return None
        return int(m.value), int(nc.value), int(nt.value), [int(x) for x in hh]

    def check_one(n, adj):
        nonlocal tot, tight_ok, tough_n
        r = B.kriesell(n, adj, node_limit=1 << 22, fast=True)
        t = tight(n, adj)
        if r is None or t is None:
            return
        num, den, m, ncrit, ex = r
        m2, nct, nts, hh = t
        tot += 1
        if m != m2:
            bad.append(('m', n, m, m2, KG.g6_encode(n, adj) if hasattr(KG, 'g6_encode') else ''))
            return
        is_tough = den and num >= den
        d = B.deficit(n, adj)
        ncd = sum(1 for (D, _s) in d[2].values() if D <= 0) if d else -1
        if ncd != ncrit:
            bad.append(('ncrit_vs_deficit', n, ncrit, ncd, ''))
            return
        if is_tough:
            tough_n += 1
            if nct != ncrit:
                bad.append(('TIGHT vs ORACLE (tau>=1)!!', n, ncrit, nct, ''))
                return
            # лемма T требует равенства именно на 1-упорядоченных
            tight_ok += 1
            for i, v in enumerate(hh):
                if v:
                    hist[i] += 1
        else:
            # вне предпосылки равенства не ждём, но tight-покрытие не может
            # превышать настоящий ncrit: каждый тугий свидетель честный
            if nct > ncrit:
                bad.append(('tight > oracle вне 1-упорядоченности', n, ncrit, nct, ''))
                return
            tight_ok += 1
        if have_s:
            prev = -1
            for smax in sorted({1, 2, 3, 4, n - 1}):
                if smax < 1 or smax > n - 1:
                    continue
                ts = tight_s(n, adj, smax)
                if ts is None:
                    bad.append(('tight_s rc', n, smax, 0, ''))
                    return
                if ts[0] != m:
                    bad.append(('tight_s m', n, m, ts[0], str(smax)))
                    return
                if ts[1] < prev:
                    bad.append(('tight_s не монотонен', n, prev, ts[1], str(smax)))
                    return
                prev = ts[1]
                if ts[1] > nct:
                    bad.append(('tight_s > full', n, nct, ts[1], str(smax)))
                    return
                if smax >= n - 1 and ts[1] != nct:
                    bad.append(('GOSEPER != полному перебору', n, nct, ts[1], str(smax)))
                    return
                if is_tough and nct == ncrit:
                    key = smax if smax <= 4 else 5
                    SCRN[key] = SCRN.get(key, 0) + (1 if ts[1] == ncrit else 0)
                    LOSS[key] = LOSS.get(key, 0) + max(0, ncrit - ts[1])
                    TOT5[key] = TOT5.get(key, 0) + 1

    # 1) все графы n <= 6 (включая несвязные и с мостами)
    import itertools
    for n in range(1, 7):
        verts = list(range(n))
        pairs = [(u, v) for u in verts for v in verts if u < v]
        for k in range(1 << len(pairs)):
            if len(pairs) > 12 and k >= 4000:
                break
            adj = [0] * n
            for i, (u, v) in enumerate(pairs):
                if (k >> i) & 1:
                    adj[u] |= 1 << v
                    adj[v] |= 1 << u
            check_one(n, adj)
    print('[brute] после полного перебора n<=6:', tot)

    # 2) geng: связные n<=8, двусвязные d3 n<=10, кубические n<=10, случайные
    specs = [['-c', '8'], ['-C', '9'], ['-C', '-d3', '10'], ['-C', '-d3', '-D3', '10'],
             ['-C', '-d2', '9'], ['-t', '-C', '8']]
    for sp in specs:
        cnt = 0
        for g6 in KG.run_geng(sp):
            n = ord(g6[0]) - 63
            adj = KG.g6_decode(g6, n)
            check_one(n, adj)
            cnt += 1
            if cnt >= 6000:
                break
        print('[geng %-18s] %d графов, всего %d' % (' '.join(sp), cnt, tot))

    for trial in range(4000):
        n = rng.randint(7, min(12, MAXN + 2))
        p = rng.choice([0.2, 0.3, 0.4, 0.5, 0.7])
        adj = [0] * n
        for u in range(n):
            for v in range(u + 1, n):
                if rng.random() < p:
                    adj[u] |= 1 << v
                    adj[v] |= 1 << u
        check_one(n, adj)
    print('[random] всего проверено:', tot)

    print('\n=== ИТОГ ===')
    print('проверено графов : %d (1-упорядоченных %d)' % (tot, tough_n))
    print('совпадений леммы T с оракулом: %d' % tight_ok)
    print('РАСХОЖДЕНИЙ      : %d' % len(bad))
    for b in bad[:15]:
        print('  !!', b)
    print('\nдоля графов (tau>=1), имеющих тугий набор размера k:')
    for i in range(len(hist)):
        if hist[i]:
            print('  |S|=%-2d %7d  (%.1f%%)' % (i, hist[i], 100.0 * hist[i] / max(tough_n, 1)))
    print('\nэкранирующий проход fi_tight_s(|S| <= smax) на 1-упорядоченных с ncrit=cov:')
    NAME = {1: '|S|<=1', 2: '|S|<=2', 3: '|S|<=3', 4: '|S|<=4', 5: 'все S'}
    for k in sorted(SCRN):
        print('  %-8s точен на %6d/%6d (%.2f%%), суммарный недобор рёбер %d'
              % (NAME.get(k, k), SCRN[k], TOT5[k], 100.0 * SCRN[k] / max(TOT5[k], 1), LOSS[k]))
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
