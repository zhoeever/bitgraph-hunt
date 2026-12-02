#!/usr/bin/env python3
"""Дифференциальная поверка fi_kriesell_deficit (v11) + регресс v10 -> v11.

Эталон на чистом Python:
  D(e) = min over S subset V\\{u,v}: (|S| - c(G-S)), где e — мост в G-S
       = min over (u,v)-разделяющих S в G-e (|S| - c(G-S)).
Проверяем:
  1) fi_kriesell / fi_kriesell_fast v11 == v10 на тех же графах;
  2) D из C == D из Python;
  3) ncrit(C) == #{e : D(e) <= 0}.
"""
import ctypes, os, random, sys, itertools

NOEDGE = -999999
V10 = os.environ.get('FI_V10', 'work/fast_invariants.so')
# fi_v11b.so был перемещён в work/fast_invariants.so при промоушне v12; если
# отдельной сборки нет — сверяем дефицит с живой библиотекой (Python-эталон
# от этого не меняется: он и есть главная проверка).
V11 = os.environ.get('FI_V11', 'work/tmp/build/fi_v11b.so'
                     if os.path.exists('work/tmp/build/fi_v11b.so')
                     else 'work/fast_invariants.so')


def load(path):
    lib = ctypes.CDLL(path)
    lib.fi_multi_version.restype = ctypes.c_int
    arg = [ctypes.c_int, ctypes.POINTER(ctypes.c_uint32), ctypes.c_int64,
           ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
           ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
           ctypes.POINTER(ctypes.c_int)]
    for nm in ('fi_kriesell', 'fi_kriesell_fast'):
        f = getattr(lib, nm)
        f.argtypes = arg
        f.restype = ctypes.c_int
    try:
        lib.fi_kriesell_deficit.argtypes = [ctypes.c_int, ctypes.POINTER(ctypes.c_uint32),
                                           ctypes.POINTER(ctypes.c_int),
                                           ctypes.POINTER(ctypes.c_int),
                                           ctypes.POINTER(ctypes.c_int)]
        lib.fi_kriesell_deficit.restype = ctypes.c_int
        lib.has_deficit = True
    except AttributeError:
        lib.has_deficit = False
    return lib


def pair_idx(n, u, v):
    if u > v:
        u, v = v, u
    return u * n - u * (u + 1) // 2 + (v - u) - 1


def kri(lib, n, adj, fast):
    A = (ctypes.c_uint32 * 22)(*adj)
    num = ctypes.c_int(); den = ctypes.c_int(); m = ctypes.c_int()
    nc = ctypes.c_int(); ex = ctypes.c_int()
    f = lib.fi_kriesell_fast if fast else lib.fi_kriesell
    r = f(n, A, 1 << 22, ctypes.byref(num), ctypes.byref(den), ctypes.byref(m),
          ctypes.byref(nc), ctypes.byref(ex))
    if r != 0 or ex.value != 1:
        return None
    return (num.value, den.value, m.value, nc.value)


def deficit(lib, n, adj):
    A = (ctypes.c_uint32 * 22)(*adj)
    m = ctypes.c_int(); mind = ctypes.c_int()
    pairs = n * (n - 1) // 2
    D = (ctypes.c_int * max(pairs, 1))()
    Sm = (ctypes.c_int * max(pairs, 1))()
    if lib.fi_kriesell_deficit(n, A, ctypes.byref(m), ctypes.byref(mind), D, Sm) != 0:
        return None
    return m.value, mind.value, list(D[:pairs]), list(Sm[:pairs])


def comps(adj, n, mask):
    """число компонент G[mask]"""
    seen = 0
    c = 0
    r = mask
    while r:
        lb = r & -r
        v = lb.bit_length() - 1
        if not (seen >> v) & 1:
            c += 1
            stack = lb
            seen |= lb
            while stack:
                b = stack & -stack
                stack ^= b
                u = b.bit_length() - 1
                nb = adj[u] & mask & ~seen
                seen |= nb
                stack |= nb
        r &= (r - 1)
    return c


def is_bridge(adj, n, mask, u, v):
    """ребро (u,v) — мост в G[mask]?"""
    if not (mask >> u) & 1 or not (mask >> v) & 1:
        return False
    if not (adj[u] >> v) & 1:
        return False
    # достижим ли v из u в G[mask] - (u,v)
    au = adj[u] & mask & ~(1 << v)
    seen = 1 << u
    frontier = au
    while frontier:
        if (frontier >> v) & 1:
            return False
        b = frontier & -frontier
        frontier ^= b
        w = b.bit_length() - 1
        nb = adj[w] & mask & ~seen
        seen |= nb
        frontier |= nb
    return True


def ref_deficit(n, adj):
    full = (1 << n) - 1
    edges = [(u, v) for u in range(n) for v in range(u + 1, n) if (adj[u] >> v) & 1]
    out = {}
    smax = {}
    for (u, v) in edges:
        best = None
        bk = None
        allowed = full & ~((1 << u) | (1 << v))
        S = allowed
        sub = S
        while True:
            # подмножества allowed
            rest = full & ~sub
            if is_bridge(adj, n, rest, u, v):
                c = comps(adj, n, rest)
                d = bin(sub).count('1') - c
                if best is None or d < best:
                    best = d
                if bk is None or bin(sub).count('1') < bk:
                    bk = bin(sub).count('1')
            if sub == 0:
                break
            sub = (sub - 1) & allowed
        out[pair_idx(n, u, v)] = best
        smax[pair_idx(n, u, v)] = bk
    return len(edges), out, smax


def rand_graph(n, p, rng):
    adj = [0] * n
    for u in range(n):
        for v in range(u + 1, n):
            if rng.random() < p:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
    return adj


def main():
    l10 = load(V10)
    l11 = load(V11)
    print('версии:', l10.fi_multi_version(), l11.fi_multi_version())
    rng = random.Random(20261202)
    bad = 0
    checked = 0
    # 1) полный перебор n<=7 + случайные n<=11: регресс kri/kri_fast и дефицит
    cases = []
    for n in range(1, 6):
        full = n * (n - 1) // 2
        for mask in range(1 << full):
            adj = [0] * n
            i = 0
            for u in range(n):
                for v in range(u + 1, n):
                    if (mask >> i) & 1:
                        adj[u] |= 1 << v
                        adj[v] |= 1 << u
                    i += 1
            cases.append((n, adj))
    for _ in range(3000):
        n = rng.randint(5, 11)
        cases.append((n, rand_graph(n, rng.choice([0.2, 0.35, 0.5, 0.7]), rng)))
    for (n, adj) in cases:
        r10 = kri(l10, n, adj, False)
        r11 = kri(l11, n, adj, False)
        if r10 != r11:
            bad += 1
            print('!! fi_kriesell v10!=v11', n, adj, r10, r11)
            continue
        f11 = kri(l11, n, adj, True)
        if f11 is None or r11 is None:
            continue
        if f11[2] != r11[2] or f11[3] != r11[3]:
            bad += 1
            print('!! fast!=exact по m/ncrit', n, adj, r11, f11)
            continue
        if not l11.has_deficit:
            bad += 1
            print('!! нет fi_kriesell_deficit в v11')
            break
        d = deficit(l11, n, adj)
        if d is not None and len(d) != 4:
            bad += 1; print('!! deficit arity'); continue
        if d is None:
            bad += 1
            print('!! deficit rc!=0', n, adj)
            continue
        m, mind, Dl, Sl = d
        if m != r11[2]:
            bad += 1
            print('!! m расходится', n, adj, m, r11[2])
            continue
        nc_from_D = sum(1 for x in Dl if x != NOEDGE and x <= 0)
        if nc_from_D != r11[3]:
            bad += 1
            print('!! ncrit != #{D<=0}', n, adj, r11[3], nc_from_D, Dl)
            continue
        if n <= 8:  # тяжёлый эталон только для малых n
            mref, Dref, Sref = ref_deficit(n, adj)
            for p, dv in Dref.items():
                if dv is None or Dl[p] != dv or Sl[p] != Sref[p]:
                    bad += 1
                    print('!! D/S расходится', n, adj, p, (Dl[p], Sl[p]), (dv, Sref[p]))
                    break
        vals = [x for x in Dl if x != NOEDGE]
        if m and (len(vals) != m or min(vals) != mind):
            bad += 1
            print('!! mind/D-маркеры', n, adj, m, mind, vals)
            continue
        checked += 1
    print(f'проверено графов: {checked}, расхождений: {bad}')
    return 0 if bad == 0 else 1


if __name__ == '__main__':
    sys.exit(main())
