#!/usr/bin/env python3
"""Насколько точен и быстр экран fi_tight_s(|S|<=smax) на БОЛЬШИХ классах.

Точный оракул стоит 2^n; экран — C(n,<=smax). Смысл экрана: сертификат
контрпримера (ncrit==m) он даёт полностью, а вот «недобор» по критичным рёбрам
надо измерить именно на тех классах, где ищется контрпример (двусвязные,
delta>=3). Заодно снимается время: если экран в 50 раз быстрее и теряет 1.5%
критичных рёбер, то для n>=16 им можно фильтровать поток, а 2^n звать только
по кандидатам и по потерянным рёбрам.

Запуск: python3 work/kri_screencheck.py --n 14 "-C -d3 -D3" [--smax 3] [--limit N]
"""
import argparse
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import kriesell_geng as KG  # noqa: E402
import multi_hunt as MH  # noqa: E402


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('spec', nargs='*', default=['-C', '-d3', '-D3', '14'])
    ap.add_argument('--n', type=int, default=0)
    ap.add_argument('--smax', type=int, default=3)
    ap.add_argument('--limit', type=int, default=0)
    a = ap.parse_args()
    gargs = list(a.spec)
    n = a.n or int(gargs[-1])
    gargs = gargs[:-1] + [str(n)] if not gargs[-1].isdigit() else gargs

    b = MH.Bundle(os.path.join(KG.HERE, 'fast_invariants.so'))
    assert b.has_tight_s, 'нужен v14'
    st = dict(n=n, smax=a.smax, scanned=0, tough=0, tau1=0, eq=0, lt=0,
              lost_edges=0, crit_edges=0, cert=0, screen_only_mt1=0)
    t_s = t_e = 0.0
    worst = []
    t0 = time.time()
    for g6 in KG.run_geng(gargs):
        nn = ord(g6[0]) - 63
        adj = KG.g6_decode(g6, nn)
        ts0 = time.perf_counter()
        sc = b.tight_screen(nn, adj, a.smax)
        ts1 = time.perf_counter()
        r = b.kriesell(nn, adj, node_limit=1 << 22, fast=True)
        ts2 = time.perf_counter()
        t_s += ts1 - ts0
        t_e += ts2 - ts1
        num, den, m, ncrit, ex = r
        m2, ncs, nts, hist, cov = sc
        st['scanned'] += 1
        if ncs > ncrit:
            print('!! экран ЗАВЫСИЛ', g6, ncs, ncrit)
            return 1
        if den and num >= den:
            st['tough'] += 1
            st['eq'] += (ncs == ncrit)
            st['lt'] += (ncs < ncrit)
            st['lost_edges'] += ncrit - ncs
            st['crit_edges'] += ncrit
            if num == den:
                st['tau1'] += 1
                if ncrit == m:
                    st['cert'] += 1
                if ncs == m:
                    st['screen_only_mt1'] += 1
        if ncs < ncrit and st['scanned'] < 10 ** 9:
            worst.append((ncrit - ncs, m, ncrit, ncs, g6))
        if a.limit and st['scanned'] >= a.limit:
            break
    worst.sort(reverse=True)
    st['worst'] = worst[:8]
    st['seconds'] = round(time.time() - t0, 1)
    st['screen_us'] = round(1e6 * t_s / max(st['scanned'], 1), 1)
    st['exact_us'] = round(1e6 * t_e / max(st['scanned'], 1), 1)
    st['speedup'] = round(t_e / t_s, 1) if t_s else 0
    import json
    print(json.dumps(st, ensure_ascii=False, indent=1))
    return 0


if __name__ == '__main__':
    sys.exit(main())
