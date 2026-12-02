#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
work/kri_poolcheck.py — согласованность пула 2-сумм с классом geng.

Кэш kri_2sum.py содержит ВСЕ склейки (в том числе те, что дали графы с
шарниром: кусок-полюс может содержать мост внутри себя). Класс geng
-C -d3 -D3 (биконт-кубические) обязывает быть меньше. Проверка: число
биконт-графов в пуле должно совпасть с числом lambda<=2 графов из класса.

    python3 work/kri_poolcheck.py --pool work/tmp/2sum/n20.txt --class-lam2 101668
"""
import argparse
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import kriesell_geng as KG  # noqa: E402
from multi_hunt import Bundle  # noqa: E402


def cut_vertex(adj, n):
    """True, если есть шарнирная вершина (Tarjan)."""
    disc = [-1] * n
    low = [0] * n
    t = [0]

    def dfs(u, root):
        ch = 0
        disc[u] = low[u] = t[0]
        t[0] += 1
        m = adj[u]
        while m:
            v = (m & -m).bit_length() - 1
            m &= m - 1
            if disc[v] < 0:
                ch += 1
                if dfs(v, False):
                    return True
                if low[v] < low[u]:
                    low[u] = low[v]
                if not root and low[v] >= disc[u]:
                    return True
            elif disc[v] < disc[u]:
                if disc[v] < low[u]:
                    low[u] = disc[v]
        return root and ch > 1

    for r in range(n):
        if disc[r] < 0 and dfs(r, True):
            return True
    return False


# NOTE: «return root and ch > 1» — критерий «>1 ребенка в DFS-дереве» законен
# только для корня; для обычных вершин признаком шарнира является low[v] >=
# disc[u], а не число детей.


def components(adj, n):
    seen = 0
    c = 0
    for i in range(n):
        if (seen >> i) & 1:
            continue
        c += 1
        stack = [i]
        seen |= 1 << i
        while stack:
            u = stack.pop()
            m = adj[u] & ~seen
            while m:
                v = (m & -m).bit_length() - 1
                m &= m - 1
                seen |= 1 << v
                stack.append(v)
    return c


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--pool', default='work/tmp/2sum/n20.txt')
    ap.add_argument('--class-lam2', type=int, default=101668)
    ap.add_argument('--out', default='')
    a = ap.parse_args()
    forms = sorted(set(x.strip() for x in open(a.pool) if x.strip()))
    b = Bundle()
    t0 = time.time()
    st = {'pool_file': a.pool, 'distinct': len(forms), 'cubic': 0, 'conn': 0,
          'biconn': 0, 'with_cut': 0, 'disconn': 0, 'lam_hist': {},
          'noncubic': 0}
    for k, g6 in enumerate(forms):
        n = ord(g6[0]) - 63
        adj = KG.g6_decode(g6, n)
        d = KG.degrees(adj, n)
        if max(d) != 3 or min(d) != 3:
            st['noncubic'] += 1
            continue
        st['cubic'] += 1
        if components(adj, n) > 1:
            st['disconn'] += 1
            continue
        st['conn'] += 1
        if cut_vertex(adj, n):
            st['with_cut'] += 1
            continue
        st['biconn'] += 1
        lo = b.lambda_of(n, adj)
        if lo:
            st['lam_hist'][str(lo[0])] = st['lam_hist'].get(str(lo[0]), 0) + 1
        if (k + 1) % 25000 == 0:
            print('  ... %d/%d, биконт %d, с шарниром %d, %.0fs'
                  % (k + 1, len(forms), st['biconn'], st['with_cut'],
                     time.time() - t0), flush=True)
    st['seconds'] = round(time.time() - t0, 1)
    st['class_lambda2'] = a.class_lam2
    st['match'] = (st['biconn'] == a.class_lam2)
    print('[pool] различных форм: %d, кубических: %d, связных: %d'
          % (st['distinct'], st['cubic'], st['conn']))
    print('        биконт-графов: %d | с шарниром: %d | несвязных: %d | некубических: %d'
          % (st['biconn'], st['with_cut'], st['disconn'], st['noncubic']))
    print('        lambda у биконт-графов:', st['lam_hist'])
    print('        класс geng -C -d3 -D3 с lambda<=2: %d -> %s'
          % (a.class_lam2, 'СОВПАЛО' if st['match'] else 'РАСХОЖДЕНИЕ'))
    if a.out:
        tmp = a.out + '.tmp'
        with open(tmp, 'w') as f:
            json.dump(st, f, ensure_ascii=False, indent=1)
        os.replace(tmp, a.out)
        print('[out]', a.out)


if __name__ == '__main__':
    main()
