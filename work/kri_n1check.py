#!/usr/bin/env python3
'''Поверка леммы N1 (оценка сверху на дефицит через окрестности концов ребра).

  N1. S := (N(u) U N(v)) \\ {u,v}. Если |S| + 3 <= n (остаётся вершина вне
      {u,v} U S), то e — мост в G-S и
          D(e) <= deg(u) + deg(v) - |N(u) n N(v)| - 4.
      Иначе связность ничего не обещает, и берём тривиальную оценку
      D(e) <= deg(u) + deg(v) - |N(u) n N(v)| - 2.

Следствие для кубики (n >= 7, deg=3): D(e) <= 2 - общих соседей, т.е. maxD <= 2;
maxD <= 1, если каждое ребро в треугольнике. Именно это видно в гистограмме
work/tmp/kri_near_scan_n12_d34.json ({1: 5815, 2: 51230}, ни одного 0 или >=3).

Заодно проверяет второй, более сильный кандидат: D(e) <= |S| - c(G-S) по тому же S.
'''
import json, os, random, sys, time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import kriesell_geng as KG
import multi_hunt as MH

b = MH.Bundle()
assert b.has_deficit, 'нужна v11+'

rng = random.Random(20261202)
n = int(sys.argv[1]) if len(sys.argv) > 1 else 12
gargs = (sys.argv[2].split() if len(sys.argv) > 2 else ['-C', '-d3', '-D4']) + [str(n)]
LIMIT = int(sys.argv[3]) if len(sys.argv) > 3 else 3000

full = (1 << n) - 1
bad = 0
tight = 0
seen = 0
worst = []
t0 = time.time()
for s in KG.run_geng(gargs):
    adj = KG.g6_decode(s, n)
    d = b.deficit(n, adj)
    if d is None:
        continue
    m, mind, prof = d
    seen += 1
    mx = -9
    for (u, v), (D, smin) in prof.items():
        nu, nv = adj[u] & full, adj[v] & full
        deg_u = bin(nu).count('1')
        deg_v = bin(nv).count('1')
        common = bin(nu & nv).count('1')
        S = (nu | nv) & ~(1 << u) & ~(1 << v)
        sz = bin(S).count('1')
        slack = (bin(full & ~S & ~((1 << u) | (1 << v))).count('1') >= 1)
        bound = sz - 2 if slack else sz
        if D > bound:
            bad += 1
            if len(worst) < 5:
                worst.append([s, u, v, D, bound, sz, common])
        if D == bound:
            tight += 1
        if D > mx:
            mx = D
    if mx >= 3:
        worst.append(['maxD>=3', s, mx])
    if seen >= LIMIT:
        break
print(json.dumps({'n': n, 'graphs': seen, 'bound_violations': bad,
                  'tight_edges': tight, 'examples': worst[:8],
                  'seconds': round(time.time() - t0, 1)}, ensure_ascii=False, indent=1))
