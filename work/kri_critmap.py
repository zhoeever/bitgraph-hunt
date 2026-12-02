#!/usr/bin/env python3
"""Карта свидетелей критичности рёбер: ПОЧЕМУ покрытие ncrit/m упирается в ~0.5.

Честный критерий (тот же, что в fi_kriesell, но переписан независимо):
ребро e минимально 1-жёсткого связного G критично  <=>  существует S с
c(G-S) >= |S| и e — мост в G-S. Здесь для каждого ребра ищем НАИМЕНЬШИЙ |S|
такого свидетеля и печатаем распределение.

Зачем: если у кубических графов все критичные рёбра накрываются свидетелями
|S|<=2, то их число ограничено сверху числом 3-рёберных разрезов — и потолок
покрытия становится комбинаторной, а не вычислительной величиной. Это и есть
тот рычаг, которого не хватает до контрпримера Kriesell (гипотеза 208).

  python3 work/kri_critmap.py 'K?AE@aIKRWJ_'
  python3 work/kri_critmap.py --from work/tmp/kri_geng_n12_d34b.json --top 5
"""
import json
import os
import sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import kriesell_geng as KG          # noqa: E402
import multi_hunt as M              # noqa: E402


def comps_and_bridges(adj, n, S):
    """Компоненты G-S (списки масок) и мосты G-S как множества рёбер (u<<8|v)."""
    full = (1 << n) - 1
    rest = full & ~S
    seen = 0
    comps = []
    for s in range(n):
        if not (rest >> s) & 1 or (seen >> s) & 1:
            continue
        stack = [s]
        comp = 0
        seen |= 1 << s
        while stack:
            v = stack.pop()
            comp |= 1 << v
            nb = adj[v] & rest & ~seen
            while nb:
                w = (nb & -nb).bit_length() - 1
                nb &= nb - 1
                seen |= 1 << w
                stack.append(w)
        comps.append(comp)
    # мосты: итерационный Tarjan на G-S
    disc = {}
    low = {}
    bridges = set()
    timer = 0
    root_order = [v for v in range(n) if (rest >> v) & 1]
    for start in root_order:
        if start in disc:
            continue
        stack = [(start, -1, 0)]
        parent = {}
        order = []
        while stack:
            v, p, idx = stack[-1]
            if idx == 0:
                disc[v] = low[v] = timer
                timer += 1
                order.append(v)
            nb = [w for w in range(n) if (adj[v] >> w) & 1 and (rest >> w) & 1]
            advanced = False
            for i in range(idx, len(nb)):
                w = nb[i]
                if w == p:          # простые графы: кратных рёбер нет
                    continue
                if w in disc:
                    if w != p:
                        low[v] = min(low[v], disc[w])
                    continue
                parent[w] = v
                stack[-1] = (v, p, i + 1)
                stack.append((w, v, 0))
                advanced = True
                break
            if advanced:
                continue
            stack.pop()
            if p != -1:
                low[p] = min(low[p], low[v])
                if low[v] > disc[p]:
                    a, b = sorted((p, v))
                    bridges.add((a, b))
    return comps, bridges


def crit_map(adj, n, smax=None):
    """{ребро: минимальный |S|-свидетель} и распределение размеров."""
    full = (1 << n) - 1
    smax = n // 2 if smax is None else smax
    best = {}
    hist = Counter()
    covered_by_size = Counter()
    for S in range(full + 1):
        k = bin(S).count("1")
        if k > smax:
            continue
        rest = full & ~S
        if not rest:
            continue
        comps, bridges = comps_and_bridges(adj, n, S)
        c = len(comps)
        if c < k:
            continue
        for e in bridges:
            prev = best.get(e)
            if prev is None:
                best[e] = k
                hist[k] += 1
            elif k < prev:
                hist[prev] -= 1
                hist[k] += 1
                best[e] = k
        covered_by_size[k] += len(bridges)
    return best, hist, covered_by_size


def describe(adj, n, label=""):
    deg = [bin(x).count("1") for x in adj[:n]]
    m = sum(deg) // 2
    r = M.Bundle().kriesell(n, adj, node_limit=1 << 22)
    num, den, mc, ncrit, exact = r
    best, hist, cbs = crit_map(adj, n)
    print(f"--- {label} n={n} m={m} deg={sorted(deg)} τ={num}/{den} "
          f"ncrit(C)={ncrit} exact={exact}")
    print(f"    независимая карта: накрыто {len(best)} из {m} рёбер, "
          f"мин. размер свидетеля: {dict(sorted(hist.items()))}")
    print(f"    мостов с свидетелем |S|=k (с повторами): {dict(sorted(cbs.items()))}")
    return best, hist


def main(argv):
    if not argv:
        print(__doc__)
        return 1
    if argv[0] == "--from":
        d = json.load(open(argv[1]))
        n = int(d["n"])
        top = int(argv[argv.index("--top") + 1]) if "--top" in argv else 5
        rows = d.get("tau1_best_examples") or d.get("nearmiss_one_edge") or []
        if not rows:
            print("в файле нет сохранённых примеров")
            return 1
        for row in rows[:top]:
            if d.get("tau1_best_examples"):
                cov, miss, g6, adj, ndeg2 = row
                lab = f"cov{cov} miss{miss}"
            else:
                miss, mm, nc, g6, ndeg2, adj = row
                lab = f"miss{miss}"
            describe(adj, n, lab + " " + g6)
        return 0
    g6 = argv[0]
    adj = KG.g6_decode(g6, ord(g6[0]) - 63)
    describe(adj, len(adj), g6)
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
