#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
work/check_invariants.py — валидация точного ядра инвариантов hunter.py.

Для ВСЕХ графов на n <= 6 вершинах (2^(n(n-1)/2) штук) сравнивает hunter.evaluate
с наивным эталоном (BFS по спискам + полный перебор всех 2^n подмножеств).
Дополнительно: на случайных графах n = 7..10 — сравнение с эталоном и проверка,
что у связных графов меньших n контрпримеров к «gamma <= rad» нет.

Только стандартная библиотека. Ничего не пишет вне work/.
"""
import itertools
import random
import sys
import os

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from hunter import Graph, evaluate  # noqa: E402


def ref_invariants(n, edges):
    """Эталон в лоб: словарь смежности, BFS, полный перебор подмножеств."""
    nb = [set() for _ in range(n)]
    for u, v in edges:
        nb[u].add(v)
        nb[v].add(u)

    def bfs(src):
        dist = {src: 0}
        frontier = [src]
        while frontier:
            nxt = []
            for x in frontier:
                for y in nb[x]:
                    if y not in dist:
                        dist[y] = dist[x] + 1
                        nxt.append(y)
            frontier = nxt
        return dist

    dists = [bfs(s) for s in range(n)]
    conn = all(len(d) == n for d in dists)
    if not conn:
        return None
    ecc = [max(d.values()) for d in dists]
    rad, diam = min(ecc), max(ecc)
    gamma = None
    for k in range(0, n + 1):
        for comb in itertools.combinations(range(n), k):
            covered = set(comb)
            for x in comb:
                covered |= nb[x]
            if len(covered) == n:
                gamma = k
                break
        if gamma is not None:
            break
    return {"connected": True, "rad": rad, "diam": diam, "gamma": gamma}


def all_graphs(n):
    pairs = list(itertools.combinations(range(n), 2))
    for bits in range(1 << len(pairs)):
        yield [pairs[i] for i in range(len(pairs)) if (bits >> i) & 1]


def check_exhaustive(nmax=6):
    total_ce = 0
    total_bad = 0
    for n in range(1, nmax + 1):
        bad = 0
        conn_cnt = 0
        ce = 0
        for edges in all_graphs(n):
            g = Graph.from_edges(n, edges)
            inv = evaluate(g)
            ref = ref_invariants(n, edges)
            if ref is None:
                if inv["connected"]:
                    bad += 1
                continue
            conn_cnt += 1
            if (inv["rad"] != ref["rad"] or inv["diam"] != ref["diam"]
                    or inv["gamma"] != ref["gamma"]):
                bad += 1
                if bad <= 3:
                    print(f"  РАСХОЖДЕНИЕ n={n} edges={edges}: "
                          f"hunter rad={inv['rad']} diam={inv['diam']} gamma={inv['gamma']} / "
                          f"эталон rad={ref['rad']} diam={ref['diam']} gamma={ref['gamma']}")
            if ref["gamma"] > ref["rad"]:
                ce += 1
        total_ce += ce
        total_bad += bad
        note = "  (вырождённый случай: rad=0, gamma=1)" if n == 1 else ""
        print(f"  n={n}: связных {conn_cnt}, расхождений с эталоном {bad}, "
              f"контрпримеров {ce}{note}")
    return total_ce, total_bad


def check_random(n, trials, rng):
    pairs = list(itertools.combinations(range(n), 2))
    bad = 0
    conn = 0
    for _ in range(trials):
        p = rng.random()
        edges = [pr for pr in pairs if rng.random() < p]
        g = Graph.from_edges(n, edges)
        inv = evaluate(g)
        ref = ref_invariants(n, edges)
        if ref is None:
            if inv["connected"]:
                bad += 1
            continue
        conn += 1
        if (inv["rad"], inv["diam"], inv["gamma"]) != (ref["rad"], ref["diam"], ref["gamma"]):
            bad += 1
            print(f"  РАСХОЖДЕНИЕ n={n} p={p:.2f} m={len(edges)}: "
                  f"{(inv['rad'], inv['diam'], inv['gamma'])} vs "
                  f"{(ref['rad'], ref['diam'], ref['gamma'])}")
    return conn, bad


def check_packing_soundness(n, trials, rng):
    """2-упаковка из hunter.packing действительно даёт gamma >= |packing|."""
    pairs = list(itertools.combinations(range(n), 2))
    bad = 0
    for _ in range(trials):
        edges = [pr for pr in pairs if rng.random() < 0.25]
        g = Graph.from_edges(n, edges)
        inv = evaluate(g)
        pk = inv["packing3"]
        if pk and inv["gamma"] is not None and inv["gamma"] < len(pk):
            bad += 1
            print(f"  УПАКОВКА НЕВЕРНА n={n}: |pk|={len(pk)} gamma={inv['gamma']}")
        # независимая перепроверка условия «расстояния >= 3»
        if pk:
            nb = [set() for _ in range(n)]
            for u, v in edges:
                nb[u].add(v)
                nb[v].add(u)
            for a, b in itertools.combinations(pk, 2):
                if b in nb[a] or (nb[a] & nb[b]):
                    bad += 1
                    print(f"  УПАКОВКА НЕ 2-УПАКОВКА: пара {a},{b}")
    return bad


def main():
    rng = random.Random(7)
    print("Исчерпывающая проверка всех графов n <= 6:")
    ce, bad6 = check_exhaustive(6)
    print(f"\n  контрпримеров среди всех графов n<=6: {ce} "
          f"(это ожидаемо: гипотеза ложна; минимальный порядок n=6)")
    bad_total = bad6
    print("\nСлучайные графы n = 7..10 (эталонный перебор ещё терпим):")
    for n in (7, 8, 9, 10):
        conn, bad = check_random(n, 120, rng)
        bad_total += bad
        print(f"  n={n}: связных {conn}/120, расхождений {bad}")
    print("\nКорректность сертификата 2-упаковки:")
    for n in (8, 10, 12):
        bad = check_packing_soundness(n, 150, rng)
        bad_total += bad
        print(f"  n={n}: нарушений {bad}")
    # Критерий корректности ядра — расхождения с независимым эталоном, а не
    # наличие контрпримеров (гипотеза ложна, они обязаны существовать).
    print("\nИТОГ:", "OK — ядро совпадает с эталоном, расхождений 0" if bad_total == 0
          else f"РАСХОЖДЕНИЯ С ЭТАЛОНОМ: {bad_total}")
    return 0 if bad_total == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
