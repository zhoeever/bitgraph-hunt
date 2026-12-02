#!/usr/bin/env python3
"""Быстрый точный тест минимальной 1-жёсткости (гипотеза 208, Kriesell).

Точный критерий (для связного G с tau(G) = 1):

    G-e НЕ 1-жёсткий  <=>  существует S subset V: e — мост в G-S и c(G-S) >= |S|.

Доказательство. c(G-e-S) <= c(G-S)+1, а нарушение 1-жёсткости для G-e это
c(G-e-S) > max(|S|,1).
  => ) Если e не мост в G-S, то c(G-e-S) = c(G-S). Нужно c(G-S) > max(|S|,1),
     но 1-жёсткость G даёт c(G-S) <= |S| при c(G-S) > 1 — противоречие.
     (c(G-S)=1 и |S|=0: тогда e не мост в G, т.е. G-e связен — тоже противоречие.)
  <= ) Если e мост в G-S, то c(G-e-S) = c(G-S)+1 > max(|S|,1) ровно тогда, когда
     c(G-S) >= |S|; при c(G-S)=1 и |S|=0 получаем 2 > 1 — условие c>=|S| верно.

Следствие: все «критические» рёбра собираются за ОДИН проход по 2^n подмножествам,
вместо m независимых полных расчётов жёсткости (стоимость m*2^n). Для n=16 это
в ~24 раза меньше работы, и именно это открывает охоту на n=18..20, где
teperешний mt1 не масштабируется.

Маска рёбер индексируется по возрастанию (u<v), u*n+v-линейно: берём порядок
itertools.combinations(range(n), 2), он совпадает с eidx ниже.
"""
from __future__ import annotations


def comps(R: int, adj: list[int]) -> list[int]:
    """Компоненты связности (битовые маски) в индуцированном подграфе G[R]."""
    out, rest = [], R
    while rest:
        s = rest & -rest
        comp, stack = s, s
        rest ^= s
        while stack:
            b = stack & -stack
            v = b.bit_length() - 1
            stack ^= b
            nb = adj[v] & R & ~comp
            if nb:
                comp |= nb
                stack |= nb
                rest &= ~nb
        out.append(comp)
    return out


def _bridges(R: int, adj: list[int], eidx: dict) -> set[int]:
    """Мосты в G[R] (Тарьян, рекурсия: n <= 22) как множество индексов рёбер."""
    disc, low, out = {}, {}, set()

    def dfs(u, parent):
        disc[u] = low[u] = len(disc)
        nb = adj[u] & R
        while nb:
            b = nb & -nb
            nb ^= b
            v = b.bit_length() - 1
            if v == parent:
                continue
            if v in disc:
                if disc[v] < low[u]:
                    low[u] = disc[v]
            else:
                dfs(v, u)
                if low[v] < low[u]:
                    low[u] = low[v]
                if low[v] > disc[u]:
                    out.add(eidx[(u, v) if u < v else (v, u)])
        return None

    for c in comps(R, adj):
        root = (c & -c).bit_length() - 1
        if root not in disc:
            dfs(root, -1)
    return out


def edge_index(n: int, adj: list[int]) -> dict:
    """(u,v) -> индекс ребра; порядок — lex по (u,v), u<v."""
    idx = {}
    k = 0
    for u in range(n):
        row = adj[u] >> (u + 1)
        for j in range(n - u - 1):
            if (row >> j) & 1:
                idx[(u, u + 1 + j)] = k
                k += 1
    return idx


def coverage(n: int, adj: list[int], smax: int | None = None,
             node_limit: int = 1 << 24):
    """Один проход по всем S: вернуть (mask рёбер-критиков, число tight-множеств,
    число просмотренных подмножеств, был ли обрезан перебор)."""
    full = (1 << n) - 1
    eidx = edge_index(n, adj)
    m = len(eidx)
    cov, tight, seen = 0, 0, 0
    cut = False
    for S in range(full + 1):
        if node_limit and seen >= node_limit:
            cut = True
            break
        seen += 1
        k = S.bit_count() if hasattr(int, "bit_count") else bin(S).count("1")
        if smax is not None and k > smax:
            continue
        R = full ^ S
        if not R:
            continue
        cs = comps(R, adj)
        if len(cs) >= k:
            tight += 1
            for e in _bridges(R, adj, eidx):
                cov |= 1 << e
    return cov, m, tight, seen, cut


def mt1_fast(n: int, adj: list[int], smax: int | None = None,
             node_limit: int = 1 << 24):
    """True/False — все рёбра критичны; None — перебор обрезан, вывод не доказан."""
    cov, m, tight, seen, cut = coverage(n, adj, smax, node_limit)
    if cut:
        return None, m, tight, seen
    return cov == (1 << m) - 1, m, tight, seen


if __name__ == "__main__":
    import sys, os
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import itertools
    # самопроверка на циклах: C_n минимально 1-жёсток, все рёбра — мосты при |S|=1
    for n in (5, 6, 8):
        a = [0] * n
        for i in range(n):
            a[i] |= 1 << ((i + 1) % n)
            a[(i + 1) % n] |= 1 << i
        print(n, mt1_fast(n, a))
