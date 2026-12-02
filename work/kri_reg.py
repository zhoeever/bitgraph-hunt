#!/usr/bin/env python3
"""kri_reg.py — структурная проверка леммы о регулярных графах (гипотеза 208).

Черновик леммы:
  Пусть G — r-регулярный, r >= 3, с lambda(G) = r (максимальная рёберная связность).
  Если tau(G) = 1, то ни одно ребро G не критично, значит G не минимально 1-жёсток.
  Доказательство: пусть e=uv критично через свидетель S: c(G-S) >= |S| = k и e — мост
  в G-S. Так как tau(G)=1, то на самом деле c(G-S) = k (иначе tau<1). Каждая компонента
  X_i графа G-S — непустое собственное множество вершин, поэтому |delta(X_i)| >= lambda = r.
  Сумма |delta(X_i)| = r|S| - 2e(S) <= r|S| = rk. Значит e(S)=0 и |delta(X_i)| = r для всех i.
  Компонента W, содержащая u и v, после удаления e распадается на A и B; тогда
  delta(A) = e(A,S) + 1 >= r => e(A,S) >= r-1, аналогично e(B,S) >= r-1, а
  |delta(W)| = e(A,S) + e(B,S) >= 2r-2 > r при r >= 3 — противоречие.

Следствие для поиска: кубический контрпример обязан иметь 2-рёберный разрез (lambda=2),
квартичный — 3- или 4-рёберный разрез меньшей мощности, и т.д. Для r-регулярных графов
lambda = r выполнено очень часто (все вершинно-транзитивные, почти все случайные).

Проверка lambda для кубических бесмостиковых графов: lambda <= 2 тогда и только тогда,
когда найдётся ребро f, после удаления которого в G-f появляется мост.

Эмпирическая гипотеза, которую тоже замеряем: для кубических tau==1 графов
ncrit <= n - 4 (тогда минимальность невозможна, ибо m = 3n/2 > n-4).

Запуск:
  python3 work/kri_reg.py --n 16 --reg 3
  python3 work/kri_reg.py --random-regular 24 --reg 3 --trials 80
"""
from __future__ import annotations

import argparse
import json
import os
import random
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
GENG = os.path.join(HERE, "research", "nauty2_9_3", "geng")
import kriesell_geng as KG  # переиспользуем проверенный декодер graph6


def has_bridge(adj, n) -> bool:
    """Есть ли мост в G (классический Тарьян, рекурсивно: n <= 32)."""
    sys.setrecursionlimit(10000)
    full = (1 << n) - 1
    tin = [-1] * n
    low = [0] * n
    timer = 0

    def dfs(u, p):
        nonlocal timer
        tin[u] = low[u] = timer
        timer += 1
        nb = adj[u] & full
        while nb:
            b = nb & -nb
            nb ^= b
            v = b.bit_length() - 1
            if v == p:
                continue
            if tin[v] >= 0:
                if tin[v] < low[u]:
                    low[u] = tin[v]
            else:
                if dfs(v, u):
                    return True
                if low[v] < low[u]:
                    low[u] = low[v]
                if low[v] > tin[u]:
                    return True
        return False

    for s in range(n):
        if (full >> s) & 1 and tin[s] < 0:
            if dfs(s, -1):
                return True
    return False


def has_two_edge_cut(adj, n) -> bool:
    """lambda(G) <= 2 для кубического бесмостикового графа."""
    for u in range(n):
        nb = adj[u] & ~((1 << (u + 1)) - 1)
        while nb:
            b = nb & -nb
            nb ^= b
            v = b.bit_length() - 1
            tmp = list(adj)
            tmp[u] &= ~(1 << v)
            tmp[v] &= ~(1 << u)
            if has_bridge(tmp, n):
                return True
    return False


def analyse(b, n, reg, graphs_iter, a):
    st = {"n": n, "reg": reg, "scanned": 0, "tau1": 0, "ec_checked": 0,
          "lam_full": 0, "lam_low": 0, "lamfull_ncrit_nonzero": 0,
          "lamfull_max_ncrit": 0, "lam_low_max_ncrit": 0,
          "max_ncrit": 0, "max_cov": -1, "mt1": 0, "over_n_minus_4": 0,
          "worst_lamfull": None, "best": None}
    t0 = time.time()
    for s in graphs_iter:
        st["scanned"] += 1
        adj = KG.g6_decode(s, n)
        r = b.kriesell(n, adj, node_limit=1 << 20)
        if r is None:
            st.setdefault("rc_bad", 0)
            st["rc_bad"] += 1
            continue
        num, den, m, ncrit, exact = r
        if not (den and num == den):
            continue
        st["tau1"] += 1
        cov = (ncrit * 1000) // m if m else -1
        if cov > st["max_cov"]:
            st["max_cov"] = cov
            st["best"] = [cov, ncrit, m, s]
        if ncrit > st["max_ncrit"]:
            st["max_ncrit"] = ncrit
        if ncrit > n - 4:
            st["over_n_minus_4"] += 1
        if ncrit == m:
            st["mt1"] += 1
        if st["tau1"] % a.ec_every == 0:
            low = has_two_edge_cut(adj, n) if reg == 3 else None
            st["ec_checked"] += 1
            if low is True:
                st["lam_low"] += 1
                if ncrit > st["lam_low_max_ncrit"]:
                    st["lam_low_max_ncrit"] = ncrit
            elif low is False:
                st["lam_full"] += 1
                if ncrit > st["lamfull_max_ncrit"]:
                    st["lamfull_max_ncrit"] = ncrit
                if ncrit:
                    st["lamfull_ncrit_nonzero"] += 1
                    if st["worst_lamfull"] is None or ncrit > st["worst_lamfull"][0]:
                        st["worst_lamfull"] = [ncrit, m, s, list(adj)]
        if a.limit and st["scanned"] >= a.limit:
            break
    st["seconds"] = round(time.time() - t0, 1)
    return st


def geng_stream(n, reg, a):
    gargs = [GENG, "-q"]
    if a.biconn:
        gargs.append("-C")
    gargs.append(f"-d{reg}")
    gargs.append(f"-D{reg}")
    gargs.append(str(n))
    p = subprocess.Popen(gargs, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                         text=True, bufsize=1 << 20)
    assert p.stdout is not None
    for line in p.stdout:
        s = line.strip()
        if s and not s.startswith(">"):
            yield s
    p.wait()


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, default=16)
    ap.add_argument("--reg", type=int, default=3)
    ap.add_argument("--biconn", action="store_true", default=True)
    ap.add_argument("--ec-every", type=int, default=1)
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--random-regular", type=int, default=0,
                    help="не перебор, а N случайных r-регулярных графов порядка этого n")
    ap.add_argument("--trials", type=int, default=60)
    ap.add_argument("--seed", type=int, default=11)
    ap.add_argument("--out", default="")
    a = ap.parse_args()
    import multi_hunt as M
    b = M.Bundle()
    if a.random_regular:
        n = a.random_regular
        rng = random.Random(a.seed)
        outs = []
        tries = 0
        got = 0
        while got < a.trials and tries < a.trials * 200:
            tries += 1
            g = M.rand_regular(n, a.reg, rng)
            if not g:
                continue
            outs.append(encode_g6(g, n))
            got += 1
        st = analyse(b, n, a.reg, outs, a)
        st["mode"] = "random"
        st["tries"] = tries
    else:
        st = analyse(b, a.n, a.reg, geng_stream(a.n, a.reg, a), a)
        st["mode"] = "geng"
    print(json.dumps(st, ensure_ascii=False, indent=1))
    if a.out:
        d = os.path.dirname(os.path.abspath(a.out))
        if d:
            os.makedirs(d, exist_ok=True)
        with open(a.out, "w") as f:
            json.dump(st, f, ensure_ascii=False)
    return 0


def encode_g6(adj, n) -> str:
    bits = []
    for i in range(n):
        for j in range(i + 1, n):
            bits.append(1 if (adj[i] >> j) & 1 else 0)
    while len(bits) % 6:
        bits.append(0)
    out = [chr(63 + sum(bits[6 * k + j] << (5 - j) for j in range(6))) for k in range(len(bits) // 6)]
    if n < 64:
        pre = chr(63 + n)
    elif n < 256:
        pre = chr(63) + chr(63 + (n >> 16)) + chr(63 + ((n >> 8) & 255)) + chr(63 + (n & 255))
    else:
        pre = chr(62) + chr(63 + (n >> 24)) + chr(63 + ((n >> 16) & 255)) + chr(63 + ((n >> 8) & 255)) + chr(63 + (n & 255))
    return pre + "".join(out)


if __name__ == "__main__":
    raise SystemExit(main())
