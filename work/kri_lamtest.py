#!/usr/bin/env python3
"""kri_lamtest.py — проверка общего (не только кубического) утверждения

    tau(G)=1 и lambda(G) = delta(G)  =>  ни одно ребро не критично.

Контрапозиция считается дешевле: среди графов с ncrit>0 всегда ли lambda < delta?
lambda считается точно перебором разрезов cut(U)=|E(U,V-U)| по всем 0<U<V
(достаточно U, содержащих вершину 0).

Кроме того отдельно собирается распределение ncrit при lambda<delta и проверка
эмпирической границы ncrit <= n-4 (на n=18 кубика она дала первое исключение).
"""
from __future__ import annotations

import argparse
import ctypes
import itertools
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import kriesell_geng as KG  # noqa: E402
import multi_hunt as M  # noqa: E402


def popc(x: int) -> int:
    return bin(x).count("1")


def edge_connectivity(adj, n):
    full = (1 << n) - 1
    cut = [0] * (1 << n)
    best = None
    for mask in range(1, 1 << n):
        lb = mask & -mask
        v = lb.bit_length() - 1
        prev = mask ^ lb
        c = cut[prev] + popc(adj[v]) - 2 * popc(adj[v] & prev)
        cut[mask] = c
        # разрез симметричен: U и V-U дают одно число, берём U с вершиной 0
        if not (mask & 1) or mask == full:
            continue
        if best is None or c < best:
            best = c
    return best


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, required=True)
    ap.add_argument("--min-deg", type=int, default=3)
    ap.add_argument("--max-deg", type=int, default=0)
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--sample-lam", type=int, default=101,
                    help="каждый N-й tau==1 граф: посчитать lambda даже при ncrit=0")
    ap.add_argument("--out", default="")
    ap.add_argument("--res", type=int, default=0)
    ap.add_argument("--mod", type=int, default=0)
    ap.add_argument("--fast", type=int, default=1,
                    help="1 = режим v10 fi_kriesell_fast (доказательно эквивалентен при -C)")
    ap.add_argument("--checkpoint", type=int, default=200000)
    a = ap.parse_args()
    n = a.n
    b = M.Bundle(os.path.join(HERE, "fast_invariants.so"))

    gargs = ["-q", "-C", "-d%d" % a.min_deg]
    if a.max_deg:
        gargs.append("-D%d" % a.max_deg)
    gargs.append(str(n))
    if a.mod:
        gargs.append("%d/%d" % (a.res, a.mod))

    st = {"n": n, "min_deg": a.min_deg, "max_deg": a.max_deg, "scanned": 0,
          "tau1": 0, "pos": 0, "lamfull_pos": 0, "max_ncrit_lamfull": 0,
          "lammax_pos": 0, "max_ncrit_lammax": 0, "worst_lammax": None,
          "worst_lamfull": None, "mt1": 0, "viol": 0,
          "lam_sampled": 0, "lam_sampled_full": 0, "lam_sampled_pos": 0,
          "over_n_minus_4": 0, "max_ncrit": 0, "best": None, "hist": {}}
    t0 = time.time()
    for s in KG.run_geng(gargs):
        adj = KG.g6_decode(s, n)
        r = b.kriesell(n, adj, node_limit=1 << 22, fast=bool(a.fast))
        st["scanned"] += 1
        if r is None:
            continue
        num, den, m, ncrit, ex = r
        delta = min(popc(x) for x in adj[:n])
        Dmax = max(popc(x) for x in adj[:n])
        if den and num == den:
            st["tau1"] += 1
            if ncrit == m:
                st["mt1"] += 1
                if delta == 2:
                    st["viol"] += 1
            if ncrit > 0:
                lam = edge_connectivity(adj, n)
                st["pos"] += 1
                if lam >= delta:
                    st["lamfull_pos"] += 1
                    if ncrit > st["max_ncrit_lamfull"]:
                        st["max_ncrit_lamfull"] = ncrit
                        st["worst_lamfull"] = [lam, delta, ncrit, m, s]
                if lam >= Dmax:
                    st["lammax_pos"] += 1
                    if ncrit > st["max_ncrit_lammax"]:
                        st["max_ncrit_lammax"] = ncrit
                        st["worst_lammax"] = [lam, Dmax, ncrit, m, s]
                st["hist"][str(min(ncrit, 40))] = st["hist"].get(str(min(ncrit, 40)), 0) + 1
                if ncrit > n - 4:
                    st["over_n_minus_4"] += 1
                if ncrit > st["max_ncrit"]:
                    st["max_ncrit"] = ncrit
                    st["best"] = [ncrit, m, delta, s]
            elif st["lam_sampled"] is not None and st["tau1"] % max(1, a.sample_lam) == 0:
                lam = edge_connectivity(adj, n)
                st["lam_sampled"] += 1
                if lam >= delta:
                    st["lam_sampled_full"] += 1
        if a.limit and st["scanned"] >= a.limit:
            break
        if a.checkpoint and st["scanned"] % a.checkpoint == 0:
            st["seconds"] = round(time.time() - t0, 1)
            st["partial"] = True
            if a.out:
                import json
                d = os.path.dirname(os.path.abspath(a.out))
                os.makedirs(d, exist_ok=True)
                tmp = a.out + ".tmp"
                with open(tmp, "w") as f:
                    json.dump(st, f)
                os.replace(tmp, a.out)
            print("  ... n=%d r%s/%s scanned=%d tau1=%d pos=%d lamfull_pos=%d "
                  "lammax_pos=%d mt1=%d viol=%d  %.0fs" %
                  (n, a.res, a.mod, st["scanned"], st["tau1"], st["pos"],
                   st["lamfull_pos"], st["lammax_pos"], st["mt1"], st["viol"],
                   time.time() - t0), file=sys.stderr, flush=True)
    st["seconds"] = round(time.time() - t0, 1)
    st["partial"] = False
    if a.out:
        d = os.path.dirname(os.path.abspath(a.out))
        os.makedirs(d, exist_ok=True)
        with open(a.out, "w") as f:
            import json
            json.dump(st, f)
    print("n=%d delta>=%d: scanned=%d tau1=%d  ncrit>0: %d  из них lambda>=delta: %d "
          "(макс ncrit %d)  |  lambda>=Delta: %d (макс ncrit %d)  |  "
          "mt1=%d viol=%d  max_ncrit=%d over(n-4)=%d  %.1fs" %
          (n, a.min_deg, st["scanned"], st["tau1"], st["pos"], st["lamfull_pos"],
           st["max_ncrit_lamfull"], st["lammax_pos"], st["max_ncrit_lammax"],
           st["mt1"], st["viol"], st["max_ncrit"], st["over_n_minus_4"], st["seconds"]),
          file=sys.stderr)
    if st["worst_lamfull"]:
        print("  !! пример lambda=delta с ncrit>0 (обычно Delta>lambda): %s"
              % (st["worst_lamfull"],), file=sys.stderr)
    if st["worst_lammax"]:
        print("  !! КОНТРПРИМЕР к теореме lambda=Delta: %s" % (st["worst_lammax"],),
              file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
