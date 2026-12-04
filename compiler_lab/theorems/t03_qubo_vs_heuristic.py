#!/usr/bin/env python3
"""T03 - annealer vs. heuristics vs. exact, on graphs that are NOT chordal.

Chordal interference graphs are the easy case for every method at once:
chi = omega, a PEO colouring is optimal, and T02 showed Briggs never blesses a
fatal merge there. Non-chordal graphs are where the allocation heuristics are
actually wrong, and where a QUBO formulation has something to say.

Three independent estimates of one quantity - "how many live intervals cannot
be placed in k registers" - are recorded per instance:

    exact   : cr_min_spill, branch and bound in C; a value >= 0 is a proof,
              -1 means the slice expired and the number is an upper bound
    greedy  : first-fit along degeneracy order and along largest-degree-first,
              the better of the two (what an engineering allocator gives you)
    qbsolve : one-hot colouring QUBO with a spill column, annealed at each
              (budget_ms, replicas) setting named by --configs

The annealer's answer is decoded and every hard clause is re-checked in Python;
an infeasible sample is counted as a failure, never as a smaller spill number.

The claim under test is deliberately two-sided, so the file is interesting
whether or not the annealer wins:
    (a) does first-fit exceed the exact minimum on some non-chordal graph?
    (b) does the annealer reach the exact minimum, and at which budget?

Usage:
    ./t03_qubo_vs_heuristic.py --max-n 11 --configs 100x8,500x32,2000x64
    ./t03_qubo_vs_heuristic.py --families wheel,petersen --k omega --quiet
"""
import argparse
import json
import os
import random
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
LAB = os.path.dirname(HERE)
FINDINGS = os.path.join(LAB, "findings")
sys.path.insert(0, os.path.join(HERE, "..", "oracles"))
sys.path.insert(0, os.path.join(HERE, "..", "solvers"))

import qubo_regalloc as Q  # noqa: E402
from regalloc import Oracle, masks  # noqa: E402
from lablib import Budget, new_doc, save  # noqa: E402

THEOREM = "T03"
TITLE = ("on non-chordal interference graphs first-fit spilling exceeds the "
         "exact minimum, and a budgeted QUBO annealer closes part of the gap")
DEFAULT_OUT = os.path.join(FINDINGS, "T03_qubo_vs_heuristic.json")


# --------------------------------------------------------------- instances
def wheel(m):
    """W_{2m+1}: odd rim plus hub. chi = 4 while omega = 3: non-chordal."""
    N = 2 * m + 1
    E = [(i, (i + 1) % N) for i in range(N)]
    E += [(i, N) for i in range(N)]
    return f"W{N}", E, N + 1


def mycielski(base_n=5, steps=1):
    """M^s(C_5): triangle-free with growing chi, so omega = 2 is hopeless."""
    E = sorted(set(tuple(sorted((i, (i + 1) % base_n))) for i in range(base_n)))
    n = base_n
    for _ in range(steps):
        out = list(E)
        for u, v in E:
            out += [tuple(sorted((n + u, v))), tuple(sorted((u, n + v)))]
        root = 2 * n
        out += [tuple(sorted((root, n + u))) for u in range(n)]
        E = sorted(set(e for e in out if e[0] != e[1]))
        n = 2 * n + 1
    return f"Myc(C{base_n})^{steps}", E, n


def petersen():
    E = [(i, (i + 1) % 5) for i in range(5)]
    E += [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
    E += [(i, i + 5) for i in range(5)]
    return "Petersen", E, 10


def build(families, max_n, nrand, p, seed):
    inst = []
    for f in families:
        f = f.strip()
        if not f:
            continue
        if f == "wheel":
            for m in range(2, 6):
                nm, E, n = wheel(m)
                if n <= max_n:
                    inst.append((nm, E, n, None))
        elif f == "mycielski":
            nm, E, n = mycielski(5, 1)
            if n <= max_n:
                inst.append((nm, E, n, None))
        elif f == "petersen":
            nm, E, n = petersen()
            if n <= max_n:
                inst.append((nm, E, n, None))
        elif f == "random":
            rng = random.Random(seed)
            for n in range(6, max_n + 1):
                for t in range(nrand):
                    E = [(i, j) for i in range(n) for j in range(i + 1, n)
                         if rng.random() < p]
                    inst.append((f"rand n={n} #{t}", E, n, seed * 7919 + n * 131 + t))
        else:
            raise SystemExit(f"unknown family {f!r}; want wheel/mycielski/petersen/random")
    return inst


# ------------------------------------------------------------------ runners
def greedy_spills(o, adj, n, k):
    """first-fit along two orders; returns (best, worst) spill counts."""
    deg = sorted(range(n), key=lambda v: -bin(adj[v]).count("1"))
    live, rem, ds = list(adj[:n]), set(range(n)), []
    while rem:
        v = min(rem, key=lambda x: (bin(live[x]).count("1"), x))
        ds.append(v)
        rem.discard(v)
        for w in range(n):
            live[w] &= ~(1 << v)
    a, _ = o.spill_greedy(adj, k, ds, n)
    b, _ = o.spill_greedy(adj, k, deg, n)
    return min(a, b), max(a, b)


def parse_configs(spec):
    out = []
    for chunk in spec.split(","):
        chunk = chunk.strip()
        if not chunk:
            continue
        ms, _, rep = chunk.partition("x")
        out.append((int(ms), int(rep or 8), chunk))
    return out


def run_instance(o, name, E, n, k, seed, a, bud, configs):
    adj = masks(E, n)
    om = o.maxclique(adj, n)
    chi, chi_calls = o.chi(adj, n)
    row = {"instance": name, "n": n, "k": k, "omega": om, "chi": chi,
           "chordal": o.chordal(adj, n), "m": len(E), "seed": seed}
    sp, mask, calls = o.min_spill(adj, k, min(a.exact_slice, max(0.05, bud.left())), n)
    row["exact_spill"] = sp
    row["exact_proved"] = int(sp >= 0)
    row["exact_nodes"] = calls
    row["exact_spill_set"] = [i for i in range(n) if (mask >> i) & 1] if sp >= 0 else None
    gb, gw = greedy_spills(o, adj, n, k)
    row["greedy_spill"], row["greedy_worst_order"] = gb, gw
    row["greedy_gap"] = gb - sp if sp >= 0 else None
    if a.skip_qubo:
        row["qubo"] = []
        return row
    attempts = []
    for ms, rep, tag in configs:
        if bud.exhausted():
            break
        t0 = time.time()
        try:
            r = Q.solve(adj, n, k, solver=a.solver, budget_ms=ms, replicas=rep,
                        seed=seed, algo=a.algo, spill=True)
        except Exception as exc:                        # noqa: BLE001
            attempts.append({"cfg": tag, "error": str(exc)[:160]})
            continue
        att = {
            "cfg": tag, "budget_ms": ms, "replicas": rep,
            "spill": r["spills"] if r["feasible"] else None,
            "feasible": r["feasible"], "conflicts": r["conflicts"],
            "defects": r["state_defects"], "short_x": r["short_x"],
            "vars": r["vars"], "terms": r["terms"],
            "reported_energy": r["reported_qubo_energy"],
            "runtime_ms": r["runtime_ms"], "wall_ms": round(1000 * (time.time() - t0)),
            "assignment": r["assignment"],
        }
        if sp >= 0 and r["feasible"]:
            att["optimal"] = int(r["spills"] <= sp)
            att["excess"] = r["spills"] - sp
            att["vs_greedy"] = gb - r["spills"]
        attempts.append(att)
    row["qubo"] = attempts
    return row


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--max-n", type=int, default=11)
    ap.add_argument("--families", default="wheel,mycielski,petersen,random")
    ap.add_argument("--k", default="omega,chi-1,chi",
                    help="register budgets: omega, chi, or chi-N expressions")
    ap.add_argument("--nrand", type=int, default=3)
    ap.add_argument("--density", type=float, default=0.45)
    ap.add_argument("--configs", default="100x8,500x32,2000x64",
                    help="budget_ms x replicas points for the annealer sweep")
    ap.add_argument("--algo", default="pt", choices=("pt", "sa", "sb", "tabu"))
    ap.add_argument("--solver")
    ap.add_argument("--seed", type=int, default=20261203)
    ap.add_argument("--time-budget", type=float, default=240.0)
    ap.add_argument("--exact-slice", type=float, default=1.5)
    ap.add_argument("--skip-qubo", action="store_true")
    ap.add_argument("--quiet", action="store_true")
    ap.add_argument("--findings", "--out", dest="out", default=DEFAULT_OUT)
    a = ap.parse_args()

    o = Oracle()
    configs = parse_configs(a.configs)
    solver = None if a.skip_qubo else Q.find_solver(a.solver)
    a.solver = solver
    inst = build(a.families.split(","), a.max_n, a.nrand, a.density, a.seed)
    bud = Budget(a.time_budget)

    doc = new_doc(THEOREM, TITLE, "chordal_regalloc.so + qbsolve",
                  {"max_n": a.max_n, "families": a.families, "k": a.k,
                   "configs": a.configs, "algo": a.algo, "seed": a.seed,
                   "density": a.density, "nrand": a.nrand})
    rows, skipped = [], 0
    agg = {t: {"measured": 0, "optimal": 0, "beats_greedy": 0, "ties_greedy": 0,
               "loses_greedy": 0, "infeasible": 0, "excess_sum": 0}
           for _, _, t in configs}
    greedy_gap_hits = 0
    for name, E, n, sd in inst:
        if bud.exhausted():
            skipped += 1
            continue
        adj = masks(E, n)
        om = o.maxclique(adj, n)
        chi = o.chi(adj, n)[0]
        ks = set()
        for expr in a.k.split(","):
            expr = expr.strip()
            if expr == "omega":
                ks.add(om)
            elif expr == "chi":
                ks.add(chi)
            elif expr.startswith("chi-") and expr[4:].isdigit():
                ks.add(chi - int(expr[4:]))
        for k in sorted(x for x in ks if 1 <= x <= n):
            if bud.exhausted():
                break
            r = run_instance(o, name, E, n, k,
                             sd if sd is not None else 1000 + n * 7 + k,
                             a, bud, configs)
            rows.append(r)
            if r.get("greedy_gap", 0) and r["greedy_gap"] > 0:
                greedy_gap_hits += 1
            for att in r.get("qubo", []):
                b = agg.get(att.get("cfg"))
                if b is None or att.get("error"):
                    continue
                if not att["feasible"]:
                    b["infeasible"] += 1
                    continue
                b["measured"] += 1
                if att.get("optimal"):
                    b["optimal"] += 1
                    b["excess_sum"] += att.get("excess", 0)
                if att.get("vs_greedy", 0) > 0:
                    b["beats_greedy"] += 1
                elif att.get("vs_greedy", 0) < 0:
                    b["loses_greedy"] += 1
                else:
                    b["ties_greedy"] += 1
            if not a.quiet:
                q = " ".join(f"{att['cfg']}:{att.get('spill', 'x')}"
                             for att in r.get("qubo", []))
                print(f"  {name:<15} n={n:<3} k={k} om={om} chi={chi} "
                      f"exact={r['exact_spill']}{'*' if r['exact_proved'] else '?'} "
                      f"greedy={r['greedy_spill']} qubo[{q}]", flush=True)

    doc["rows"] = rows
    doc["sweep"] = [{"config": t, **v,
                     "mean_excess": round(v["excess_sum"] / v["measured"], 3)
                     if v["measured"] else None} for t, v in agg.items()]
    doc["summary"] = {
        "instances": len(rows), "skipped": skipped,
        "greedy_suboptimal_rows": greedy_gap_hits,
        "rows_where_greedy_provably_loses": sum(
            1 for r in rows if (r.get("greedy_gap") or 0) > 0 and r["exact_proved"]),
        "rows_where_annealer_beats_greedy": sorted({
            (r["instance"], r["k"]) for r in rows for att in r.get("qubo", [])
            if att.get("vs_greedy", 0) > 0}),
        "best_config": max(agg, key=lambda t: agg[t]["optimal"]) if agg else None,
        "secs": round(bud.elapsed(), 3),
        "complete": skipped == 0 and not bud.exhausted(),
    }
    doc["status"] = "complete" if doc["summary"]["complete"] else "partial"
    if not a.quiet:
        print("\nT03  per-annealer-setting tallies "
              "(exact reference re-derived by branch and bound):", flush=True)
        for t, v in agg.items():
            print(f"     {t:<10} measured={v['measured']:<3} optimal={v['optimal']:<3} "
                  f"beats_first_fit={v['beats_greedy']:<3} ties={v['ties_greedy']:<3} "
                  f"loses={v['loses_greedy']:<3} infeasible={v['infeasible']}", flush=True)
        print(f"     first-fit strictly above the exact minimum on "
              f"{doc['summary']['rows_where_greedy_provably_loses']} rows", flush=True)
    save(a.out, doc)
    print(f"artifact: {a.out}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
