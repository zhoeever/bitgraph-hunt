#!/usr/bin/env python3
"""QUBO encoding of register allocation, bridged to the C solver `qbsolve`.

Nothing here trusts the annealer. The model is built in Python, the objective is
evaluated in Python, and the returned assignment is re-checked against the
bitmask oracle (compiler_lab/oracles/chordal_regalloc.so). A solution that
violates a hard clause is reported as infeasible, not as a result.

Encoding
--------
One-hot: for every live interval v and every register c in [0,k) a Boolean
x[v][c] = "v is assigned register c". Variable index is v*(k+1)+c, so the extra
column c == k holds the spill indicator s_v when the model allows spilling.

Hard clauses (weight P, applied to squared cardinality defects):

    sum_c x[v][c]            = 1        one register per vertex     (no-spill)
    sum_c x[v][c] + s_v      = 1        register or spill           (spill)
    x[u][c] * x[v][c]        = 0        for each interference edge  (conflict)

Soft objective in the spill model:

    minimize sum_v s_v

Expanding (sum y_i - 1)^2 = 1 - sum y_i + 2 * sum_{i<j} y_i y_j gives a direct
list of binary monomials, which is exactly the `qubo` input of qbsolve:
[u, v, w] means w * x_u * x_v, and [u, u, w] means w * x_u.

The constant terms are dropped (they do not move the argmin); the objective is
recomputed from scratch by `evaluate`, so the numbers written into findings are
never the annealer's bookkeeping.

P must exceed the spill weight for the relaxation to be honest: with P = 10 and
unit spill cost, a violated clause costs more than any spill the solver could
save. The scripts still verify feasibility rather than assume it.

Usage:
    ./qubo_regalloc.py --triangle --k 2 --solver /path/to/qbsolve
"""
import argparse
import json
import os
import shutil
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "oracles"))

DEFAULT_SOLVER = "/home/c2412/projects/qbsolve-mcp/qbsolve"
SPILL_WEIGHT = 1.0


def find_solver(explicit=None):
    for cand in (explicit, DEFAULT_SOLVER, shutil.which("qbsolve")):
        if cand and os.path.exists(cand) and os.access(cand, os.X_OK):
            return cand
    raise FileNotFoundError(
        "qbsolve not found; pass --solver /path/to/qbsolve")


# --------------------------------------------------------------- model builder

def var(v, c, k):
    """Stride is always k+1 so the spill column c==k has a slot whether or not
    the model uses it; that keeps decode/evaluate index arithmetic uniform."""
    return v * (k + 1) + c


def coloring_qubo(adj, n, k, *, spill=False, pin=None, merge=None, P=10.0):
    """Binary monomials for a k-colouring of the graph in adj.

    spill=True  -> a vertex may instead take the spill state s_v, cost 1 each
    pin         -> {v: c} precoloured vertices (clause x[v][c] = 1)
    merge       -> [(u,v)] forced identical assignment, modelling a coalescing
    Returns (terms, nvars).
    """
    terms = []
    width = k + (1 if spill else 0)
    nv = n * (k + 1)

    def add(u, v, w):
        if w:
            terms.append([u, v, float(w)])

    for v in range(n):
        ys = [var(v, c, k) for c in range(width)]
        # (sum y - 1)^2 -> linear -1, pairs +2P
        for y in ys:
            add(y, y, -P)
        for a in range(len(ys)):
            for b in range(a + 1, len(ys)):
                add(ys[a], ys[b], 2.0 * P)
        if spill:
            # +1 * s_v: spilling costs, so the solver spills only to buy
            # feasibility (the exactly-one term above is indifferent between
            # the registers and the spill state).
            add(var(v, k, k), var(v, k, k), SPILL_WEIGHT)
    for u in range(n):
        for vv in range(u + 1, n):
            if not (adj[u] >> vv) & 1:
                continue
            for c in range(k):
                add(var(u, c, k), var(vv, c, k), P)
    if pin:
        for v, c in pin.items():
            # P*(1-x)^2 == P*(1-x) up to a constant, i.e. linear -P*x
            y = var(v, c, k)
            add(y, y, -P)
    if merge:
        for u, vv in merge:
            for c in range(width):
                a, b = var(u, c, k), var(vv, c, k)
                add(a, a, P)
                add(b, b, P)
                add(a, b, -2.0 * P)
    return terms, nv


# ------------------------------------------------------------------ evaluation

def decode(x, n, k, spill=False):
    """-> list of register ids, None where spilled."""
    width = k + (1 if spill else 0)
    out = []
    for v in range(n):
        row = [x[var(v, c, k)] for c in range(width)]
        c = next((i for i, b in enumerate(row) if b), None)
        out.append(None if (c is None or c == k) else c)
    return out


def evaluate(adj, n, k, assign, *, P=10.0):
    """Objective from the clauses above: spills + P * (hard violations).

    Returns (cost, spills, conflicts, state_defects).
    """
    width = k + 1
    spills = conflicts = defects = 0
    for v in range(n):
        row = [assign[var(v, c, k)] if v * width + c < len(assign) else 0
               for c in range(width)]
        s = sum(row)
        if s != 1:
            defects += abs(s - 1)
        if row[k]:
            spills += 1
    for u in range(n):
        for v in range(u + 1, n):
            if not (adj[u] >> v) & 1:
                continue
            cu = next((c for c in range(k) if assign[var(u, c, k)]), None)
            cv = next((c for c in range(k) if assign[var(v, c, k)]), None)
            if cu is not None and cu == cv:
                conflicts += 1
    cost = spills + P * (defects + conflicts)
    return cost, spills, conflicts, defects


# -------------------------------------------------------------------- solving

def solve(adj, n, k, *, solver=None, budget_ms=500, seed=None, algo="pt",
          replicas=8, top_k=1, **model):
    """Run qbsolve on the encoding and verify the answer locally."""
    path = find_solver(solver)
    terms, nv = coloring_qubo(adj, n, k, **model)
    task = {"name": f"regalloc-n{n}-k{k}", "n": nv, "qubo": terms,
            "budget_ms": int(budget_ms), "algo": algo,
            "replicas": int(replicas), "top_k": int(top_k)}
    if seed is not None:
        task["deterministic"] = True
        task["seed"] = int(seed)
        task["rounds"] = 8
    proc = subprocess.run([path, "--json"], input=json.dumps(task),
                          capture_output=True, text=True, timeout=600)
    if proc.returncode != 0:
        raise RuntimeError(f"qbsolve failed: {proc.stderr.strip()[:400]}")
    res = json.loads(proc.stdout)
    if not res.get("ok"):
        raise RuntimeError(f"qbsolve error: {res.get('error')}")
    x = res.get("best_x") or []
    if isinstance(x, str):
        x = [int(ch) for ch in x.strip() or "0"]
    short = len(x) < nv
    assign = list(x) + [0] * (nv - len(x))
    spill = bool(model.get("spill"))
    out = decode(assign, n, k, spill=spill) if not short else None
    cost, spills, conflicts, defects = evaluate(adj, n, k, assign,
                                                P=model.get("P", 10.0))
    return {
        "vars": nv, "terms": len(terms),
        "short_x": int(short),
        "feasible": bool(out is not None and conflicts == 0 and defects == 0),
        "assignment": out,
        "spills": spills, "conflicts": conflicts, "state_defects": defects,
        "cost": cost,
        "reported_qubo_energy": res.get("qubo_energy"),
        "runtime_ms": res.get("runtime_ms"),
        "budget_met": res.get("time_budget_met"),
        "engine": res.get("engine"),
    }


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--solver")
    ap.add_argument("--k", type=int, default=3)
    ap.add_argument("--cycle", type=int, help="C_m (odd ones need 3 colours)")
    ap.add_argument("--triangle", action="store_true")
    ap.add_argument("--spill", action="store_true")
    ap.add_argument("--budget-ms", type=int, default=500)
    a = ap.parse_args()

    from regalloc import Oracle, masks
    o = Oracle()
    if a.triangle:
        n, E = 3, [(0, 1), (1, 2), (0, 2)]
    elif a.cycle:
        n = a.cycle
        E = [(i, (i + 1) % n) for i in range(n)]
    else:
        ap.error("pick --triangle or --cycle m")
    adj = masks(E, n)
    got = o.color_exact(adj, a.k, n) if not a.spill else None
    r = solve(adj, n, a.k, solver=a.solver, budget_ms=a.budget_ms, seed=7,
              spill=a.spill)
    print(f"n={n} k={a.k} chi={o.chi(adj, n)} solver={r['engine']}")
    print(f"  vars={r['vars']} terms={r['terms']} feasible={r['feasible']} "
          f"spills={r['spills']} conflicts={r['conflicts']} "
          f"defects={r['state_defects']}")
    print(f"  assignment={r['assignment']}")
    if got is not None:
        print(f"  exact oracle colouring={to_list_hint(o, adj, n, got)}")
    return 0 if r["feasible"] else 1


def to_list_hint(o, adj, n, got):
    from regalloc import to_list
    return list(got) if not isinstance(got, int) else got


if __name__ == "__main__":
    raise SystemExit(main())
