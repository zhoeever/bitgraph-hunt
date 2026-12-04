#!/usr/bin/env python3
"""T04 independent oracles for block layout: enumeration and Z3.

The lab rule is that an exact number needs a *second* proof written by a different
mind, otherwise a bug in the reference looks like a theorem. T04's primary
reference is `qubo_layout.held_karp`, a Held-Karp subset DP over "which blocks are
already placed, which one is last". This module re-derives the same answer two
other ways:

`brute_force`   -- enumerate every permutation of the blocks. Quadratic factorial,
                   so it runs only up to --brute-cap blocks, but it cannot share a
                   bug with the DP because it does not have a state space, just a
                   loop.

`z3_layout`     -- hand the *ordering* problem to Z3 as an all-different integer
                   permutation and ask the question that matters:

                       does a layout with fall-through weight >= T exist?

                   UNSAT answers "no" for the whole permutation space, so a single
                   query turns the DP's number into a proof that did not use the DP.
                   It also reaches past the DP: when n is too large for the subset
                   table, Z3 can still prove the incumbent optimal (or hand back a
                   strictly better layout and falsify it). `--z3-cap`/timeout bound
                   the effort and every non-answer is recorded as `unknown`.

Frequencies are stored as multiples of 1/64 by the encoder, so `f * 64` is an exact
integer: the SMT query reasons about the same objective the QUBO optimises, in
Integers, with no floats anywhere near the proof.

Requires z3 (`/home/c2412/projects/lean-lab/.z3env/bin/python`, z3-solver 5.4.2);
when the import fails the module degrades to `z3_available = False` and the sweep
still runs, just without the second proof.
"""
from __future__ import annotations

import itertools

try:                                     # the lab's system python has no z3
    import z3
    Z3 = True
except Exception:                        # noqa: BLE000
    z3 = None
    Z3 = False

GRID = 64


def iweights(edges):
    """Objective in integer grid units (exact: every f is a multiple of 1/GRID)."""
    return [(u, v, int(round(f * GRID))) for u, v, f in edges]


def fall_int(edges_i, order):
    pos = {b: i for i, b in enumerate(order)}
    return sum(w for u, v, w in edges_i if pos.get(v, -1) == pos.get(u, -2) + 1)


# ----------------------------------------------------------------- enumeration
def brute_force(edges, n, entry=0):
    """(cost, order, best_weight) over every layout. n! so callers gate the size."""
    ei = iweights(edges)
    total = sum(w for _u, _v, w in ei)
    rest = [b for b in range(n) if b != entry]
    best, border = -1, None
    for perm in itertools.permutations(rest):
        order = (entry,) + perm
        w = fall_int(ei, order)
        if w > best:
            best, border = w, list(order)
    return total / float(GRID) - best / float(GRID), border, best


# ------------------------------------------------------------------------ Z3
def _model_order(model, pos, n, entry):
    order = [0] * n
    for b in range(n):
        order[model.eval(pos[b], model_completion=True).as_long()] = b
    if sorted(order) != list(range(n)):
        return None
    return order


def z3_layout(edges, n, target_w=None, entry=0, timeout_ms=15000, incumbent=None):
    """Ask Z3 about the layout polytope directly.

    With `target_w` (integer grid units) it answers the decision question
    "is there a legal layout capturing at least `target_w`?":

        "sat"    -> returns that layout (`order`, `weight`). If `target_w` is
                    incumbent+1, an answer *refutes* the incumbent.
        "unsat"  -> no layout reaches the target, so target-1 is an upper bound:
                    with target_w = incumbent+1 this *proves* the incumbent optimal.
        "unknown"-> timeout or z3 shrug; nothing is claimed either way.

    `incumbent` is only used to report the verdict as a word, so the caller does not
    have to reinterpret sat/unsat itself.
    """
    if not Z3:
        return {"verdict": "unavailable", "reason": "z3 not importable"}
    ei = iweights(edges)
    total = sum(w for _u, _v, w in ei)
    # z3py puts the deadline on the global context, not on the solver object.
    z3.set_param("timeout", int(timeout_ms))
    s = z3.Solver()
    pos = [z3.Int(f"p{b}") for b in range(n)]
    for p in pos:
        s.add(p >= 0, p <= n - 1)
    s.add(z3.Distinct(pos))
    s.add(pos[entry] == 0)               # control transfers start at the entry
    xs = []
    for i, (u, v, w) in enumerate(ei):
        x = z3.Bool(f"x{i}")
        s.add(x == (pos[v] == pos[u] + 1))
        xs.append((x, w))
    obj = z3.Sum([z3.If(x, z3.IntVal(w), z3.IntVal(0)) for x, w in xs])
    tgt = (incumbent + 1) if target_w is None else target_w
    s.add(obj >= tgt)
    r = s.check()
    if r == z3.unsat:
        return {"verdict": "unsat", "proved_bound": tgt - 1,
                "total_w": total, "cost_bound": (total - (tgt - 1)) / float(GRID)}
    if r == z3.sat:
        m = s.model()
        order = _model_order(m, pos, n, entry)
        w = fall_int(ei, order) if order else None
        return {"verdict": "sat", "order": order, "weight": w, "total_w": total,
                "cost": (total - w) / float(GRID) if w is not None else None}
    return {"verdict": "unknown", "reason": str(r)}


def confirm_optimum(edges, n, best_weight, entry=0, timeout_ms=15000):
    """One query that means "is `best_weight` really the most any layout captures?".

    Returns "proved" | "refuted" (with the better layout) | "unknown".
    """
    res = z3_layout(edges, n, target_w=best_weight + 1, entry=entry,
                    timeout_ms=timeout_ms)
    if res["verdict"] == "unsat":
        return "proved", res
    if res["verdict"] == "sat":
        return "refuted", res
    return "unknown", res


def improve(edges, n, incumbent_weight, entry=0, timeout_ms=15000):
    """Used where the DP was skipped: try to beat an incumbent, or prove it.

    "sat"  -> a strictly better layout (incumbent was not optimal)
    "unsat"-> incumbent+1 unreachable, i.e. the incumbent IS optimal: a proof
              obtained without enumerating the DP table.
    """
    res = z3_layout(edges, n, target_w=incumbent_weight + 1, entry=entry,
                    timeout_ms=timeout_ms)
    if res["verdict"] == "sat" and res.get("weight") is not None:
        return "refuted", res
    if res["verdict"] == "unsat":
        return "proved", res
    return "unknown", res


def main():
    import argparse
    import json
    import sys
    sys.path.insert(0, __import__("os").path.dirname(__file__))
    import qubo_layout as L

    ap = argparse.ArgumentParser(description="second opinions on a layout optimum")
    ap.add_argument("--n", type=int, default=7)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--timeout-ms", type=int, default=15000)
    a = ap.parse_args()

    edges = L.quantize([(0, 1, 1.0), (1, 2, 0.6), (1, 3, 0.4), (2, 4, 0.6),
                        (3, 4, 0.4), (4, 5, 1.0), (5, 4, 3.0), (5, 6, 1.0)])
    n = 7
    dp_c, dp_o, _ = L.held_karp(edges, n)
    bf_c, bf_o, bf_w = brute_force(edges, n)
    total_w = sum(int(round(f * GRID)) for _u, _v, f in edges)
    dp_w = total_w - int(round(dp_c * GRID))
    verdict, res = confirm_optimum(edges, n, dp_w, timeout_ms=a.timeout_ms)
    print(f"held_karp cost={dp_c:.6f} order={dp_o}")
    print(f"brute     cost={bf_c:.6f} order={bf_o}  agree={abs(dp_c - bf_c) < 1e-12}")
    print(f"z3        {verdict} {res}")
    # a deliberately wrong incumbent must be refuted with a concrete layout
    bad, res2 = improve(edges, n, dp_w - 1, timeout_ms=a.timeout_ms)
    print(f"z3 vs incumbent-1: {bad} -> {res2.get('cost') if res2.get('cost') else res2}")


if __name__ == "__main__":
    main()
