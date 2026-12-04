#!/usr/bin/env python3
"""T05 - adversarial CFGs: the layouts LLVM MBP and BOLT ExtTSP get most wrong.

T04 established that the fall-through encoding has no penalty pits, so the
annealer finds its ground state almost immediately. That turns the question
around. If the QUBO arm is essentially exact at 200 ms, any gap between it and a
production heuristic is a *property of the heuristic*, and the interesting object
becomes the worst-case control-flow graph: the shape on which LLVM's
MachineBlockPlacement, or BOLT's ExtTSP, leaves the most fall-through weight on
the table. This script searches for those graphs and exports them as LLVM IR.

Scoring is the T04 ground metric throughout - captured fall-through weight
`fall(order) = sum f(u,v) * [pos(v) == pos(u)+1]` over the raw edge list, billed
identically for every arm. Each heuristic optimises its own proxy internally
(MBP: priority classes over a frequency-driven chain walk; ExtTSP: a
distance-decayed reward); the loss is what its proxy costs in the metric that
actually matters. Beating a straw man is the failure mode of this whole genre, so
four things push back:

  1. the arms are the strongest published forms - best-position chain splicing,
     ExtTSP scored with its full reward functional including chain reversal, plus
     a local-search variant that removes the greedy merge order as an excuse,
  2. every evaluated instance carries an *exact* optimum: Held-Karp subset DP at
     these sizes (n <= 13, ~30 ms), so the loss is a measured quantity and not a
     gap against another heuristic's output,
  3. the profiles are not random weights. A topology plus per-branch
     taken-probabilities determines block visit counts as the stationary solution
     of the flow equations (entry pinned at 1, exits draining), solved exactly as
     a linear system rather than sampled, which is what a PGO instrumented run
     measures. Edge counts are then snapped to the T04 grid, `f = q/64`, and the
     same `q` is emitted as `branch_weights`, so the profile LLVM reads from the
     .ll file is bit-identical to the profile the QUBO optimised. The residual
     imbalance the grid introduces is recorded per instance, not hidden.
  4. `llc` (LLVM 23.1.4+libcxx) is installed and keeps IR block names as comments
     on its machine-block labels, so the *real* post-MBP order is read out of the
     assembly for every exported case - and only billed when the machine CFG is
     still the graph that was scored (`live_intact`), because SimplifyCFG folds
     blocks away.

CFGs are one-entry binary graphs: block 0 has no predecessor, every non-terminal
block ends in a conditional branch with exactly two distinct targets, no
self-loops, every block reachable from the entry and able to drain to an exit.
Back edges are allowed - loops are the whole point - and each instance is tagged
reducible / irreducible by Allen's two-node criterion (a pair A,B with A->B,
B->A, each also entered from outside the pair) with the witness pair recorded, and
its loop closers are the strictly-dominating back edges LoopInfo would find. So a
counterexample can be attributed to a structural feature rather than just a size.

BOLT itself is absent from this host and there is no network, so the ExtTSP arm
carries its published model in the docstring and the caveat in the artifact: it
is validated by sensitivity across the proximity-credit grid beta, not against a
binary.

Run:
    ../.z3env/bin/python theorems/t05_adversarial_cfg.py --time-budget 240
Self-check (no solver, no llc):
    ../.z3env/bin/python theorems/t05_adversarial_cfg.py --selfcheck
"""

import argparse
import json
import math
import os
import random
import shutil
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "solvers"))

import qubo_layout as L                    # noqa: E402
import verify_layout as V                  # noqa: E402
import llvm_bolt_heuristics as H           # noqa: E402
import lablib as LAB                       # noqa: E402

GRID = L.QUANT                            # 64, the T04 grid: f = q/64, q >= 1
BETAS = (0.0, 0.5, 1.0)                   # ExtTSP proximity-credit grid
CENSUS_BETAS = (0.5, 1.0)                 # cheaper grid while ranking candidates
PROBS = (0.02, 0.05, 0.10, 0.25, 0.50, 0.75, 0.90, 0.95, 0.98)
HOT = (0.90, 0.95, 0.98)                  # taken-probability of a loop back edge
MAX_IMBALANCE = 2.0 / GRID                # grid rounding budget, absolute
COUNT_CAP = 400.0                         # visit-count blowup guard (x entry mass)


# ------------------------------------------------------------ graph utilities

def reach(succ, n):
    """reach[u] = set of blocks reachable from u by one or more edges."""
    out = []
    for s in range(n):
        seen, stack = set(), list(succ[s])
        while stack:
            x = stack.pop()
            if x in seen:
                continue
            seen.add(x)
            stack.extend(succ[x])
        out.append(frozenset(seen))
    return out


def dominators(succ, n, entry=0):
    """Cooper-Harvey-Kennedy iterative dataflow, bitset representation.
    dom[u] is a bitmask of the blocks dominating u (u itself included)."""
    order = H._rpo(succ, n, entry)
    preds = [[u for u in range(n) if v in succ[u]] for v in range(n)]
    top = (1 << n) - 1
    dom = [top if v != entry else (1 << entry) for v in range(n)]
    changed = True
    while changed:
        changed = False
        for v in order:
            if v == entry or not preds[v]:
                continue
            nd = top
            for p in preds[v]:
                nd &= dom[p]
            nd |= 1 << v
            if nd != dom[v]:
                dom[v] = nd
                changed = True
    return dom


def preds_of(succ, n):
    return [[u for u in range(n) if v in succ[u]] for v in range(n)]


def is_reducible(succ, n):
    """Allen's criterion (Allen 1978 / Aho-Sethi-Ullman Thm 7.13): a flow graph is
    irreducible iff it contains a two-node irreducible subgraph - a pair A,B with
    A->B, B->A, A reachable from outside the pair and B reachable from outside the
    pair. Such a loop has no single entry node, so LoopInfo finds no header and
    MBP loses the loop-driven fall-through logic entirely."""
    pr = preds_of(succ, n)
    for a in range(n):
        for b in succ[a]:
            if a in succ[b] and a != b:
                if any(p != b for p in pr[a]) and any(p != a for p in pr[b]):
                    return False
    return True


def back_edges(succ, n, entry=0):
    """Edges a compiler treats as loop closers: u->v with v strictly dominating u."""
    dom, R = dominators(succ, n, entry), reach(succ, n)
    out = []
    for u in range(n):
        for v in succ[u]:
            if v != u and (dom[u] >> v) & 1 and u in R[v]:
                out.append([u, v])
    return out


def cycle_edges(succ, n):
    R = reach(succ, n)
    return [(u, v) for u in range(n) for v in succ[u] if u in R[v]]


def two_node_irreducible(succ, n):
    """The witness pair behind is_reducible()==False, for the artifact."""
    pr = preds_of(succ, n)
    for a in range(n):
        for b in succ[a]:
            if a in succ[b] and a != b:
                if any(p != b for p in pr[a]) and any(p != a for p in pr[b]):
                    return [a, b]
    return None


def valid_cfg(succ, n, entry=0):
    """One-entry binary CFG, terminator-correct, live, and drainable.

    Back edges are legal (they are the point); what is not legal is anything a
    compiler could not have produced: a predecessor of the entry, a block with one
    or two-equal successors, a self-loop, an unreachable block, or a block that
    cannot reach a return.
    """
    if n < 4 or len(succ) != n:
        return False
    for u in range(n):
        s = succ[u]
        if len(s) == 0:
            continue
        if len(s) != 2 or s[0] == s[1] or u in s:
            return False
        if not all(0 <= v < n for v in s):
            return False
    if any(0 in succ[u] for u in range(n)):
        return False
    exits = [u for u in range(n) if not succ[u]]
    if not exits or len(exits) == n:
        return False
    R = reach(succ, n)
    es = set(exits)
    for u in range(n):
        if u != entry and u not in R[entry]:
            return False                       # unreachable
        if u not in es and not (R[u] & es):
            return False                       # cannot drain -> no stationary counts
    return True


def flow_residual(edges, n, entry=0):
    """max |in - out| over non-entry blocks that have out-traffic, in grid units.
    Exit blocks drain on purpose and are not counted as imbalance."""
    inn, out = [0.0] * n, [0.0] * n
    for u, v, f in edges:
        out[u] += f
        inn[v] += f
    worst = 0.0
    for i in range(n):
        if i == entry or out[i] == 0.0:
            continue
        worst = max(worst, abs(inn[i] - out[i]))
    return worst


# ------------------------------------------------------- stationary profiles

def solve_flow(succ, prob, n, entry=0):
    """Exact stationary visit counts.

    b[entry] = 1 pins the function entry; every other block satisfies
    b[v] = sum_u b[u] * p(u -> v).  With every branch probability strictly inside
    (0, 1) each cycle drains, the system is non-singular, and the solution is the
    expected number of executions a PGO run would report. Solved, not sampled, so
    an instance is bit-reproducible from (topology, probabilities).
    """
    idx = [i for i in range(n) if i != entry]
    k = len(idx)
    where = {v: t for t, v in enumerate(idx)}
    A = [[0.0] * (k + 1) for _ in range(k)]
    for r, v in enumerate(idx):
        A[r][r] = 1.0
        for u in range(n):
            if v not in succ[u]:
                continue
            p = prob[u] if succ[u][0] == v else 1.0 - prob[u]
            if u == entry:
                A[r][k] += p
            else:
                A[r][where[u]] -= p
    for col in range(k):                       # Gaussian elimination, partial pivot
        piv = max(range(col, k), key=lambda r: abs(A[r][col]))
        if abs(A[piv][col]) < 1e-12:
            return None
        A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        for j in range(col, k + 1):
            A[col][j] /= pv
        for r in range(k):
            if r != col and A[r][col]:
                fac = A[r][col]
                for j in range(col, k + 1):
                    A[r][j] -= fac * A[col][j]
    b = [0.0] * n
    b[entry] = 1.0
    for r, v in enumerate(idx):
        b[v] = A[r][k]
        if not math.isfinite(b[v]) or b[v] <= 0.0:
            return None
    return b


def profile(succ, prob, n):
    """Quantised edge list plus the imbalance the grid introduced."""
    b = solve_flow(succ, prob, n)
    if b is None or max(b) > COUNT_CAP:
        return None, None
    raw = []
    for u in range(n):
        if not succ[u] or b[u] <= 0.0:
            continue
        a, c = succ[u]
        raw.append((u, a, b[u] * prob[u]))
        raw.append((u, c, b[u] * (1.0 - prob[u])))
    raw = [(u, v, f) for u, v, f in raw if f > 0.0]
    if len(raw) < 3:
        return None, None
    return L.canonical(L.quantize(raw)), flow_residual(L.canonical(L.quantize(raw)), n)


def normalize_back(succ):
    """Put a loop back edge in the primary slot: in MBP terms, the successor the
    conditional branch falls through to is the hot one, which is what clang's
    branch profile metadata expresses."""
    for u in range(len(succ)):
        s = succ[u]
        if len(s) == 2 and s[1] < s[0]:
            succ[u] = [s[1], s[0]]


def assign_prob(rng, succ, n, mode):
    """A block whose primary successor is a loop back edge gets a hot taken
    probability; the rest draw from the full profile grid."""
    prob = []
    for u in range(n):
        if not succ[u]:
            prob.append(0.0)
            continue
        hot = mode in ("loop", "irreducible") and succ[u][0] < u
        prob.append(rng.choice(HOT if hot else PROBS))
    return prob


# ------------------------------------------------------------ CFG generation

def mode_ok(succ, n, mode):
    if mode == "loop":
        return len(cycle_edges(succ, n)) > 0
    if mode == "diamond":
        for u in range(n):
            if len(succ[u]) == 2:
                a, b = succ[u]
                if set(succ[a]) & set(succ[b]):
                    return True
        return False
    if mode == "ladder":
        return sum(1 for u in range(n - 1) if (u + 1) in succ[u]) >= max(2, n // 3)
    if mode == "irreducible":
        return not is_reducible(succ, n)
    return True


def gen_cfg(rng, n, mode):
    """Binary CFG topologies, one family per reason a layout heuristic can be wrong:
    `loop` has a real cycle (hot back edge, MBP's exit-block logic), `diamond` is
    the balanced wedge that makes a fall-through slot contested, `ladder` is a
    long contiguous chain of near-equal splits (ExtTSP's distance decay),
    `irreducible` contains a two-node irreducible subgraph (no single loop header,
    so LoopInfo finds nothing for MBP to seed a chain from), `random` is
    unconstrained."""
    for _try in range(600):
        succ = [[] for _ in range(n)]
        nexits = max(1, min(3, n // 4))
        exits = set(rng.sample(range(max(2, n // 2), n), k=nexits))
        ok = True
        if mode == "irreducible":
            # install the witness pair outright: the entry branches to both nodes
            # of a 2-cycle, which is the shape that has no unique loop entry
            inner = [x for x in range(1, n) if x not in exits]
            if len(inner) < 2:
                continue
            a, b = rng.sample(inner, 2)
            succ[0] = [a, b]
            for x in (a, b):
                pool = [v for v in range(n) if v != x and v != 0 and v not in succ[x]]
                if len(pool) < 1:
                    ok = False
                    break
                succ[x] = [({a, b} - {x}).pop(), rng.choice(pool)]
            if not ok:
                continue
        for u in range(n):
            if u in exits or succ[u]:
                continue
            cand = [v for v in range(n) if v != u and v != 0]
            if len(cand) < 2:
                ok = False
                break
            fwd = [v for v in cand if v > u]
            back = [v for v in cand if v < u]
            if mode == "diamond" and len(fwd) >= 2:
                x, y = rng.sample(fwd, 2)
            elif mode == "ladder" and fwd:
                x = min(fwd) if rng.random() < 0.7 else rng.choice(fwd)
                y = rng.choice([v for v in cand if v != x])
            elif mode == "loop" and back and rng.random() < 0.55:
                x = rng.choice(back)
                y = rng.choice([v for v in cand if v != x])
            elif mode == "irreducible" and back and u > 1 and rng.random() < 0.4:
                x = rng.choice(back)
                y = rng.choice([v for v in cand if v != x])
            else:
                x = rng.choice(cand)
                y = rng.choice([v for v in cand if v != x])
            succ[u] = [x, y]
        if not ok:
            continue
        normalize_back(succ)
        if not valid_cfg(succ, n) or not mode_ok(succ, n, mode):
            continue
        return succ, sorted(exits)
    return None, None


def make_instance(seed, n, mode):
    rng = random.Random(seed)
    succ, _ex = gen_cfg(rng, n, mode)
    if succ is None:
        return None
    prob = assign_prob(rng, succ, n, mode)
    edges, imb = profile(succ, prob, n)
    if edges is None or imb > MAX_IMBALANCE:
        return None
    return {"name": f"{mode}-n{n}-s{seed}", "mode": mode, "n": n, "succ": succ,
            "prob": prob, "edges": edges, "imbalance": imb,
            "reducible": is_reducible(succ, n),
            "irreducible_pair": two_node_irreducible(succ, n)}


def mutate(inst, rng):
    """Five legal mutations. Each is rejected unless the result is still a valid
    one-entry binary CFG with a conserving grid profile, so the search never
    evaluates a graph a compiler could not have emitted."""
    n = inst["n"]
    succ = [list(s) for s in inst["succ"]]
    prob = list(inst["prob"])
    for _try in range(60):
        kind = rng.choice(("prob", "prob", "rewire", "rewire", "swap", "exits",
                           "loop"))
        if kind == "prob":
            act = [u for u in range(n) if succ[u]]
            if not act:
                continue
            u = rng.choice(act)
            prob[u] = rng.choice(HOT if succ[u][0] < u else PROBS)
            break
        if kind == "rewire":
            act = [u for u in range(n) if succ[u]]
            if not act:
                continue
            u = rng.choice(act)
            slot = rng.randrange(2)
            pool = [v for v in range(n) if v != u and v != 0 and v != succ[u][1 - slot]]
            if not pool:
                continue
            succ[u][slot] = rng.choice(pool)
            normalize_back(succ)
            break
        if kind == "swap":
            act = [u for u in range(n) if len(succ[u]) == 2]
            if not act:
                continue
            u = rng.choice(act)
            succ[u] = succ[u][::-1]
            prob[u] = 1.0 - prob[u]
            break
        if kind == "exits":
            act = [u for u in range(1, n) if succ[u]]
            if not act:
                continue
            u = rng.choice(act)
            if rng.random() < 0.5:
                succ[u] = []
            else:
                pool = [v for v in range(n) if v != u and v != 0]
                a, b = rng.sample(pool, 2)
                succ[u] = [a, b]
                prob[u] = rng.choice(PROBS)
            break
        # "loop": install a back edge from a late block to an early one
        late = [u for u in range(3, n) if len(succ[u]) == 2]
        early = [u for u in range(1, n) if u not in (0,)]
        if not late or not early:
            continue
        u = rng.choice(late)
        pool = [x for x in early if x != u and x != 0 and x not in succ[u]]
        if not pool:
            continue
        succ[u][rng.randrange(2)] = rng.choice(pool)
        normalize_back(succ)
        break
    if not valid_cfg(succ, n):
        return None
    edges, imb = profile(succ, prob, n)
    if edges is None or imb > MAX_IMBALANCE:
        return None
    return {"name": inst["name"] + ">", "mode": inst["mode"], "n": n, "succ": succ,
            "prob": prob, "edges": edges, "imbalance": imb,
            "reducible": is_reducible(succ, n),
            "irreducible_pair": two_node_irreducible(succ, n)}


# ----------------------------------------------------------------- evaluation

def arm_orders(inst, betas):
    """Every cheap arm's layout, in one pass, all entry-pinned permutations."""
    e, n = inst["edges"], inst["n"]
    succ, _ = H.adj(e, n)
    out = {"rpo": H._rpo(succ, n, 0), "mbp": H.llvm_mbp(e, n, 0)}
    for beta in betas:
        out[f"exttsp{beta}"] = H.bolt_ext_tsp(e, n, 0, beta=beta)
    out["exttsp_ls"] = H.bolt_ext_tsp_ls(e, n, 0, beta=0.5)
    out["greedy"] = L.greedy_layout(e, n, 0)
    return out


def eval_instance(inst, betas=CENSUS_BETAS, exact=True, with_ls=True):
    """Bill every arm in fall-through weight against an exact optimum.

    `opt` is the Held-Karp answer whenever n <= --dp-cap, so `ratio` is a measured
    loss. Above the cap the DP is not run and the denominator falls back to
    `best_known` - the best order any arm produced - which can only *understate*
    the loss, never invent one.
    """
    e, n = inst["edges"], inst["n"]
    total = L.total_freq(e)
    if total <= 0:
        return None
    orders = arm_orders(inst, betas)
    if with_ls:
        lay, _ = L.local_search(e, orders["greedy"], entry=0)
        orders["greedy_ls"] = lay
    opt_w, opt_o, proved = None, None, False
    if exact and n <= L.EXACT_CAP:
        cost, order, ok = L.held_karp(e, n)
        if ok:
            opt_w, opt_o, proved = total - cost, order, True
            if abs(L.fall_weight(e, order) - opt_w) > 1e-9:
                return None                       # DP self-inconsistent: drop row
    best_known = max(L.fall_weight(e, o) for o in orders.values())
    ref = opt_w if proved else best_known
    if not ref or ref <= 0:
        return None
    fall = {k: L.fall_weight(e, o) for k, o in orders.items()}
    ratios = {k: (ref - v) / ref for k, v in fall.items()}
    row = {"name": inst["name"], "mode": inst["mode"], "n": n, "m": len(e),
           "reducible": inst["reducible"], "total": round(total, 6),
           "imbalance": round(inst["imbalance"], 6), "proved": proved,
           "opt": round(opt_w, 6) if proved else None,
           "best_known": round(best_known, 6),
           "fall": {k: round(v, 6) for k, v in fall.items()},
           "ratio": {k: round(v, 6) for k, v in ratios.items()},
           "mbp_loss": round(ratios["mbp"], 6),
           "exttsp_loss": round(max(ratios[f"exttsp{b}"] for b in betas), 6),
           "rpo_loss": round(ratios["rpo"], 6),
           "live_loss": None}          # filled by phase C, the real llc pass
    if not proved:
        row["note"] = "denominator is best_known (lower bound on the optimum)"
    return row, orders, opt_o


# ------------------------------------------------------- exact certification

def certify(inst, a, ev, opt_w, opt_o, proved, inv):
    """Cross-check the DP answer with brute force and Z3 where they are affordable."""
    e, n = inst["edges"], inst["n"]
    method = "subset_dp" if proved else "best_known"
    if proved and n <= a.brute_cap:
        bf = V.brute_force(e, n)
        inv["brute_checks"] = inv.get("brute_checks", 0) + 1
        if bf is not None and abs(bf[0] - (L.total_freq(e) - opt_w)) > 1e-9:
            inv["brute_disagree"] = inv.get("brute_disagree", 0) + 1
            method += "+brute_DISAGREE"
        else:
            method += "+brute"
    cross = False
    if n <= a.z3_cap and V.Z3 and (not proved or a.z3_cross > 0):
        # confirm_optimum wants the incumbent in integer grid units, and answers
        # "proved"/"refuted"/"unknown" - not sat/unsat. Passing the float frequency
        # here would ask a trivially satisfiable question and "prove" nothing.
        verdict, res = V.confirm_optimum(e, n, int(round(opt_w * GRID)),
                                         timeout_ms=a.z3_ms)
        inv["z3_checks"] = inv.get("z3_checks", 0) + 1
        if verdict == "proved":
            method += "+z3_proved"
            cross = True
        elif verdict == "refuted":
            inv["z3_refuted"] = inv.get("z3_refuted", 0) + 1
            inv["z3_refutation"] = {"name": inst["name"], "order": res.get("order"),
                                    "weight": res.get("weight")}
            proved = False
            method += "+z3_REFUTED"
        else:
            method += "+z3_unknown"
    return proved, method, cross


# --------------------------------------------------------- the annealer arm

def anneal_arm(inst, a, opt_w):
    """qbsolve 200 ms x 8 replicas with top-k: the T04 config that was already
    saturating this encoding. Its accuracy invariants are carried through - the
    energy the solver reports must equal the exact energy of the vector it
    returns, and no coefficient may be rounded in float32."""
    e, n = inst["edges"], inst["n"]
    try:
        r = L.solve_layout(e, n, budget_ms=a.anneal_ms, replicas=8, top_k=4,
                           seed=a.seed, name="T05")
    except Exception as exc:                                    # noqa: BLE001
        return {"error": str(exc)[:200]}
    lay = r.get("best_topk_layout") or r.get("layout") or []
    legal = isinstance(lay, list) and len(lay) == n and sorted(lay) == list(range(n))
    fall = L.fall_weight(e, lay) if legal else 0.0
    rw = [w for w in (r.get("warnings") or [])
          if any(t in w.lower() for t in ("float32", "round"))]
    return {"fall": round(fall, 6), "layout": lay if legal else None,
            "legal": legal, "proved_gap": (round(opt_w - fall, 6) if opt_w else None),
            "energy_mismatch": r.get("energy_mismatch"),
            "shift_identity": r.get("shift_identity"),
            "float32_rounded": r.get("float32_rounded"),
            "rounding_warnings": len(rw), "raw_candidates": r.get("n_candidates"),
            "budget_met": r.get("budget_met"), "runtime_ms": r.get("runtime_ms")}


def strong_arms(inst, a):
    """Classical search references: hill-climb and multi-start ILS, the arm that
    was within 0.04% of exact on T04. If these reach the optimum, a loss above is
    a property of MBP/ExtTSP and not of the problem being hard."""
    e, n = inst["edges"], inst["n"]
    g = L.greedy_layout(e, n, 0)
    gls, _mv = L.local_search(e, g, entry=0)
    gil, _cost, _kicks = L.iterated_local_search(e, n, iters=a.ils_iters,
                                                 entry=0, seed=11)
    return {"greedy": L.fall_weight(e, g), "greedy_ls": L.fall_weight(e, gls),
            "greedy_ils": L.fall_weight(e, gil), "ils_layout": gil}


# ------------------------------------------------------------ live llc arm

def live_arm(edges, n, orders, out_dir, stem, a):
    """Emit .ll files, validate them with the real toolchain, and read back what
    llc decided.

    Three layouts are exported per case: `rpo` (the textual order a frontend
    leaves, i.e. the input to MachineBlockPlacement), `mbp` (the port's own
    answer) and `opt` (the certified optimum as text - the stronger adversarial
    test, because if the production pass destroys an order that was provably best
    then the counterexample is not an artifact of a bad starting layout).
    """
    res = {}
    for tag, order in orders.items():
        if not order:
            continue
        path = os.path.join(out_dir, f"{stem}_{tag}.ll")
        note = ("arms are scored in captured fall-through weight (the T04 metric); "
                f"blocks are written here in the {tag} order; branch_weights are the "
                f"integers q of the q/{GRID} profile (f x {GRID}), so llc optimises "
                f"exactly the profile that was scored")
        with open(path, "w") as fh:
            fh.write(H.emit_ll(edges, n, order=order, fname=stem.replace("_", ""),
                               note=note))
        checks, ok = H.verify_ll(path)
        ids, intact = (H.llc_layout(path, n, opt=2, llc=a.llc) if a.live
                       else ([], False))
        rec = {"file": os.path.basename(path), "valid": ok,
               "verify": {k: v["rc"] for k, v in checks.items()},
               "stderr": {k: v["stderr"] for k, v in checks.items() if v["stderr"]}}
        if intact:
            rec["live_o2_order"] = ids
            rec["live_o2_fall"] = round(L.fall_weight(edges, ids), 6)
            rec["live_intact"] = True
        else:
            rec["live_intact"] = False
            rec["live_o2_order"] = ids
        res[tag] = rec
    return res


def live_screen(inst, row, a, tmp_dir):
    """Authoritative arm: the layout the installed llc actually emits.

    The ports above are models of published algorithms; llc is the production
    pass itself. It is fed the frontend (RPO) text order, which is what a real
    compilation would hand MachineBlockPlacement, and its machine-block labels
    carry the IR block names back out. The answer is `None` - never a number -
    when the machine CFG is not the graph that was scored, because a folded CFG
    has a different fall-through budget and any loss billed against it would be
    an artifact of SimplifyCFG rather than of the layout.
    """
    if not a.live:
        return None
    e, n = inst["edges"], inst["n"]
    succ, _ = H.adj(e, n)
    order = H._rpo(succ, n, 0)
    path = os.path.join(tmp_dir, "scr%06d.ll" % row["i"])
    try:
        with open(path, "w") as fh:
            fh.write(H.emit_ll(e, n, order=order, fname="scr%06d" % row["i"],
                               note="T05 live screening"))
    except OSError:
        return None
    ids, intact = H.llc_layout(path, n, opt=2, llc=a.llc)
    if os.path.exists(path):
        os.unlink(path)
    ref = row["opt"] if row["proved"] else row["best_known"]
    if not intact or not ref:
        return None
    return (ref - L.fall_weight(e, ids)) / ref


def screen_live(rows, insts, a, inv):
    """Phase C: run every candidate past llc. Cheap (one subprocess per graph) and
    unbiasing - the ranking is over measured production behaviour, not over a
    port's agreement with itself."""
    tmp = tempfile.mkdtemp(prefix="t05scr-")
    budget = LAB.Budget(a.live_secs)
    order = sorted(rows, key=lambda r: (r["n"], -max(r["mbp_loss"], r["exttsp_loss"])))
    gaps = []
    for r in order[:a.live_screen]:
        if budget.exhausted():
            break
        v = live_screen(insts[r["i"]], r, a, tmp)
        inv["live_llc_calls"] = inv.get("live_llc_calls", 0) + 1
        if v is None:
            inv["live_rows_folded"] = inv.get("live_rows_folded", 0) + 1
        else:
            r["live_loss"] = round(v, 6)
            r["port_live_gap"] = round(v - r["mbp_loss"], 6)
            inv["live_rows_intact"] = inv.get("live_rows_intact", 0) + 1
            if v > 0:
                inv["live_rows_lost"] = inv.get("live_rows_lost", 0) + 1
            gaps.append(v - r["mbp_loss"])
    if gaps:
        gaps.sort()
        inv["port_vs_live_gap_mean"] = round(sum(gaps) / len(gaps), 6)
        inv["port_vs_live_gap_median"] = round(gaps[len(gaps) // 2], 6)
        inv["port_vs_live_gap_worst"] = round(gaps[-1], 6)
        inv["port_vs_live_gap_rows"] = len(gaps)
        # gap = live_loss - mbp_port_loss. A POSITIVE gap means production lost more
        # than the port predicted (the port understated the heuristic's weakness); a
        # NEGATIVE gap means the port claimed losses production does not actually have,
        # which is the strawman direction and the one that would inflate this theorem.
        inv["port_understates_rows"] = sum(1 for g in gaps if g > 1e-9)
        inv["port_overstates_rows"] = sum(1 for g in gaps if g < -1e-9)
        inv["port_exact_rows"] = sum(1 for g in gaps if abs(g) <= 1e-9)
    shutil.rmtree(tmp, ignore_errors=True)
    inv["live_screen_secs"] = round(budget.elapsed(), 3)
    return rows


# -------------------------------------------------------------------- search

def search(a, inv):
    """Phase A: family census with exact optima. Phase B: per-arm mutation hill
    climb, because the MBP-worst graph and the ExtTSP-worst graph are different
    graphs."""
    budget = LAB.Budget(a.search_budget)
    sizes = [int(x) for x in a.sizes.split(",") if x.strip()]
    modes = [m for m in a.modes.split(",") if m]
    insts, rows, seen = [], [], set()

    def fingerprint(edges, n):
        return (n, tuple(sorted((u, v, round(f, 9)) for u, v, f in edges)))

    def consider(inst):
        if inst is None:
            return
        fp = fingerprint(inst["edges"], inst["n"])
        if fp in seen:
            return
        seen.add(fp)
        res = eval_instance(inst, betas=CENSUS_BETAS)
        if res is None:
            return
        row, orders, opt_o = res
        inv["evaluated"] = inv.get("evaluated", 0) + 1
        idx = len(insts)
        insts.append(inst)
        row["i"] = idx
        rows.append(row)
        return idx

    census_ok = 0
    for n in sizes:
        before = inv.get("evaluated", 0)
        for mode in modes:
            for k in range(a.per_cell):
                if budget.exhausted():
                    break
                rng = random.Random((a.seed * 1000003 + n * 9001 + k * 31 +
                                     _h(mode)) % (1 << 61))
                consider(make_instance(rng.randrange(1 << 30), n, mode))
        census_ok += inv.get("evaluated", 0) - before
        if budget.exhausted():
            break

    def climb(key, label):
        seeds = sorted((r for r in rows if r[key] > 0),
                       key=lambda r: (-r[key], r["n"]))[:a.pop]
        if not seeds:                             # nothing lost yet: climb anyway
            seeds = sorted(rows, key=lambda r: r["n"])[:a.pop]
        cur = [(r[key], r["i"]) for r in seeds]
        gens, rng = 0, random.Random(a.seed * 7 + len(label))
        while gens < a.gens and not budget.exhausted():
            gens += 1
            nxt = []
            for val, idx in cur:
                best = (val, idx)
                for _ in range(a.brute):
                    if budget.exhausted():
                        break
                    m = mutate(insts[idx], rng)
                    if m is None:
                        continue
                    fp = fingerprint(m["edges"], m["n"])
                    if fp in seen:
                        continue
                    res = eval_instance(m, betas=CENSUS_BETAS)
                    if res is None:
                        continue
                    seen.add(fp)
                    inv["evaluated"] = inv.get("evaluated", 0) + 1
                    nidx = len(insts)
                    insts.append(m)
                    rows.append(res[0])
                    res[0]["i"] = nidx
                    if res[0][key] > best[0] + 1e-12:
                        best = (res[0][key], nidx)
                nxt.append(best)
            nxt.sort(key=lambda t: -t[0])
            cur = nxt[:a.pop]
        top = rows[cur[0][1]] if cur else None
        inv[f"climb_{label}_gens"] = gens
        return top

    tops = {}
    for key, label in (("mbp_loss", "mbp"), ("exttsp_loss", "exttsp"),
                       ("rpo_loss", "rpo")):
        tops[label] = climb(key, label)
        if tops[label] is not None:
            tops[label] = tops[label]["i"]

    def live_climb():
        """Hill climb on measured production behaviour. A port-only study can only
        find graphs the model dislikes; this one mutates toward the loss the
        installed llc really takes, with the exact DP answer as denominator."""
        seeds = sorted((r for r in rows if r["live_loss"] is not None),
                       key=lambda r: (-r["live_loss"], r["n"]))[:a.pop]
        if not seeds:
            return None
        tmp = tempfile.mkdtemp(prefix="t05live-")
        budget2 = LAB.Budget(a.live_secs * 0.6)
        cur = [(r["live_loss"], r["i"]) for r in seeds]
        rng, gens = random.Random(a.seed * 13 + 7), 0
        while gens < a.gens and not budget2.exhausted():
            gens += 1
            nxt = []
            for val, idx in cur:
                best = (val, idx)
                for _ in range(a.brute):
                    if budget2.exhausted():
                        break
                    m = mutate(insts[idx], rng)
                    if m is None:
                        continue
                    fp = fingerprint(m["edges"], m["n"])
                    if fp in seen:
                        continue
                    res = eval_instance(m, betas=CENSUS_BETAS)
                    if res is None:
                        continue
                    seen.add(fp)
                    inv["evaluated"] = inv.get("evaluated", 0) + 1
                    nidx = len(insts)
                    insts.append(m)
                    res[0]["i"] = nidx
                    rows.append(res[0])
                    v = live_screen(m, res[0], a, tmp)
                    inv["live_llc_calls"] = inv.get("live_llc_calls", 0) + 1
                    if v is None:
                        inv["live_rows_folded"] = inv.get("live_rows_folded", 0) + 1
                        continue
                    res[0]["live_loss"] = round(v, 6)
                    res[0]["port_live_gap"] = round(v - res[0]["mbp_loss"], 6)
                    inv["live_rows_intact"] = inv.get("live_rows_intact", 0) + 1
                    if v > 0:
                        inv["live_rows_lost"] = inv.get("live_rows_lost", 0) + 1
                    if v > best[0] + 1e-12:
                        best = (v, nidx)
                nxt.append(best)
            nxt.sort(key=lambda t: -t[0])
            cur = nxt[:a.pop]
        shutil.rmtree(tmp, ignore_errors=True)
        inv["live_climb_gens"] = gens
        keep = [r for r in rows if r["live_loss"] is not None]
        top = max(keep, key=lambda r: (r["live_loss"], -r["n"])) if keep else None
        return top

    if a.live:
        screen_live(rows, insts, a, inv)
        top = live_climb()
        if top is not None:
            tops["live"] = top["i"]
        losers = [r for r in rows if (r["live_loss"] or 0) > 0]
        if losers:
            smallest = min(losers, key=lambda r: (r["n"], -r["live_loss"]))
            tops["live_min"] = smallest["i"]
            inv["live_min_n"] = smallest["n"]
            inv["live_min_loss_pct"] = round(100 * smallest["live_loss"], 3)
    return rows, insts, tops


def _h(s):
    return sum((i + 1) * ord(c) for i, c in enumerate(s)) % 9973


# ---------------------------------------------------------------- finalists

def collect(a, doc, inv, rows, insts, tops):
    """Certify, anneal, export. A case reaches findings/t05_cases/ only if an
    exact reference proved the optimum and the loss survives the full beta grid.

    Candidates are ranked with the live arm first when llc gave an answer, so the
    exported .ll files are counterexamples to the production pass and not merely
    to the ports; the port-driven tops are kept in the pool as well, because a
    port loss with a folded or optimal live run is still a finding about the model."""
    out_dir = os.path.join(os.path.dirname(os.path.abspath(a.out)), "t05_cases")
    os.makedirs(out_dir, exist_ok=True)
    pool, order = [], []

    def lv(r):
        return r["live_loss"] if r["live_loss"] is not None else -1.0

    def pv(r):
        return max(r["mbp_loss"], r["exttsp_loss"], r["rpo_loss"])

    for label in ("live", "live_min", "mbp", "exttsp", "rpo"):
        if tops.get(label) is not None:
            order.append((label, tops[label]))
    for r in sorted(rows, key=lambda x: (-lv(x), -pv(x), x["n"]))[:a.pop]:
        order.append(("live" if lv(r) > 0 else "port", r["i"]))
    for r in sorted(rows, key=lambda x: (-pv(x), x["n"]))[:a.pop]:
        order.append(("port", r["i"]))
    seen = set()
    for label, idx in order:
        if len(pool) >= a.cases * 4 or idx in seen:
            continue
        seen.add(idx)
        pool.append((label, insts[idx], rows_by_index(rows, idx)))
    cases = []
    for label, inst, ev in pool:
        e, n = inst["edges"], inst["n"]
        total = L.total_freq(e)
        opt_w = ev["opt"] if ev["proved"] else ev["best_known"]
        orders = arm_orders(inst, BETAS)
        opt_cost, opt_o, ok = L.held_karp(e, n) if n <= L.EXACT_CAP else (None, None, False)
        if ok:
            opt_w, opt_o = total - opt_cost, opt_o
        proved, method, _c = certify(inst, a, ev, opt_w, opt_o, bool(ok), inv)
        if not proved or not opt_w:
            inv["rejected_unproved"] = inv.get("rejected_unproved", 0) + 1
            continue
        fall = {k: L.fall_weight(e, o) for k, o in orders.items()}
        fall["greedy"] = L.fall_weight(e, orders["greedy"])
        strong = strong_arms(inst, a)
        ann = anneal_arm(inst, a, opt_w) if not a.no_anneal else {"skipped": True}
        for k in ("float32_rounded", "rounding_warnings"):
            inv[k + "_total"] = inv.get(k + "_total", 0) + int(ann.get(k) or 0)
        inv["energy_mismatch_max"] = max(inv.get("energy_mismatch_max", 0.0),
                                         float(ann.get("energy_mismatch") or 0.0))
        inv["anneal_calls"] = inv.get("anneal_calls", 0) + 1
        ratio = {k: round((opt_w - v) / opt_w, 6) for k, v in fall.items()}
        ratio.update({k: round((opt_w - v) / opt_w, 6)
                      for k, v in strong.items() if k != "ils_layout"})
        if ann.get("legal"):
            ratio["annealed_topk"] = round((opt_w - ann["fall"]) / opt_w, 6)
        ext_best = max(ratio[f"exttsp{b}"] for b in BETAS)
        live_ref = ev.get("live_loss") if ev else None
        case = {"label": label, "name": inst["name"], "mode": inst["mode"],
                "n": n, "m": len(e), "reducible": inst["reducible"],
                "irreducible_pair": inst.get("irreducible_pair"),
                "back_edges": back_edges(inst["succ"], n),
                "cycle_edges": cycle_edges(inst["succ"], n),
                "edges": [[u, v, f] for u, v, f in e],
                "succ": inst["succ"], "prob": [round(p, 4) for p in inst["prob"]],
                "imbalance": round(inst["imbalance"], 6), "total_freq": round(total, 6),
                "opt_fall": round(opt_w, 6), "opt_order": opt_o,
                "cert": method, "proved": proved, "fall": fall, "ratio": ratio,
                "screen_live_loss": live_ref,
                "strong": {k: round(v, 6) for k, v in strong.items()
                           if k != "ils_layout"},
                "annealed": ann,
                "exttsp_ratios": {str(b): ratio[f"exttsp{b}"] for b in BETAS}}
        if (ratio["mbp"] <= 0 and ext_best <= 0 and ratio["rpo"] <= 0
                and not (live_ref and live_ref > 0)):
            # no arm loses and the production pass did not either: nothing to ship
            inv["rejected_no_loss"] = inv.get("rejected_no_loss", 0) + 1
            continue
        succ, _ = H.adj(e, n)
        expo = {"rpo": H._rpo(succ, n, 0), "mbp": orders["mbp"], "opt": opt_o}
        stem = f"case{len(cases) + 1:02d}"
        case["files"] = live_arm(e, n, expo, out_dir, stem, a)
        for rec in case["files"].values():
            if rec.get("live_intact"):
                inv["live_intact"] = inv.get("live_intact", 0) + 1
                rec["live_o2_loss"] = round((opt_w - rec["live_o2_fall"]) / opt_w, 6)
            if not rec["valid"]:
                inv["ll_invalid"] = inv.get("ll_invalid", 0) + 1
        # llc determinism: the screening pass and the export must agree, otherwise
        # the number in the artifact would depend on which code path produced it
        scr, rpo = case["screen_live_loss"], case["files"].get("rpo", {})
        if scr is not None and rpo.get("live_intact"):
            if abs(scr - (rpo.get("live_o2_loss") or 0.0)) > 1e-6:
                inv["live_screen_mismatch"] = inv.get("live_screen_mismatch", 0) + 1
            else:
                inv["live_screen_confirmed"] = inv.get("live_screen_confirmed", 0) + 1
        for o in list(orders.values()) + [opt_o]:
            if sorted(o) != list(range(n)) or o[0] != 0:
                inv["bad_permutation"] = inv.get("bad_permutation", 0) + 1
        cases.append(case)
        if len(cases) >= a.cases:
            break
    return cases, out_dir


def rows_by_index(rows, idx):
    for r in rows:
        if r.get("i") == idx:
            return r
    return None


# ----------------------------------------------------------------------- main

def selfcheck():
    """Generator + scoring sanity, no solver, no llc."""
    print("grid:", GRID, "betas:", BETAS, "probs:", PROBS)
    stats = {}
    for mode in ("loop", "diamond", "ladder", "irreducible", "random"):
        made = red = 0
        for k in range(400):
            it = make_instance(1000 + k, 9, mode)
            if it is None:
                continue
            made += 1
            red += it["reducible"]
            assert valid_cfg(it["succ"], it["n"]), it
            assert all(0 not in s for s in it["succ"]), it
        stats[mode] = (made, red)
    print("made/reducible per 400 tries:", stats)
    it = make_instance(7, 8, "loop")
    e, n = it["edges"], it["n"]
    print("cfg   :", it["succ"])
    print("prob  :", [round(p, 3) for p in it["prob"]])
    print("counts:", [round(x, 4) for x in solve_flow(it["succ"], it["prob"], n)])
    print("edges :", [(u, v, f) for u, v, f in e][:8], "...")
    print("imb   :", round(it["imbalance"], 6), "reducible:", it["reducible"])
    row, orders, opt_o = eval_instance(it)
    print("fall  :", row["fall"])
    print("ratio :", row["ratio"])
    assert row["proved"] and opt_o[0] == 0 and sorted(opt_o) == list(range(n))
    ll = H.emit_ll(e, n, order=opt_o, fname="selfcheck")
    p = "/tmp/t05_selfcheck.ll"
    open(p, "w").write(ll)
    checks, ok = H.verify_ll(p)
    print("verify:", {k: v["rc"] for k, v in checks.items()}, "ok", ok)
    ids, intact = H.llc_layout(p, n, 0)
    print("live-O0 intact:", intact, "reproduces opt:", ids == list(opt_o))
    print("selfcheck OK")


def main():
    ap = argparse.ArgumentParser(description="T05 adversarial CFG search")
    ap.add_argument("--time-budget", type=float, default=240.0)
    ap.add_argument("--sizes", default="5,6,7,8,9,10,11,12,13")
    ap.add_argument("--modes", default="loop,diamond,ladder,irreducible,random")
    ap.add_argument("--per-cell", type=int, default=12)
    ap.add_argument("--pop", type=int, default=10)
    ap.add_argument("--gens", type=int, default=12)
    ap.add_argument("--brute", type=int, default=6)
    ap.add_argument("--dp-cap", type=int, default=13,
                    help="largest n for the exact Held-Karp answer (~30 ms at 13)")
    ap.add_argument("--brute-cap", type=int, default=7)
    ap.add_argument("--z3-cap", type=int, default=14)
    ap.add_argument("--z3-cross", type=int, default=3,
                    help="how many exported cases get a Z3 confirmation")
    ap.add_argument("--z3-ms", type=int, default=4000)
    ap.add_argument("--ils-iters", type=int, default=40)
    ap.add_argument("--cases", type=int, default=5)
    ap.add_argument("--seed", type=int, default=5)
    ap.add_argument("--anneal-ms", type=int, default=200)
    ap.add_argument("--search-fraction", type=float, default=0.55)
    ap.add_argument("--live-secs", type=float, default=40.0,
                    help="budget for llc screening; 60%% of it goes to the live climb")
    ap.add_argument("--live-screen", type=int, default=1200,
                    help="max candidates handed to llc before certification")
    ap.add_argument("--llc", default=os.environ.get("LLC", "llc"))
    ap.add_argument("--no-anneal", action="store_true")
    ap.add_argument("--no-live", action="store_true")
    ap.add_argument("--selfcheck", action="store_true")
    ap.add_argument("--out", default=os.path.join(HERE, "..", "findings",
                                                  "T05_adversarial_cfg.json"))
    a = ap.parse_args()
    if a.selfcheck:
        return selfcheck()

    L.EXACT_CAP = max(L.EXACT_CAP, min(a.dp_cap, 15))
    a.live = not a.no_live
    if a.live:
        try:
            a.llc_version = H.llc_version(a.llc)
        except Exception:                                    # noqa: BLE001
            a.llc_version = "unknown"
    else:
        a.llc_version = None
    a.search_budget = a.time_budget * a.search_fraction
    doc = LAB.new_doc(
        "T05", "Adversarial CFGs: worst fall-through loss for LLVM MBP and BOLT ExtTSP",
        "Held-Karp subset DP on every evaluated instance (n <= %d), brute force "
        "below n <= %d, Z3 ordering polytope confirmation, and the real "
        "MachineBlockPlacement order read out of the installed llc"
        % (a.dp_cap, a.brute_cap),
        {"sizes": a.sizes, "modes": a.modes, "per_cell": a.per_cell, "pop": a.pop,
         "gens": a.gens, "brute": a.brute, "dp_cap": a.dp_cap,
         "brute_cap": a.brute_cap, "z3_cap": a.z3_cap, "z3_cross": a.z3_cross,
         "z3_ms": a.z3_ms, "betas": list(BETAS), "census_betas": list(CENSUS_BETAS),
         "quant_grid": GRID, "probs": list(PROBS), "hot_probs": list(HOT),
         "max_imbalance": round(MAX_IMBALANCE, 6), "count_cap": COUNT_CAP,
         "anneal_config": "off" if a.no_anneal else f"{a.anneal_ms}x8 topk4",
         "ils_iters": a.ils_iters, "live_llc": not a.no_live, "llc": a.llc,
         "llc_version": a.llc_version,
         "live_secs": a.live_secs, "live_screen": a.live_screen,
         "seed": a.seed, "time_budget": a.time_budget,
         "metric": "captured fall-through weight; loss = (opt - arm) / opt",
         "profile": "stationary flow solved exactly, then snapped to q/64; the "
                    "same q is emitted as branch_weights, so llc reads the very "
                    "profile the QUBO optimised"})
    inv = {}
    t0 = time.time()
    rows, insts, tops = search(a, inv)
    inv["search_secs"] = round(time.time() - t0, 3)
    inv["rows"] = len(rows)
    inv["proved_rows"] = sum(1 for r in rows if r["proved"])
    cases, out_dir = collect(a, doc, inv, rows, insts, tops)
    doc["status"] = ("complete" if cases and all(
        f.get("valid") and f.get("live_intact")
        for c in cases for f in c["files"].values()) else
        "cases-exported-but-unverified" if cases else "no-counterexample")
    # What THIS run re-derived by itself. lablib's default is {reverified: 0,
    # mismatched: 0}, which next to a theorem whose entire value is that its numbers
    # are checked twice would read as "nothing was checked". The independent pass that
    # re-derives the exported claims from the artifact alone is a separate file, and is
    # referenced here rather than copied.
    exported = [f for c in cases for f in c["files"].values()]
    doc["audit"] = {
        "reverified": inv.get("brute_checks", 0) + inv.get("z3_checks", 0),
        "mismatched": (inv.get("brute_disagree", 0) + inv.get("z3_refuted", 0)
                       + inv.get("bad_permutation", 0) + inv.get("ll_invalid", 0)
                       + inv.get("live_screen_mismatch", 0)),
        "brute_cases": inv.get("brute_checks", 0),
        "z3_cases": inv.get("z3_checks", 0),
        # the negative control (opt-1 must be REFUTED) is run by t05_audit.py, not here:
        # this script only proves the incumbent, so it does not claim that check
        "ll_files_checked": len(exported),
        "ll_files_valid": sum(1 for f in exported if f.get("valid")),
        "live_intact_files": sum(1 for f in exported if f.get("live_intact")),
        "independent_audit": "findings/T05_audit_report.json",
    }
    doc["rows"] = sorted(rows, key=lambda r: (-max(r["mbp_loss"], r["exttsp_loss"]),
                                              r["n"]))[:300]
    doc["cases"] = cases
    doc["invariant"] = inv

    def best_ext(c):
        return max(c["exttsp_ratios"].values())

    loss_of = lambda c: max(c["ratio"]["mbp"], best_ext(c), c["ratio"]["rpo"],
                            c["screen_live_loss"] or 0.0)
    exported = sorted(cases, key=lambda c: (-loss_of(c), c["n"]))
    minimal = {}
    for arm, getter in (("mbp", lambda c: c["ratio"]["mbp"]),
                        ("exttsp", best_ext),
                        ("rpo_frontend", lambda c: c["ratio"]["rpo"]),
                        ("live_llc", lambda c: c["files"].get("rpo", {}).get(
                            "live_o2_loss") or -1.0)):
        cand = [c for c in cases if getter(c) > 0]
        if cand:
            m = min(cand, key=lambda c: (c["n"], -getter(c)))
            minimal[arm] = {"n": m["n"], "name": m["name"], "mode": m["mode"],
                            "reducible": m["reducible"],
                            "loss_pct": round(100 * getter(m), 3),
                            "file": m["files"].get("rpo", {}).get("file")}
    live_rows = [r for r in rows if r["live_loss"] is not None]
    live_losers = [r for r in live_rows if r["live_loss"] > 0]
    if live_losers:
        m = min(live_losers, key=lambda r: (r["n"], -r["live_loss"]))
        minimal["live_llc_screened"] = {
            "n": m["n"], "name": m["name"], "mode": m["mode"],
            "reducible": m["reducible"], "proved": m["proved"],
            "loss_pct": round(100 * m["live_loss"], 3),
            "smallest_n": m["n"],
            "n_shrinking": sorted({r["n"] for r in live_losers})}
    by_mode = {}
    for r in rows:
        d = by_mode.setdefault(r["mode"], {"rows": 0, "loss": 0, "worst": 0.0})
        d["rows"] += 1
        d["loss"] += 1 if max(r["mbp_loss"], r["exttsp_loss"]) > 0 else 0
        d["worst"] = max(d["worst"], max(r["mbp_loss"], r["exttsp_loss"]))
    # per-size census over the WHOLE row population (doc["rows"] is only the top-300
    # sample), because the headline is "the loss already appears at n=5": without this
    # the reader cannot tell where the measured sizes end and the search's own
    # live-screening budget truncates them
    by_n = {}
    for r in rows:
        d = by_n.setdefault(r["n"], {"rows": 0, "proved": 0, "mbp_lost": 0,
                                     "ext_lost": 0, "worst_mbp": 0.0, "worst_ext": 0.0,
                                     "live_measured": 0, "live_lost": 0,
                                     "worst_live": 0.0})
        d["rows"] += 1
        d["proved"] += 1 if r["proved"] else 0
        d["mbp_lost"] += 1 if r["mbp_loss"] > 0 else 0
        d["ext_lost"] += 1 if r["exttsp_loss"] > 0 else 0
        d["worst_mbp"] = max(d["worst_mbp"], r["mbp_loss"])
        d["worst_ext"] = max(d["worst_ext"], r["exttsp_loss"])
        if r["live_loss"] is not None:
            d["live_measured"] += 1
            d["live_lost"] += 1 if r["live_loss"] > 0 else 0
            d["worst_live"] = max(d["worst_live"], r["live_loss"])
    by_n = {n: {k: (round(v, 6) if isinstance(v, float) else v)
                for k, v in d.items()} for n, d in sorted(by_n.items())}
    doc["summary"] = {
        "evaluated": inv.get("evaluated", 0),
        "rows_kept": len(rows),
        "rows_serialized": len(doc["rows"]),
        "exact_proved_rows": inv["proved_rows"],
        "cases_certified": len(cases),
        "census_by_n": by_n,
        "live_n_range": [min(r["n"] for r in rows if r["live_loss"] is not None),
                         max(r["n"] for r in rows if r["live_loss"] is not None)]
                        if any(r["live_loss"] is not None for r in rows) else None,
        "loss_by_mode": by_mode,
        "mbp_lost_rows": sum(1 for r in rows if r["mbp_loss"] > 0),
        "exttsp_lost_rows": sum(1 for r in rows if r["exttsp_loss"] > 0),
        "live_llc_calls": inv.get("live_llc_calls", 0),
        "live_rows_measured": len(live_rows),
        "live_rows_folded": inv.get("live_rows_folded", 0),
        "live_rows_lost": len(live_losers),
        # the same population counted two ways: the incremental counters written
        # inside the two llc phases, and the rows list read back at reporting time
        "live_counter_mismatch": (inv.get("live_rows_intact", 0) - len(live_rows)
                                  + inv.get("live_rows_lost", 0) - len(live_losers)),
        "worst_live_llc_row_loss_pct": round(100 * max((r["live_loss"] for r in live_rows),
                                                       default=0), 3),
        "port_vs_live": {k: v for k, v in inv.items() if k.startswith("port_")},
        "worst_mbp_loss_pct": round(100 * max((r["mbp_loss"] for r in rows), default=0), 3),
        "worst_exttsp_loss_pct": round(100 * max((r["exttsp_loss"] for r in rows),
                                                 default=0), 3),
        "worst_live_llc_loss_pct": round(100 * max(
            (f["live_o2_loss"] for c in cases for f in c["files"].values()
             if f.get("live_intact")), default=0), 3),
        "annealed_matches_optimum": sum(1 for c in cases
                                        if c["ratio"].get("annealed_topk") == 0.0),
        "ils_matches_optimum": sum(1 for c in cases
                                   if c["ratio"].get("greedy_ils") == 0.0),
        "minimal_counterexample": minimal,
        "top_cases": [{"name": c["name"], "n": c["n"], "cert": c["cert"],
                      "mbp_pct": round(100 * c["ratio"]["mbp"], 2),
                      "exttsp_pct": round(100 * best_ext(c), 2),
                      "rpo_pct": round(100 * c["ratio"]["rpo"], 2),
                      "annealed_pct": round(100 * (c["ratio"].get("annealed_topk") or 0), 2),
                      "live_pct": {k: round(100 * v["live_o2_loss"], 2)
                                   for k, v in c["files"].items()
                                   if v.get("live_intact")}}
                     for c in exported],
        "max_imbalance": round(max((r["imbalance"] for r in rows), default=0), 6),
        "ll_files": sorted(os.path.basename(f) for c in cases for f in
                           (x["file"] for x in c["files"].values())),
        "secs": round(time.time() - t0, 3)}
    doc["caveats"] = {
        "metric": ("fall-through weight only. Real MBP minimises taken conditional "
                   "branches, which is this metric's complement up to block count; "
                   "code-layout I-cache effects are out of scope (T04 measured "
                   "them separately and did not model them)."),
        "llvm_mbp": ("a port of the published BlockPlacementPolicy algorithm: "
                     "priority classes PR_BEST/PR_FALLBACK_BEST/PR_BEST/PR_HEURISTIC/"
                     "PR_BAD with ComparePriority semantics (lowest class wins, then "
                     "largest weight), hot-exit and triangle handling, best-position "
                     "chain splicing. It is NOT bit-exact with the installed llc - "
                     "the live arm is the reference, and disagreements between the "
                     "two are recorded rather than averaged away."),
        "bolt_ext_tsp": ("a port of Newell & Pothier, CGO 2020 eq. (1) as described "
                         "in the BOLT pass documentation: R(order)=sum f(u,v)*rho(delta) "
                         "with rho(1)=1, rho(delta>1)=beta*exp(-(delta-1)/L), "
                         "rho(delta<0)=beta*exp(delta/L), L=4 blocks. llvm-bolt and "
                         "perf2bolt are absent from this host and there is no network, "
                         "so this arm is validated by sensitivity across the beta grid "
                         f"{list(BETAS)}, not against a binary. Do not cite it as a "
                         "measured BOLT result."),
        "live_llc": ("the machine-block order is recovered from llc's `.LBB0_*: # %bN` "
                     "label comments. It is billed only when every one of the n IR "
                     "blocks still appears exactly once (live_intact); a folded CFG "
                     "has a different fall-through budget and is dropped. llc version "
                     "is recorded in params.llc."),
        "profiles": ("synthetic but self-consistent: taken-probabilities, stationary "
                     "flow solved as a linear system, snapped to q/64 with residual "
                     "imbalance <= 2/64, and the same integers emitted as "
                     "branch_weights, so llc optimises the profile that was scored."),
        "optimum": ("every exported case has a Held-Karp proof, cross-checked by full "
                    "enumeration below --brute-cap and by a Z3 unsat query on the "
                    "ordering polytope for --z3_cross cases; rows above --dp-cap are "
                    "labelled best_known lower bounds and are never exported as proofs."),
    }
    LAB.save(os.path.abspath(a.out), doc)

    s = doc["summary"]
    print(f"evaluated {s['evaluated']} instances ({s['exact_proved_rows']} exact-proved) "
          f"-> {len(cases)} certified cases in {s['secs']}s")
    print(f"mbp lost on {s['mbp_lost_rows']} rows (worst {s['worst_mbp_loss_pct']}%), "
          f"exttsp on {s['exttsp_lost_rows']} rows (worst {s['worst_exttsp_loss_pct']}%)")
    print(f"live llc: {s['live_llc_calls']} llc runs -> {s['live_rows_measured']} rows "
          f"with an intact machine CFG, {s['live_rows_lost']} lost "
          f"(worst {s['worst_live_llc_row_loss_pct']}%), "
          f"{s['live_rows_folded']} folded and dropped; counter mismatch "
          f"{s['live_counter_mismatch']}")
    print("minimal counterexamples:", json.dumps(s["minimal_counterexample"]))
    print(f"{'n':>3} {'rows':>5} {'proved':>6} {'mbp-lost':>8} {'worst%':>7} "
          f"{'ext-lost':>8} {'worst%':>7} {'live':>5} {'live-lost':>9} {'worst%':>7}")
    for n, c in sorted(s["census_by_n"].items()):
        print(f"{n:>3} {c['rows']:>5} {c['proved']:>6} {c['mbp_lost']:>8} "
              f"{100 * c['worst_mbp']:>7.1f} {c['ext_lost']:>8} {100 * c['worst_ext']:>7.1f} "
              f"{c['live_measured']:>5} {c['live_lost']:>9} {100 * c['worst_live']:>7.1f}")
    print(f"live llc coverage spans n={s['live_n_range']} "
          f"(the screening budget walks sizes upward, so the largest sizes are unmeasured)")
    print(f"{'case':20} {'n':>3} {'mode':>11} {'opt':>7} {'rpo':>7} {'mbp':>7} "
          f"{'ext':>7} {'ils':>7} {'ann':>7} | loss% rpo/mbp/ext/live")
    for c in exported:
        fl = c["fall"]
        rpo = c["files"].get("rpo", {})
        lr = (100 * rpo.get("live_o2_loss", 0.0) if rpo.get("live_intact")
              else float("nan"))
        print(f"{c['name'][:20]:20} {c['n']:3} {c['mode']:>11} {c['opt_fall']:7.3f} "
              f"{fl['rpo']:7.3f} {fl['mbp']:7.3f} "
              f"{min(fl[f'exttsp{b}'] for b in BETAS):7.3f} "
              f"{c['strong']['greedy_ils']:7.3f} {c['annealed'].get('fall', 0):7.3f} | "
              f"{100 * c['ratio']['rpo']:5.1f}/{100 * c['ratio']['mbp']:5.1f}/"
              f"{100 * best_ext(c):5.1f}/{lr:5.1f}")
    print("invariants:", json.dumps(inv, sort_keys=True))
    print("wrote", os.path.abspath(a.out), "+", out_dir)


if __name__ == "__main__":
    main()
