#!/usr/bin/env python3
"""T04 - annealer vs. greedy on profile-guided basic-block layout.

T03 answered "can a budgeted annealer beat first-fit when the encoding is one-hot
colouring?" and the answer was no: it won 4 rows of 55 at 2000 ms x 64 replicas
and lost 8, because the encoding spends the budget on penalty pits. This script
tests the opposite corner of the design space, where the same solver runs against
a landscape with no "=1" clauses at all: block layout as a fall-through QUBO
(`solvers/qubo_layout.py`), one binary variable per control transfer.

Four independent estimates of one quantity - "how many branches does this layout
execute" - are recorded per instance and per solver setting:

    exact    : subset DP (Held-Karp) over every order starting at the entry,
               a proof up to --max-n blocks, no pruning and no trust in qbsolve
    greedy   : the LLVM MachineBlockPlacement-shaped chain walk (fall-through by
               heaviest successor, then chain splicing), with hot-first seeding,
               plus the do-nothing reverse-postorder layout
    greedy+LS: that best-of-three finished with the ExtTSP-shaped hill-climb that
               LLVM runs after chain formation. THIS is the baseline; beating
               chain formation alone would be beating a straw man
    qbsolve  : the fall-through relaxation, repaired into a real permutation by a
               bounded-branching repair + exact chain-splice DP, then the SAME
               hill-climb as the greedy arm gets

Three estimates of the annealer are separated deliberately, because the first run
of this experiment (2026-12-04) hid the answer inside the decoder: 55 of 123 raw
answers were not permutations at all, and after a naive "drop the weakest
conflicting edge" repair the annealer lost on average, while on the 66 answers that
needed no repair it beat greedy+LS 28-2. Decoder loss is therefore booked
separately (`cost_pre`, `repair_drops`) from search quality (`cost`).

The float32 bookkeeping of the upgraded solver is asserted rather than assumed:
zero `qubo.float32_rounded_terms`, no rounding warning on any run, and
`qubo_energy == exact energy of the returned vector` for the best answer and for
every top-k candidate, plus the `qubo_energy = best_energy + constant_shift_c`
identity. Budgets are honoured: `rounds` is NOT passed, because `rounds > 0` makes
the walk finite and silently overrides `budget_ms` - the earlier sweep ran every
"budget" in about 2 ms, which is why its three configs agreed to the row.

Usage:
    ./t04_qubo_vs_layout_greedy.py --families diamond,loops,switch --seeds 1
    ./t04_qubo_vs_layout_greedy.py --configs 200x8,1000x8,3000x8 --seeds 3
"""
import argparse
import json
import math
import os
import random
import sys
import time
import zlib

HERE = os.path.dirname(os.path.abspath(__file__))
LAB = os.path.dirname(HERE)
FINDINGS = os.path.join(LAB, "findings")
sys.path.insert(0, os.path.join(HERE, "..", "solvers"))

import qubo_layout as L  # noqa: E402
try:                                   # z3 lives in ../.z3env, not in system python
    import verify_layout as V          # noqa: E402
except Exception:                      # noqa: BLE001
    V = None
from lablib import Budget, new_doc, save  # noqa: E402

THEOREM = "T04"
TITLE = ("on profile-guided block layout the fall-through QUBO has no penalty "
         "pits: annealing plus repair plus the same local search as greedy matches "
         "or beats LLVM-shaped placement, and the decoder, not the search, is what "
         "loses the rest")
DEFAULT_OUT = os.path.join(FINDINGS, "T04_qubo_vs_layout_greedy.json")
# a warning naming float32 rounding means the encoding left the exact grid
ROUND_WARN = ("float32", "round")
# ILS effort shared by both arms; main() overrides from --ils-iters
ILS_ITERS = [120]
ILS_SEED = 4242
BRUTE_CAP = [8]          # n! enumeration is affordable here and shares no code with the DP
Z3_CAP = [20]            # SMT horizon: proves optimality where the subset table is skipped
Z3_MS = [4000]           # per-query deadline; a timeout is recorded as unknown, never as a win
MERGED = [0]             # parallel/self arcs collapsed by canonical() over the whole sweep


# --------------------------------------------------------------- instances
class CFG:
    """Flow-conserving builder: every block's incoming count equals its outgoing."""

    def __init__(self):
        self.n = 0
        self.edges = []

    def block(self):
        self.n += 1
        return self.n - 1

    def edge(self, u, v, w):
        if w > 0:
            self.edges.append((u, v, w))

    def done(self, name):
        return name, L.quantize(self.edges), self.n


def chain_of_diamonds(d, p=0.75):
    """d nested if/else diamonds in sequence: the shape a source-level `if` ladder
    compiles to. The competing successors have similar weights, so the greedy
    choice of the heavier side is nearly a coin flip and wrong often."""
    b = CFG()
    cur = b.block()                      # entry / first header
    c = 1.0
    for i in range(d):
        head = cur if i == 0 else b.block()
        if i:
            b.edge(cur, head, c)
        th, el, mrg = b.block(), b.block(), b.block()
        b.edge(head, th, c * p)
        b.edge(th, mrg, c * p)
        b.edge(head, el, c * (1 - p))
        b.edge(el, mrg, c * (1 - p))
        cur, c = mrg, c
    tail = b.block()
    b.edge(cur, tail, c)
    return b.done(f"diamond d={d} p={p}")


def loop_nest(depth, trip=8, p=0.9):
    """A `for` nest with an early-exit branch at each level. Back edges dominate the
    profile, which is exactly where a forward-only chain walk dead-ends."""
    b = CFG()
    entry = b.block()
    prev, prev_count = entry, 1.0
    for i in range(depth):
        hdr, body, latch, exitb = b.block(), b.block(), b.block(), b.block()
        b.edge(prev, hdr, prev_count)
        b.edge(hdr, body, prev_count * trip)
        b.edge(body, latch, prev_count * trip * p)
        b.edge(body, exitb, prev_count * trip * (1 - p))
        b.edge(latch, hdr, prev_count * trip * p)
        prev, prev_count = exitb, prev_count
    tail = b.block()
    b.edge(prev, tail, prev_count)
    return b.done(f"loops depth={depth} trip={trip}")


def switch_case(fan, hot=0.6):
    """One dispatch header with `fan` arms: only one arm can ever be a
    fall-through, so the header is a hard out-conflict by construction."""
    b = CFG()
    hdr = b.block()
    arms = [b.block() for _ in range(fan)]
    mrg = b.block()
    tail = b.block()
    rest = (1 - hot) / max(1, fan - 1)
    for i, a in enumerate(arms):
        w = hot if i == 0 else rest
        b.edge(hdr, a, w)
        b.edge(a, mrg, w)
    b.edge(mrg, tail, 1.0)
    return b.done(f"switch fan={fan} hot={hot}")


def shortcircuit(k):
    """`if (a && b && c ...) body`: each test has a cold exit to the same sink, so
    the hot chain is long and every cold block competes for the slot after it."""
    b = CFG()
    t = [b.block() for _ in range(k)]
    body, sink, join = b.block(), b.block(), b.block()
    for i in range(k - 1):
        b.edge(t[i], t[i + 1], 1.0 - 0.15 * (i + 1))
        b.edge(t[i], sink, 0.15 * (i + 1))
    b.edge(t[k - 1], body, 0.85)
    b.edge(body, join, 0.85)
    b.edge(sink, join, 1 - 0.85)
    tail = b.block()
    b.edge(join, tail, 1.0)
    return b.done(f"short-circuit k={k}")


def hot_cold(n_hot, n_cold, trip=12):
    """A hot loop plus the outlined error paths a real function carries: many
    low-frequency blocks that must still be placed somewhere."""
    b = CFG()
    entry = b.block()
    hdr, body, latch, join = b.block(), b.block(), b.block(), b.block()
    b.edge(entry, hdr, 1.0)
    b.edge(hdr, body, float(trip))
    b.edge(body, latch, float(trip) * 0.9)
    b.edge(latch, hdr, float(trip) * 0.9)
    b.edge(body, join, float(trip) * 0.1)
    b.edge(hdr, join, 1.0)
    for i in range(n_hot):
        c = b.block()
        b.edge(join, c, 0.4 + 0.1 * i)
        b.edge(c, join, 0.4 + 0.1 * i)
    for i in range(n_cold):
        c = b.block()
        b.edge(body, c, 0.05)
        b.edge(c, join, 0.05)
    tail = b.block()
    b.edge(join, tail, 1.0)
    return b.done(f"hotcold hot={n_hot} cold={n_cold} trip={trip}")


def parse_configs(spec):
    """`budget_ms x replicas` tags, the same vocabulary T03 used - but here the
    budget is actually spent, because `rounds` is not passed to the solver."""
    out = []
    for chunk in spec.split(","):
        chunk = chunk.strip()
        if not chunk:
            continue
        ms, _, rep = chunk.partition("x")
        out.append((int(ms), int(rep or 8), chunk))
    return out


def random_cfg(n, dens, seed, back=2):
    """Random reducible CFG: an acyclic spine with `back` loop-forming back edges,
    frequencies propagated forward so the profile stays consistent."""
    rng = random.Random(seed)
    b = CFG()
    blocks = [b.block() for _ in range(n)]
    cnt = [0.0] * n
    cnt[0] = 1.0
    for u in range(n):
        outs = [v for v in range(u + 1, min(n, u + 1 + 4)) if rng.random() < dens]
        if not outs and u + 1 < n:
            outs = [u + 1]
        if outs and cnt[u] == 0.0:
            cnt[u] = 1.0
        wsum = sum(rng.uniform(0.1, 1.0) for _ in outs) or 1.0
        for v in outs:
            share = cnt[u] * rng.uniform(0.1, 1.0) / wsum
            b.edge(u, v, share)
            cnt[v] += share
    for _ in range(back):                       # loops: latch -> header
        h = rng.randrange(1, max(2, n - 2))
        lat = rng.randrange(h + 1, n)
        if cnt[lat] > 0:
            b.edge(lat, h, cnt[lat] * rng.uniform(2.0, 9.0))
    return b.done(f"rand n={n} d={dens} #{seed}")


def families(spec, max_n, nrand, rng_seed):
    """Instance set: named structural shapes plus seeded random CFGs. The shapes are
    the argument that this is a compiler problem and not a random-graph exercise."""
    inst = []
    for f in [x.strip() for x in spec.split(",") if x.strip()]:
        if f == "diamond":
            for d in range(2, 7):
                n = 1 + 4 * d + 1
                if n <= max_n:
                    for p in (0.5, 0.75, 0.9):
                        inst.append(chain_of_diamonds(d, p))
        elif f == "loops":
            for dep in range(1, 4):
                n = 1 + 4 * dep + 1
                if n <= max_n:
                    for trip in (3, 8, 25):
                        inst.append(loop_nest(dep, trip))
        elif f == "switch":
            for fan in range(2, 6):
                if 1 + 2 * fan + 2 <= max_n:
                    inst.append(switch_case(fan))
        elif f == "shortcircuit":
            for k in range(3, 7):
                if k + 4 <= max_n:
                    inst.append(shortcircuit(k))
        elif f == "hotcold":
            for nh in range(1, 4):
                for nc in (1, 3):
                    if nh + nc + 7 <= max_n:
                        inst.append(hot_cold(nh, nc))
        elif f == "random":
            for t in range(nrand):
                for n in range(8, max_n + 1):
                    inst.append(random_cfg(n, 0.35, rng_seed * 977 + t * 31 + n))
        else:
            raise SystemExit(f"unknown family {f!r}; want diamond/loops/switch/"
                             f"shortcircuit/hotcold/random")
    seen, out = set(), []
    for name, E, n in inst:                     # dedup: same shapes at same size
        before = len(E)
        E = L.canonical(E)          # one decision per ordered pair; see canonical()
        MERGED[0] += before - len(E)
        key = (n, tuple(sorted((u, v, round(f, 6)) for u, v, f in E)))
        if key in seen:
            continue
        seen.add(key)
        out.append((name, E, n))
    return out


# ------------------------------------------------------------------ reference
def baselines(E, n):
    """Every no-annealing answer, scored by the same function.

    The wall-clock of each arm is recorded next to its cost. A tie against the
    annealer means nothing unless you know what the tie cost: the 200 ms budget is
    the smallest thing on the table, and four ILS campaigns are not.
    """
    F = L.weight_of(E)
    static = L.static_layout(n)
    hot = sorted(range(n), key=lambda b: -sum(f for u, v, f in E if v == b))
    g_rpo = L.greedy_layout(E, n, seed_order=list(range(n)))
    g_hot = L.greedy_layout(E, n, seed_order=hot)
    cand = {"static": static, "greedy_rpo": g_rpo, "greedy_hot": g_hot}
    costs = {k: L.layout_cost(E, v) for k, v in cand.items()}
    raw_best = min(costs, key=lambda k: (costs[k], k))
    t_ls = time.time()
    polished, moves = L.local_search(E, cand[raw_best], F)
    ls_ms = 1000.0 * (time.time() - t_ls)
    pol_cost = L.layout_cost(E, polished)
    # each seed gets its own polish too: ExtTSP does not pick its starting chain
    per = {}
    for k, v in cand.items():
        p, _m = L.local_search(E, v, F)
        per[k] = L.layout_cost(E, p)
    ls_best = min(per, key=lambda k: (per[k], k))
    # ILS gets the best of the three chain seeds as its start, and then a second
     # campaign from the polished best: a single-start ILS lost to plain hill-
     # climbing on the diamond family, which is a property of the kick schedule,
     # not of the problem, and a baseline must not be handed a self-inflicted loss.
    t_ils = time.time()
    per_start = []
    for k, v in cand.items():
        per_start.append(L.iterated_local_search(E, n, iters=ILS_ITERS[0],
                                                 seed=ILS_SEED, start=v))
    per_start.append(L.iterated_local_search(E, n, iters=ILS_ITERS[0],
                                             seed=ILS_SEED + 1, start=polished))
    ils_order, ils_cost, ils_kicks = min(per_start, key=lambda t: (t[1], t[0][0]))
    ils_ms = 1000.0 * (time.time() - t_ils)
    return {"raw_best": raw_best, "raw_cost": costs[raw_best], "raw_costs": costs,
            "ls_best": ls_best, "ls_cost": per[ls_best], "ls_costs": per,
            "ls_order": polished, "ls_moves": moves, "ls_ms": round(ls_ms, 2),
            "ils_cost": ils_cost, "ils_order": ils_order, "ils_kicks": ils_kicks,
            "ils_starts": len(per_start), "ils_ms": round(ils_ms, 2),
            "cand": cand}


def legal(order, n, entry=0):
    return (isinstance(order, list) and len(order) == n
            and order[0] == entry and sorted(order) == list(range(n)))


def _median(vals):
    vals = sorted(v for v in vals if v is not None)
    if not vals:
        return None
    m = len(vals) // 2
    return round(vals[m] if len(vals) % 2 else (vals[m - 1] + vals[m]) / 2.0, 3)


def sign_test(wins, losses):
    """Two-sided exact binomial under the null p=0.5, ignoring ties."""
    m = wins + losses
    if m == 0:
        return None
    k = min(wins, losses)
    p = sum(math.comb(m, i) for i in range(k + 1)) / (2 ** (m - 1))
    return round(min(1.0, p), 5)


# -------------------------------------------------------------------- runner
def run_instance(name, E, n, base_seed, a, bud, configs):
    F = L.weight_of(E)
    row = {"instance": name, "family": name.split()[0], "n": n, "m": len(E),
           "total_freq": round(L.total_freq(E), 6), "vars": len(E),
           "seed": base_seed}
    ex, exo, proved = L.held_karp(E, n)
    row["exact_cost"] = round(ex, 6) if ex is not None else None
    row["exact_order"] = exo
    row["exact_proved"] = int(proved)
    row["exact_source"] = "subset_dp" if proved else None
    row["oracle_mismatch"] = 0
    # second proof: enumeration, no shared state space with the DP
    if proved and V and n <= BRUTE_CAP[0]:
        bc, bo, _bw = V.brute_force(E, n) if V else (None, None, None)
        row["brute_cost"] = round(bc, 6) if bc is not None else None
        row["brute_agree"] = int(bc is not None and abs(bc - ex) <= 1e-12)
        if row["brute_agree"] == 0:            # the DP lied: trust neither
            row["oracle_mismatch"] += 1
            row["exact_proved"], proved = 0, False
            row["exact_source"] = "refuted_by_brute_force"
    # third proof: SMT over the ordering itself, independent of both searches
    row["z3"] = None
    if V and Z3_CAP[0] and n <= Z3_CAP[0]:
        if proved:
            tot_w = sum(int(round(f * 64)) for _u, _v, f in E)
            ver, res = V.confirm_optimum(E, n, tot_w - int(round(ex * 64)),
                                         timeout_ms=Z3_MS[0])
            row["z3"] = {"verdict": ver, "target": tot_w - int(round(ex * 64)) + 1}
            if ver == "refuted":               # a strictly better layout exists
                row["oracle_mismatch"] += 1
                row["exact_cost"] = ex = round(res["cost"], 6)
                row["exact_order"] = exo = res["order"]
                row["exact_source"] = "z3_refutation"
            elif ver == "proved":
                row["exact_source"] = "subset_dp+z3"
        else:
            row["z3"] = {"verdict": "skipped_dp_only"}
    g = baselines(E, n)
    row["greedy_method"], row["greedy_cost"] = g["raw_best"], round(g["raw_cost"], 6)
    row["greedy_costs"] = {k: round(v, 6) for k, v in g["raw_costs"].items()}
    row["greedy_ls_method"], row["greedy_ls_cost"] = g["ls_best"], round(g["ls_cost"], 6)
    row["greedy_ls_costs"] = {k: round(v, 6) for k, v in g["ls_costs"].items()}
    row["greedy_ls_moves"] = g["ls_moves"]
    row["greedy_ils_cost"] = round(g["ils_cost"], 6)
    row["greedy_ils_order"] = g["ils_order"]
    row["ils_iters"] = ILS_ITERS[0]
    row["greedy_ls_ms"] = g["ls_ms"]
    row["greedy_ils_ms"] = g["ils_ms"]
    row["greedy_ils_starts"] = g["ils_starts"]
    if proved and ex:
        row["greedy_excess_pct"] = round(100.0 * (g["raw_cost"] - ex) / max(ex, 1e-9), 3)
        row["greedy_ls_excess_pct"] = round(100.0 * (g["ls_cost"] - ex) / max(ex, 1e-9), 3)
    row["qubo"] = []
    ils_memo = {}

    def memo_ils(start):
        """ILS is deterministic in (start layout, seed, iters), and the annealer
        hands back the same repaired layout over and over across budgets and
        seeds. Recomputing a 120-kick campaign for an identical start is not
        rigour, it is a slower experiment."""
        key = tuple(start)
        if key not in ils_memo:
            o, c, k = L.iterated_local_search(E, n, iters=ILS_ITERS[0],
                                              seed=ILS_SEED, start=start)
            ils_memo[key] = (o, c, k)
        return ils_memo[key]

    for ms, rep, tag in configs:
        for s in range(a.seeds):
            if bud.exhausted():
                break
            seed = base_seed + 7919 * s
            t0 = time.time()
            try:
                r = L.solve_layout(E, n, solver=a.solver, budget_ms=ms, replicas=rep,
                                   seed=seed, algo=a.algo, top_k=a.top_k,
                                   polish=not a.no_polish, name=f"T04-{name}")
            except Exception as exc:                              # noqa: BLE001
                row["qubo"].append({"cfg": tag, "seed": seed, "error": str(exc)[:200]})
                continue
            non_round_warn = [w for w in r["warnings"]
                              if all(k not in w.lower() for k in ROUND_WARN)]
            ann = r["cost"]
            ls = L.layout_cost(E, r["layout"])
            # same ILS effort on the annealer's repaired layout as on the greedy
            # start: if the annealing is worth anything, it survives identical
            # classical post-processing.
            ails_order, ails_cost, _ak = memo_ils(r["layout"])
            att = {
                "cfg": tag, "budget_ms": ms, "replicas": rep, "seed": seed,
                "cost": round(ann, 6), "cost_pre": round(r["cost_pre"], 6),
                "claimed": round(r["claimed"], 6),
                "layout": r["layout"], "legal": int(legal(r["layout"], n)),
                "repairs": r["repairs"], "ls_moves": r["moves"],
                "reported_energy": r["reported_energy"],
                "exact_energy": round(r["exact_energy"], 9),
                "energy_mismatch": r["energy_mismatch"],
                "shift_identity": r["shift_identity"],
                "candidate_energy_mismatch": r["candidate_energy_mismatch"],
                "float32_rounded": r["float32_rounded"],
                "rounded_coefficients": r["rounded_coefficients"],
                "rounding_warnings": len(r["warnings"]) - len(non_round_warn),
                "warnings": r["warnings"],
                "short_x": r["short_x"],
                "best_topk_cost": (round(r["best_topk_cost"], 6)
                                   if r["best_topk_cost"] is not None else None),
                "vars": r["vars"], "terms": r["terms"],
                "runtime_ms": r["runtime_ms"],
                "wall_ms": round(1000 * (time.time() - t0)),
                "budget_met": r["budget_met"],
                "deterministic": r["deterministic"],
                "flips_per_sec": r["flips_per_sec"],
                "greedy_gap_pct": r["greedy_gap_pct"],
                "swap_acceptance": r["swap_acceptance"],
                "temps_source": r["temperatures_source"],
                "ils_from_anneal": round(ails_cost, 6),
                "greedy_ils": round(g["ils_cost"], 6),
            }
            # every claim is re-derived here, not taken from the solver
            att["cost_recheck"] = int(abs(ls - ann) <= 1e-9)
            # differences against every heuristic arm are recorded whether or not
            # the optimum is proved; only "optimal" needs the proof.
            att["vs_greedy"] = round(g["raw_cost"] - ann, 6)
            att["vs_greedy_ls"] = round(g["ls_cost"] - ann, 6)
            att["vs_greedy_ils"] = round(g["ils_cost"] - ann, 6)
            att["ils_gain"] = round(g["ils_cost"] - ails_cost, 6)
            tk = (r["best_topk_cost"] if r["best_topk_cost"] is not None else ann)
            att["topk_vs_greedy_ls"] = round(g["ls_cost"] - tk, 6)
            att["topk_vs_greedy_ils"] = round(g["ils_cost"] - tk, 6)
            att["best_known"] = round(min(g["ls_cost"], g["ils_cost"], ann, tk), 6)
            if proved and ex:
                att["excess_pct"] = round(100.0 * (ann - ex) / max(ex, 1e-9), 3)
                att["optimal"] = int(ann <= ex + 1e-9)
                att["topk_optimal"] = int(tk <= ex + 1e-9)
            row["qubo"].append(att)
    if not proved and V and Z3_CAP[0] and n <= Z3_CAP[0]:
        # The DP was out of reach, but the *upper* question is cheap for SMT:
        # "is anything better than the best layout any arm produced?"  UNSAT turns
        # an unproved row into a proved one without enumerating 2^n states.
        arms = {"greedy_ls": g["ls_cost"], "greedy_ils": g["ils_cost"]}
        for x in row["qubo"]:
            arms[f"anneal{x['cfg']}"] = x["cost"]
            if x.get("ils_from_anneal") is not None:
                arms[f"anneil{x['cfg']}"] = x["ils_from_anneal"]
            if x.get("best_topk_cost") is not None:
                arms[f"topk{x['cfg']}"] = x["best_topk_cost"]
        best_cost = min(arms.values())
        best_arm = min(arms, key=lambda k: (arms[k], k))
        tot_w = sum(int(round(f * 64)) for _u, _v, f in E)
        inc_w = tot_w - int(round(best_cost * 64))
        ver, res = V.improve(E, n, inc_w, timeout_ms=Z3_MS[0])
        row["z3"] = {"verdict": ver, "incumbent": best_cost, "incumbent_arm": best_arm}
        if ver == "proved":
            row["exact_cost"] = ex = round(best_cost, 6)
            row["exact_proved"] = proved = 1
            row["exact_source"] = "z3_bound"
        elif ver == "refuted":
            row["oracle_mismatch"] += 1
            row["exact_cost"] = ex = round(res["cost"], 6)
            row["exact_order"] = exo = res["order"]
            row["exact_proved"] = proved = 1
            row["exact_source"] = "z3_refutation"
    if proved and ex:
        for x in row["qubo"]:
            x["excess_pct"] = round(100.0 * (x["cost"] - ex) / max(ex, 1e-9), 3)
            tk = x.get("best_topk_cost") if x.get("best_topk_cost") is not None else x["cost"]
            x["optimal"] = int(x["cost"] <= ex + 1e-9)
            x["topk_optimal"] = int(tk <= ex + 1e-9)
            x["ils_optimal"] = int((x.get("ils_from_anneal") or 9e9) <= ex + 1e-9)
            x["best_known_optimal"] = int(x["best_known"] <= ex + 1e-9)
        row["greedy_excess_pct"] = round(100.0 * (g["raw_cost"] - ex) / max(ex, 1e-9), 3)
        row["greedy_ls_excess_pct"] = round(100.0 * (g["ls_cost"] - ex) / max(ex, 1e-9), 3)
        row["greedy_ils_excess_pct"] = round(100.0 * (g["ils_cost"] - ex) / max(ex, 1e-9), 3)
    return row


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--families", default="diamond,loops,switch,shortcircuit,hotcold,random")
    ap.add_argument("--max-n", type=int, default=14, help="block-count ceiling")
    ap.add_argument("--exact-cap", type=int, default=L.EXACT_CAP,
                    help="above this many blocks the subset DP is skipped and the "
                         "row is recorded as unproved (still scored, never claimed)")
    ap.add_argument("--brute-cap", type=int, default=BRUTE_CAP[0],
                    help="enumerate every permutation up to this many blocks as a "
                         "second proof of the subset DP")
    ap.add_argument("--z3-cap", type=int, default=Z3_CAP[0],
                    help="ask Z3 about the ordering up to this many blocks "
                         "(0 disables; needs the .z3env interpreter)")
    ap.add_argument("--z3-ms", type=int, default=Z3_MS[0],
                    help="per-query deadline for the SMT oracle")
    ap.add_argument("--ils-iters", type=int, default=120,
                    help="kicks of the shared iterated-local-search baseline")
    ap.add_argument("--nrand", type=int, default=3, help="random CFGs per size")
    ap.add_argument("--configs", default="200x8,1000x8,3000x8",
                    help="budget_ms x replicas list, same tags as T03")
    ap.add_argument("--seeds", type=int, default=3, help="independent seeds per instance")
    ap.add_argument("--algo", default="pt", choices=["pt", "sa", "sb", "tabu"])
    ap.add_argument("--top-k", type=int, default=4)
    ap.add_argument("--no-polish", action="store_true",
                    help="skip the local search on the annealer arm only (diagnostic)")
    ap.add_argument("--solver", default=None)
    ap.add_argument("--time-budget", type=float, default=1500.0)
    ap.add_argument("--out", default=DEFAULT_OUT)
    ap.add_argument("--quiet", action="store_true")
    a = ap.parse_args()

    L.EXACT_CAP = a.exact_cap
    ILS_ITERS[0] = a.ils_iters
    BRUTE_CAP[0] = a.brute_cap
    Z3_CAP[0] = a.z3_cap
    Z3_MS[0] = a.z3_ms
    configs = parse_configs(a.configs)
    bud = Budget(a.time_budget)
    doc = new_doc(THEOREM, TITLE,
                  "qbsolve (fall-through QUBO) vs subset DP + enumeration + Z3",
                  {"families": a.families, "max_n": a.max_n, "nrand": a.nrand,
                   "configs": [c[2] for c in configs], "seeds": a.seeds,
                   "algo": a.algo, "top_k": a.top_k,
                   "quant_grid": L.QUANT, "penalty": L.P_CONFLICT,
                   "beam": L.BEAM, "splice_cap": L.SPLICE_CAP,
                   "exact_cap": L.EXACT_CAP, "ils_iters": ILS_ITERS[0],
                   "brute_cap": BRUTE_CAP[0], "z3_cap": Z3_CAP[0],
                   "z3_ms": Z3_MS[0], "z3_available": bool(V and V.Z3),
                   "ils_seed": ILS_SEED, "polish": not a.no_polish,
                   "rounds_passed": False,
                   "solver": L.find_solver(a.solver), "time_budget": a.time_budget})
    inst = families(a.families, a.max_n, a.nrand, 17)
    doc["params"]["arcs_collapsed"] = MERGED[0]
    rows, skipped = [], 0
    doc["rows"] = rows                          # alias, so a killed run still saves rows
    for name, E, n in inst:
        if n > a.max_n:
            skipped += 1
            continue
        r = run_instance(name, E, n,
                         1000 + n * 7 + zlib.crc32(name.encode()) % 997, a, bud,
                         configs)
        rows.append(r)
        if not a.quiet:
            first = {}                            # one answer per budget, not per seed
            for x in r["qubo"]:
                first.setdefault(x["cfg"], x)
            q = " ".join(f"{tag}:{x.get('cost', 'x')}"
                         f"{'=' if x.get('optimal') else ''}"
                         for tag, x in first.items())
            print(f"  {name:<22} n={n:<3} m={r['m']:<3} "
                  f"exact={r['exact_cost']}{'*' if r['exact_proved'] else '?'} "
                  f"g={r['greedy_cost']} g+LS={r['greedy_ls_cost']} "
            f"g+ILS={r['greedy_ils_cost']} qubo[{q}]",
                  flush=True)
        save(a.out, doc)                          # keep a partial run useful

    agg, fam = {}, {}
    for r in rows:
        for att in r["qubo"]:
            if att.get("error"):
                continue
            for bucket, key in ((agg, att.get("cfg")), (fam, r["family"])):
                b = bucket.setdefault(key, {
                    "measured": 0, "optimal": 0, "topk_optimal": 0,
                    "beats_greedy_ls": 0, "ties_greedy_ls": 0, "loses_greedy_ls": 0,
                    "topk_beats": 0, "topk_loses": 0, "topk_ties": 0,
                    "beats_greedy": 0, "loses_greedy": 0,
                    "beats_greedy_ils": 0, "ties_greedy_ils": 0, "loses_greedy_ils": 0,
                    "ils_beats": 0, "ils_ties": 0, "ils_loses": 0,
                    "illegal": 0, "repaired": 0, "cost_recheck_bad": 0,
                    "errors": 0, "energy_mismatch_max": 0.0, "shift_max": 0.0,
                    "cand_mismatch_max": 0.0, "rounding_warnings": 0,
                    "float32_rounded": 0, "short_x": 0,
                    "excess_sum": 0.0, "excess_n": 0, "gain_sum": 0.0,
                    "topk_gain_sum": 0.0, "pre_sum": 0.0, "wall_sum": 0,
                    "ils_gain_sum": 0.0, "gain_ils_sum": 0.0,
                    "fps_sum": 0.0, "acc_sum": 0.0, "acc_n": 0})
                if att.get("error"):
                    b["errors"] += 1
                    continue
                b["measured"] += 1
                b["energy_mismatch_max"] = max(b["energy_mismatch_max"],
                                               att.get("energy_mismatch", 0.0))
                b["shift_max"] = max(b["shift_max"], att.get("shift_identity", 0.0))
                b["cand_mismatch_max"] = max(b["cand_mismatch_max"],
                                             att.get("candidate_energy_mismatch", 0.0))
                b["rounding_warnings"] += att.get("rounding_warnings", 0)
                b["float32_rounded"] += 0 if not att.get("float32_rounded") else 1
                b["short_x"] += att.get("short_x", 0)
                b["cost_recheck_bad"] += 0 if att.get("cost_recheck") else 1
                if not att.get("legal"):
                    b["illegal"] += 1
                if sum(v for k, v in att.get("repairs", {}).items()
                       if k in ("dropped_conflict", "dropped_cycle", "repair_drops")):
                    b["repaired"] += 1
                if att.get("optimal"):
                    b["optimal"] += 1
                if att.get("topk_optimal"):
                    b["topk_optimal"] += 1
                if att.get("excess_pct") is not None:
                    b["excess_sum"] += att["excess_pct"]
                    b["excess_n"] += 1
                b["pre_sum"] += att.get("cost_pre", att.get("cost", 0.0))
                b["wall_sum"] += att.get("wall_ms", 0)
                b["fps_sum"] += att.get("flips_per_sec") or 0.0
                if att.get("swap_acceptance") is not None:
                    b["acc_sum"] += att["swap_acceptance"]
                    b["acc_n"] += 1
                for fld, w, t, l in (("vs_greedy_ls", "beats_greedy_ls",
                                      "ties_greedy_ls", "loses_greedy_ls"),
                                     ("topk_vs_greedy_ls", "topk_beats",
                                      "topk_ties", "topk_loses"),
                                     ("vs_greedy_ils", "beats_greedy_ils",
                                      "ties_greedy_ils", "loses_greedy_ils"),
                                     ("ils_gain", "ils_beats", "ils_ties",
                                      "ils_loses"),
                                     ("vs_greedy", "beats_greedy", None,
                                      "loses_greedy")):
                    v = att.get(fld)
                    if v is None:
                        continue
                    if fld == "vs_greedy_ls":
                        b["gain_sum"] += v
                    if fld == "topk_vs_greedy_ls":
                        b["topk_gain_sum"] += v
                    if fld == "vs_greedy_ils":
                        b["gain_ils_sum"] += v
                    if fld == "ils_gain":
                        b["ils_gain_sum"] += v
                    if v > 1e-9:
                        b[w] += 1
                    elif v < -1e-9:
                        if l:
                            b[l] += 1
                    elif t:
                        b[t] += 1

    def tally(b, with_test=False):
        o = {k: v for k, v in b.items() if not k.endswith("_sum") and not k.endswith("_max")}
        o.update({
            "mean_excess_pct": round(b["excess_sum"] / b["excess_n"], 3) if b["excess_n"] else None,
            "mean_gain_vs_greedy_ls": round(b["gain_sum"] / b["measured"], 4) if b["measured"] else None,
            "mean_topk_gain_vs_greedy_ls": round(b["topk_gain_sum"] / b["measured"], 4) if b["measured"] else None,
            "mean_pre_cost": round(b["pre_sum"] / b["measured"], 4) if b["measured"] else None,
            "mean_gain_vs_greedy_ils": round(b["gain_ils_sum"] / b["measured"], 4) if b["measured"] else None,
            "mean_ils_seed_gain": round(b["ils_gain_sum"] / b["measured"], 4) if b["measured"] else None,
            "mean_wall_ms": round(b["wall_sum"] / b["measured"], 1) if b["measured"] else None,
            "mean_flips_per_sec": round(b["fps_sum"] / b["measured"]) if b["measured"] else None,
            "mean_swap_acceptance": round(b["acc_sum"] / b["acc_n"], 3) if b["acc_n"] else None,
            "energy_mismatch_max": round(b["energy_mismatch_max"], 9),
            "shift_identity_max": round(b["shift_max"], 9),
            "candidate_mismatch_max": round(b["cand_mismatch_max"], 9),
        })
        if with_test:
            o["sign_test_p"] = sign_test(b["topk_beats"] + b["beats_greedy_ls"],
                                         b["topk_loses"] + b["loses_greedy_ls"])
        return o

    doc["sweep"] = [{"config": k, **tally(v, with_test=True)} for k, v in agg.items()]
    doc["by_family"] = {k: tally(v) for k, v in fam.items()}
    doc["rows"] = rows

    # the paired unit is the instance, not the answer: seeds are replicates of the
    # same graph, so a sign test over answers would be pseudo-replication. Mean the
    # seeds first, then compare to the greedy+LS baseline once per (instance, config).
    per_inst = {}
    for r in rows:
        for x in r["qubo"]:
            if x.get("error") or x.get("topk_vs_greedy_ls") is None:
                continue
            key = (x["cfg"], r["instance"])
            g = per_inst.setdefault(key, {"d": [], "dk": [], "i": [], "ik": [],
                                          "family": r["family"],
                                          "proved": r["exact_proved"]})
            g["d"].append(x.get("vs_greedy_ls", 0.0))
            g["dk"].append(x.get("topk_vs_greedy_ls", 0.0))
            g["i"].append(x.get("vs_greedy_ils", 0.0))
            g["ik"].append(x.get("topk_vs_greedy_ils", 0.0))
    paired = {}
    for (cfg, inst), g in per_inst.items():
        p = paired.setdefault(cfg, {"win": 0, "lose": 0, "tie": 0, "sum": 0.0, "n": 0,
                                    "kwin": 0, "klose": 0, "ktie": 0, "ksum": 0.0,
                                    "iwin": 0, "ilose": 0, "itie": 0, "isum": 0.0,
                                    "kiwin": 0, "kilose": 0, "kitie": 0, "kisum": 0.0,
                                    "proved": 0})
        d = sum(g["d"]) / len(g["d"])
        dk = sum(g["dk"]) / len(g["dk"])
        di = sum(g["i"]) / len(g["i"])
        dik = sum(g["ik"]) / len(g["ik"])
        p["n"] += 1
        p["proved"] += int(bool(g.get("proved")))
        for key, v in (("sum", d), ("ksum", dk), ("isum", di), ("kisum", dik)):
            p[key] += v
        p["win" if d > 1e-9 else "lose" if d < -1e-9 else "tie"] += 1
        p["kwin" if dk > 1e-9 else "klose" if dk < -1e-9 else "ktie"] += 1
        p["iwin" if di > 1e-9 else "ilose" if di < -1e-9 else "itie"] += 1
        p["kiwin" if dik > 1e-9 else "kilose" if dik < -1e-9 else "kitie"] += 1
    doc["paired"] = [{
        "config": c, "instances": p["n"], "proved_instances": p["proved"],
        "vs_greedyLS_primary": {"w/t/l": f"{p['win']}/{p['tie']}/{p['lose']}",
                                "mean_gain": round(p["sum"] / p["n"], 4) if p["n"] else None,
                                "sign_p": sign_test(p["win"], p["lose"])},
        "vs_greedyLS_topk": {"w/t/l": f"{p['kwin']}/{p['ktie']}/{p['klose']}",
                             "mean_gain": round(p["ksum"] / p["n"], 4) if p["n"] else None,
                             "sign_p": sign_test(p["kwin"], p["klose"])},
        "vs_greedyILS_primary": {"w/t/l": f"{p['iwin']}/{p['itie']}/{p['ilose']}",
                                 "mean_gain": round(p["isum"] / p["n"], 4) if p["n"] else None,
                                 "sign_p": sign_test(p["iwin"], p["ilose"])},
        "vs_greedyILS_topk": {"w/t/l": f"{p['kiwin']}/{p['kitie']}/{p['kilose']}",
                              "mean_gain": round(p["kisum"] / p["n"], 4) if p["n"] else None,
                              "sign_p": sign_test(p["kiwin"], p["kilose"])},
    } for c, p in sorted(paired.items())]

    proved = [r for r in rows if r["exact_proved"]]
    all_att = [x for r in rows for x in r["qubo"] if not x.get("error")]
    doc["invariant"] = {
        "answers_measured": len(all_att),
        "energy_mismatch_max": max([x.get("energy_mismatch", 0.0) for x in all_att] + [0.0]),
        "shift_identity_max": max([x.get("shift_identity", 0.0) for x in all_att] + [0.0]),
        "candidate_mismatch_max": max([x.get("candidate_energy_mismatch", 0.0)
                                       for x in all_att] + [0.0]),
        "float32_rounded_rows": sum(1 for x in all_att if x.get("float32_rounded")),
        "rounding_warnings_total": sum(x.get("rounding_warnings", 0) for x in all_att),
        "cost_recheck_failures": sum(0 if x.get("cost_recheck") else 1 for x in all_att),
        "illegal_layouts": sum(0 if x.get("legal") else 1 for x in all_att),
        "answers_needing_repair": sum(1 for x in all_att
                                      if sum(v for k, v in x.get("repairs", {}).items()
                                             if k in ("conflict_events", "cycle_events"))),
        "budget_met_all": all(bool(x.get("budget_met")) for x in all_att),
        "deterministic_reported": sorted({bool(x.get("deterministic")) for x in all_att}),
        "short_x_total": sum(x.get("short_x", 0) for x in all_att),
        "ls_corrupt_guard": L.GUARD["ls_corrupt"],
        "oracle_rows": sum(1 for r in rows if r["exact_proved"]),
        "oracle_mismatches": sum(r.get("oracle_mismatch", 0) for r in rows),
        "brute_force_rows": sum(1 for r in rows if r.get("brute_cost") is not None),
        "brute_force_disagree": sum(1 for r in rows if r.get("brute_agree") == 0),
        "z3_proved_rows": sum(1 for r in rows
                              if (r.get("z3") or {}).get("verdict") == "proved"),
        "z3_bound_rows": sum(1 for r in rows
                             if (r.get("z3") or {}).get("verdict") == "skipped_dp_only"
                             or r.get("exact_source") == "z3_bound"),
        "z3_refuted_rows": sum(1 for r in rows
                               if (r.get("z3") or {}).get("verdict") == "refuted"
                               or r.get("exact_source") == "z3_refutation"),
        "z3_unknown_rows": sum(1 for r in rows
                               if (r.get("z3") or {}).get("verdict") == "unknown"),
        "exact_source_tally": {},
    }
    for r in rows:
        k = r.get("exact_source") or "none"
        doc["invariant"]["exact_source_tally"][k] = \
            doc["invariant"]["exact_source_tally"].get(k, 0) + 1
    doc["summary"] = {
        "instances": len(rows), "skipped": skipped,
        "answers": len(all_att),
        "exact_proved_rows": len(proved),
        "greedy_suboptimal_rows": sum(
            1 for r in proved if (r.get("greedy_excess_pct") or 0) > 0.001),
        "greedy_ls_suboptimal_rows": sum(
            1 for r in proved if (r.get("greedy_ls_excess_pct") or 0) > 0.001),
        "max_greedy_excess_pct": max([r["greedy_excess_pct"] or 0.0 for r in proved] + [0.0]),
        "max_greedy_ls_excess_pct": max([r["greedy_ls_excess_pct"] or 0.0
                                         for r in proved] + [0.0]),
        "best_config": max(agg, key=lambda t: (agg[t]["topk_optimal"] + agg[t]["optimal"],
                                               agg[t]["topk_beats"])) if agg else None,
        "rows_where_topk_beats_greedy_ls": sorted({r["instance"] for r in rows
                                                   for x in r["qubo"]
                                                   if (x.get("topk_vs_greedy_ls") or 0) > 1e-9}),
        "rows_where_topk_loses_to_greedy_ls": sorted({r["instance"] for r in rows
                                                      for x in r["qubo"]
                                                      if (x.get("topk_vs_greedy_ls") or 0) < -1e-9}),
        # what the classical arms cost in wall-clock, so a "tie" is priced
        "median_greedy_ls_ms": _median([r.get("greedy_ls_ms") for r in rows]),
        "median_greedy_ils_ms": _median([r.get("greedy_ils_ms") for r in rows]),
        "median_anneal_wall_ms": {t: _median([x.get("wall_ms") for r in rows
                                              for x in r["qubo"] if x.get("cfg") == t])
                                  for (_ms, _rep, t) in configs},
        "z3_extended_rows": sum(1 for r in rows if r.get("exact_source") == "z3_bound"),
        "secs": round(bud.elapsed(), 3),
        "complete": skipped == 0 and not bud.exhausted(),
    }
    doc["status"] = "complete" if doc["summary"]["complete"] else "partial"
    save(a.out, doc)

    if not a.quiet:
        print("\nT04  per-annealer-setting tallies (reference = subset DP, exact):",
              flush=True)
        for s in doc["sweep"]:
            print(f"     {s['config']:<10} n={s['measured']:<4} optimal={s['optimal']:<3}"
                  f"topk_opt={s['topk_optimal']:<3} vs_greedyLS "
                  f"W/T/L={s['beats_greedy_ls']}/{s['ties_greedy_ls']}/{s['loses_greedy_ls']} "
                  f"topk W/T/L={s['topk_beats']}/{s['topk_ties']}/{s['topk_loses']} "
                  f"p={s['sign_test_p']} mean_excess={s['mean_excess_pct']}%", flush=True)
            print(f"                wall={s['mean_wall_ms']}ms fps={s['mean_flips_per_sec']} "
                  f"acc={s['mean_swap_acceptance']} illegal={s['illegal']} "
                  f"repaired={s['repaired']} mean_gain_topk={s['mean_topk_gain_vs_greedy_ls']}",
                  flush=True)
        print("     by family (topk vs greedy+LS, W/T/L, mean gain):", flush=True)
        for k, v in doc["by_family"].items():
            print(f"       {k:<14} n={v['measured']:<4} W/T/L={v['topk_beats']}/"
                  f"{v['topk_ties']}/{v['topk_loses']} "
                  f"gain={v['mean_topk_gain_vs_greedy_ls']} "
                  f"optimal={v['optimal']}/{v['measured']} "
                  f"repaired={v['repaired']}", flush=True)
        print("\n     paired by instance (mean over seeds, vs greedy+LS):", flush=True)
        for p in doc["paired"]:
            print(f"       {p['config']:<10} inst={p['instances']:<3} "
                  f"vs greedy+LS  primary W/T/L={p['vs_greedyLS_primary']['w/t/l']} "
                  f"gain={p['vs_greedyLS_primary']['mean_gain']} "
                  f"p={p['vs_greedyLS_primary']['sign_p']} | topk W/T/L="
                  f"{p['vs_greedyLS_topk']['w/t/l']} "
                  f"gain={p['vs_greedyLS_topk']['mean_gain']} "
                  f"p={p['vs_greedyLS_topk']['sign_p']}", flush=True)
            print(f"                  vs greedy+ILS primary W/T/L="
                  f"{p['vs_greedyILS_primary']['w/t/l']} "
                  f"gain={p['vs_greedyILS_primary']['mean_gain']} "
                  f"p={p['vs_greedyILS_primary']['sign_p']} | topk W/T/L="
                  f"{p['vs_greedyILS_topk']['w/t/l']} "
                  f"gain={p['vs_greedyILS_topk']['mean_gain']} "
                  f"p={p['vs_greedyILS_topk']['sign_p']}", flush=True)
        print(f"     greedy raw is above the proven optimum on "
              f"{doc['summary']['greedy_suboptimal_rows']}/{len(proved)} rows "
              f"(max {doc['summary']['max_greedy_excess_pct']}%); greedy+LS on "
              f"{doc['summary']['greedy_ls_suboptimal_rows']}/{len(proved)} rows "
              f"(max {doc['summary']['max_greedy_ls_excess_pct']}%)", flush=True)
        inv = doc["invariant"]
        print(f"     invariant: mismatch={inv['energy_mismatch_max']} "
              f"shift={inv['shift_identity_max']} cand={inv['candidate_mismatch_max']} "
              f"float32={inv['float32_rounded_rows']} roundwarn={inv['rounding_warnings_total']} "
              f"recheck_fail={inv['cost_recheck_failures']} illegal={inv['illegal_layouts']} "
              f"repaired={inv['answers_needing_repair']}/{inv['answers_measured']} "
              f"budget_met={inv['budget_met_all']}", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
