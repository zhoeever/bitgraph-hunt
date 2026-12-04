#!/usr/bin/env python3
"""T04 support: profile-guided basic-block layout as a fall-through QUBO.

Why a different problem from T03
--------------------------------
T03 encoded register allocation with one-hot colour columns: n*(k+1) variables
whose ground state *must* carry exactly one bit per row. Every violated row costs
`P = 10` against a spill weight of `1`, so most of the annealing budget is spent
climbing out of penalty pits instead of descending the cost gradient. The 2026
empirical evaluation of QUBO scheduling formulations (arXiv 2605.25350, HPC
workflow mapping) names the same failure mode independently: "feasibility
degradation emerges for specific QUBO variants as constraint interactions
intensify", with a sharp penalty threshold below which annealing simply fails.

Block layout does not need "=1" anywhere. A layout is a total order of the
blocks; a control transfer u -> v is a *fall-through* iff v sits immediately
after u, and only fall-throughs are free. So the decision variable is per
control transfer, not per (block, slot):

    x_e = 1  <=>  edge e = (u, v) is emitted as a fall-through

Everything that survives as a constraint is "at most one", never "exactly one":

    <= 1 fall-through into v      (a block has one immediate predecessor)
    <= 1 fall-through out of u    (a block has one immediate successor)
    not both directions of {u,v}  (a layout is a total order)
    nothing into the entry        (the entry block is first)

and x = 0 everywhere is legal and unpenalised. A violated "at most one" involves
two *chosen* edges, so the barrier is bounded by the reward it cancels rather
than by the width of a one-hot row. That is the hypothesis T04 measures.

The shape is not invented: LLVM's MachineBlockPlacement is exactly chain
formation ("fall through to the heaviest unplaced successor") followed by an
ExtTSP-shaped improvement pass over the chain order. T04 keeps both halves as
baselines so the annealer is compared against what shipping compilers do, not
against a crippled greedy.

Cost model
----------
`cost(order) = sum of profile frequencies over executed transfers that are NOT
fall-through`, i.e. dynamic taken branches. `F = sum f` is constant per instance,
so minimising cost == maximising fall-through weight. Frequencies are snapped to
a 1/64 grid: the grid is dyadic, so `w / 4` (the Ising coupling qbsolve derives
from a QUBO term) is exactly representable as float32 and the solver's
`qubo.float32_rounded_terms` stays 0 -- the encoding cannot hide a rounding
disagreement behind the cost model.

The QUBO is a *relaxation*: its optimum is a path cover, which can be cheaper
than any single order. Nothing here trusts that number. Every candidate goes
through `repair()`, which resolves at-most-one conflicts and cycles by bounded
branching (never by dropping the annealer's choice arbitrarily) and then orders
the surviving chains exactly by subset DP. The cost of the layout is always
re-derived from the raw edge list, and both arms -- greedy and annealed -- may be
finished with the same `local_search()` hill-climb, so a win cannot come from one
arm getting a free post-processing pass.
"""
from __future__ import annotations

import json
import os
import shutil
import subprocess

HERE = os.path.dirname(os.path.abspath(__file__))
DEFAULT_SOLVER = "/home/c2412/projects/qbsolve-mcp/qbsolve"

QUANT = 64           # frequency grid: multiples of 1/64
EXACT_CAP = 13       # subset DP stays a proof, not a wall-clock sink, up to here
SPLICE_CAP = 12      # chains above this get the greedy splice, and say so
BEAM = 6             # repair branching width over conflicting fall-throughs
P_CONFLICT = 2.0 + 2.0 / QUANT   # > max f1 + max f2 = 2.0, so a conflict never pays

# Defensive counters the sweep reports instead of trusting its own post-processing.
GUARD = {"ls_corrupt": 0, "repair_illegal": 0, "energy_mismatch": 0}


def find_solver(explicit=None):
    for cand in (explicit, DEFAULT_SOLVER, shutil.which("qbsolve")):
        if cand and os.path.exists(cand) and os.access(cand, os.X_OK):
            return cand
    raise FileNotFoundError("qbsolve not found; pass --solver /path/to/qbsolve")


# ------------------------------------------------------------ instance plumbing

def quantize(edges):
    """Normalise frequencies to (0, 1] and snap them to the 1/64 grid.

    `edges` is [(u, v, f_raw), ...] with f_raw > 0 an executed-branch count. The
    returned list keeps the order and drops nothing: a frequency that would round
    to zero is lifted to one grid step, because a real block with zero profile
    traffic is still a block that has to be placed somewhere.
    """
    mx = max(f for _, _, f in edges) if edges else 1.0
    out = []
    for u, v, f in edges:
        q = max(1, int(round(QUANT * f / mx)))
        out.append((u, v, q / float(QUANT)))
    return out


def grid_ok(terms, grid=QUANT):
    """True iff every coefficient survives the float32 trip the solver makes.

    qbsolve maps a QUBO term to an Ising coupling by dividing by 4, and it keeps
    the couplings in float32, so `w / 4` has to be representable exactly or the
    energy it reports is not the energy of the vector it returns. A dyadic grid
    guarantees that, but a guarantee you have to trust is a convention, so this
    checks both halves: coefficient on the grid, and `w / 4` round-trip exact.
    """
    import struct
    for _u, _v, w in terms:
        if w * grid != round(w * grid):
            return False
        if struct.unpack("f", struct.pack("f", w / 4.0))[0] != w / 4.0:
            return False
    return True


def canonical(edges):
    """Collapse the CFG to one transfer per ordered pair (u, v).

    Two profile records for the same arc -- "loop back edge with the same
    destination as the fall-through" -- are ONE layout decision, not two: either v
    sits right after u or it does not. Leaving them apart is not cosmetic: the
    subset DP keeps `max` per pair and therefore under-counts its own objective,
    while the QUBO hands the two copies conflicting variables and pays a penalty
    for the pair a real layout always captures together. Z3 caught exactly this on
    the random family (a "proven optimum" it then refuted), so the merge happens
    before any arm sees the instance. Self-transfers go the other way: no layout
    puts a block after itself, so they can never be a fall-through and would only
    buy the annealer a reward it cannot keep -- dropped here, still counted in
    total_freq as an unconditional taken branch.
    """
    acc, seen = {}, []
    for u, v, f in edges:
        if u == v:
            continue
        if (u, v) not in acc:
            seen.append((u, v))
        acc[(u, v)] = acc.get((u, v), 0.0) + f
    return quantize([(u, v, acc[(u, v)]) for u, v in seen])


def weight_of(edges):
    """(u, v) -> frequency. Assumes `canonical()`: duplicates would silently merge."""
    return {(u, v): f for u, v, f in edges}


def total_freq(edges):
    return sum(f for _, _, f in edges)


def fall_weight(edges, order):
    """Profile weight captured by adjacency in `order`."""
    pos = {b: i for i, b in enumerate(order)}
    w = 0.0
    for u, v, f in edges:
        if pos.get(v, -1) == pos.get(u, -2) + 1:
            w += f
    return w


def layout_cost(edges, order):
    """Dynamic taken branches of `order`: what the layout actually buys."""
    return total_freq(edges) - fall_weight(edges, order)


# ------------------------------------------------------------------ the encoding

def layout_qubo(edges, entry=0, P=P_CONFLICT):
    """[(u, v, w)] over one variable per control transfer. Returns (terms, P).

    Reward is a diagonal term `-f * x_e` (minimising energy maximises captured
    fall-through). Conflicts are `+P * x_i * x_j` and are only ever paid when two
    mutually exclusive transfers are BOTH claimed.
    """
    idx = {i: (u, v) for i, (u, v, _) in enumerate(edges)}
    terms = [[i, i, -f] for i, (_, _, f) in enumerate(edges)]
    ins, outs = {}, {}
    for i, (u, v) in idx.items():
        ins.setdefault(v, []).append(i)
        outs.setdefault(u, []).append(i)
    pairs = set()
    for group in list(ins.values()) + list(outs.values()):
        for a in range(len(group)):
            for b in range(a + 1, len(group)):
                pairs.add((min(group[a], group[b]), max(group[a], group[b])))
    for i, (u, v) in idx.items():
        for k, (a, b) in idx.items():
            if k > i and a == v and b == u:      # both directions of one pair
                pairs.add((i, k))
    for i, (u, v) in idx.items():
        if v == entry:                            # nothing may precede the entry
            terms.append([i, i, P])
    for i, j in sorted(pairs):
        terms.append([i, j, P])
    return terms, P


def layout_qubo_onehot(edges, entry=0, P=P_CONFLICT):
    """The same decisions, forced: every block with successors MUST emit exactly
    one fall-through. This is the textbook assignment encoding -- the one that
    made T03 lose -- dropped onto the identical variable set so that the only
    difference between the two QUBOs is the shape of the constraint.

    Row term P*(1 - sum_{e out of u} x_e)^2 expands (the constant is dropped, it
    shifts every state equally) to `-P` per edge and `+2P` per pair, on top of the
    at-most-one `+P` the soft encoding already carries: a pair therefore costs 3P
    here instead of P. Blocks whose only legal successor is "none" -- the tail of
    the layout -- cannot satisfy their row at all, which is where the ground state
    starts to lie.
    """
    terms, _ = layout_qubo(edges, entry=entry, P=P)
    outs = {}
    for i, (u, v, _f) in enumerate(edges):
        outs.setdefault(u, []).append(i)
    extra = {}
    for u, grp in outs.items():
        for i in grp:
            extra[(i, i)] = extra.get((i, i), 0.0) - P
        for a in range(len(grp)):
            for b in range(a + 1, len(grp)):
                k = (min(grp[a], grp[b]), max(grp[a], grp[b]))
                extra[k] = extra.get(k, 0.0) + 2.0 * P
    merged = {}
    for t in terms:
        k = (t[0], t[1]) if t[0] != t[1] else (t[0], t[0])
        merged[k] = merged.get(k, 0.0) + t[2]
    for k, w in extra.items():
        merged[k] = merged.get(k, 0.0) + w
    return [[u, v, w] for (u, v), w in sorted(merged.items()) if w != 0.0], P


def energy(terms, x):
    """Exact QUBO energy in Python, straight from the submitted terms."""
    e = 0.0
    for u, v, w in terms:
        if u == v:
            e += w * x[u]
        else:
            e += w * x[u] * x[v]
    return e


# ------------------------------------------------------------------- decoding

def _chains(succ, nodes, entry):
    """Split a partial matching into chains, entry's chain first."""
    indeg = {b: 0 for b in nodes}
    for u, v in succ.items():
        indeg[v] += 1
    heads = [b for b in nodes if indeg[b] == 0]
    chains = []
    for start in sorted(heads, key=lambda b: (b != entry, b)):
        ch, cur, guard = [start], start, 0
        while cur in succ and guard <= len(nodes):
            cur = succ[cur]
            ch.append(cur)
            guard += 1
        chains.append(ch)
    # any node never reached (only possible if a cycle survived) forms its own chain
    seen = {b for ch in chains for b in ch}
    chains += [[b] for b in nodes if b not in seen]
    return chains


def splice(chains, F, entry_first=True):
    """Order chains to maximise the fall-through weight between their joints.

    This is the half a naive decoder gets wrong: once the annealer's edge set is
    turned into a path cover, *how* the chains are concatenated is itself an
    asymmetric Hamiltonian-path problem, just a small one (k joints, not n). It is
    solved exactly by subset DP while k <= SPLICE_CAP, and greedily beyond that --
    the mode is reported in `repair()`'s stats so a sweep can tell them apart.

    `chains[0]` is the entry chain and is pinned first: a layout starts at the
    entry block.
    """
    k = len(chains)
    if k == 0:
        return []
    if k == 1:
        return list(chains[0])
    gain = [[0.0] * k for _ in range(k)]
    for a in range(k):
        ta = chains[a][-1]
        for b in range(k):
            if a != b:
                gain[a][b] = F.get((ta, chains[b][0]), 0.0)
    if k > SPLICE_CAP:
        rest, cur, seq = list(range(1, k)), 0, [0]
        while rest:
            nxt = max(rest, key=lambda i: (gain[cur][i], -i))
            if gain[cur][nxt] <= 0.0:            # nothing joins: keep numbering
                nxt = min(rest)
            rest.remove(nxt)
            seq.append(nxt)
            cur = nxt
        return [b for i in seq for b in chains[i]]
    NEG = -1.0
    size = 1 << k
    dp = [[NEG] * k for _ in range(size)]
    pr = [[-1] * k for _ in range(size)]
    dp[1][0] = 0.0                               # entry chain first
    for mask in range(size):
        if not mask & 1:
            continue
        row = dp[mask]
        for last in range(k):
            base = row[last]
            if base < 0.0:
                continue
            grow = gain[last]
            for nxt in range(k):
                if (mask >> nxt) & 1:
                    continue
                val = base + grow[nxt]
                nm = mask | (1 << nxt)
                if val > dp[nm][nxt]:
                    dp[nm][nxt] = val
                    pr[nm][nxt] = last
    full = size - 1
    best, blast = NEG, -1
    for last in range(k):
        if dp[full][last] > best:
            best, blast = dp[full][last], last
    seq, mask, cur = [], full, blast
    while cur >= 0:
        seq.append(cur)
        p = pr[mask][cur]
        mask ^= (1 << cur)
        cur = p
    seq.reverse()
    return [b for i in seq for b in chains[i]]


def repair(chosen, n, F, entry=0, beam=BEAM):
    """Turn a claimed fall-through set into a real layout.

    `chosen` is [(u, v, f), ...] in the order the caller wants considered. At-most-
    one conflicts and cycles are resolved by branching over the alternatives
    (keep this edge / drop one of the edges blocking it) and keeping the `beam`
    partial solutions with the highest captured weight. Dropping the weakest edge
    unconditionally -- what a naive decoder does -- silently throws away most of
    what the annealer bought, so it is measured rather than assumed (see the
    conflict/cycle tallies this returns).

    Returns (order, stats) with stats = {dropped_conflict, dropped_cycle,
    claimed, kept, splice}.
    """
    ordered = sorted(chosen, key=lambda e: (-e[2], e[0], e[1]))
    states = [({}, {}, 0.0, 0, 0)]        # succ, pred, kept weight, conf drops, cyc drops
    conf = cyc = 0
    for u, v, f in ordered:
        nxt, conf_d, cyc_d = [], 0, 0
        for succ, pred, w, cd, cy in states:
            if v == entry:                       # the entry must stay first
                conf += 1
                nxt.append((succ, pred, w, cd + 1, cy))
                continue
            if u in succ or v in pred:
                # option A: skip this fall-through
                conf += 1
                nxt.append((succ, pred, w, cd + 1, cy))
                # option B: displace whoever blocks it
                if u in succ:
                    blocked = succ[u]
                    s2, p2 = dict(succ), dict(pred)
                    del s2[u]
                    del p2[blocked]
                    s2[u], p2[v] = v, u
                    nxt.append((s2, p2, w - F.get((u, blocked), 0.0) + f, cd, cy))
                if v in pred:
                    blocker = pred[v]
                    s2, p2 = dict(succ), dict(pred)
                    del s2[blocker]
                    del p2[v]
                    s2[u], p2[v] = v, u
                    nxt.append((s2, p2, w - F.get((blocker, v), 0.0) + f, cd, cy))
                continue
            # would this close a cycle? walk forward from v
            path, cur, blocked = [u], v, False
            while cur in succ:
                cur = succ[cur]
                path.append(cur)
                if cur == u:
                    blocked = True
                    break
            if blocked:
                cyc += 1
                nxt.append((succ, pred, w, cd, cy + 1))          # drop this edge
                for back in path:                                  # or drop one of theirs
                    if back not in succ:
                        continue
                    victim = succ[back]
                    s2, p2 = dict(succ), dict(pred)
                    del s2[back]
                    del p2[victim]
                    s2[u], p2[v] = v, u
                    nxt.append((s2, p2, w - F.get((back, victim), 0.0) + f, cd, cy))
                continue
            s2, p2 = dict(succ), dict(pred)
            s2[u], p2[v] = v, u
            nxt.append((s2, p2, w + f, cd, cy))
        nxt.sort(key=lambda s: (-s[2], len(s[0]), sorted(s[0].items())))
        dedup, seen = [], set()
        for s in nxt:
            key = tuple(sorted(s[0].items()))
            if key in seen:
                continue
            seen.add(key)
            dedup.append(s)
        states = dedup[:beam]
    best = None
    for succ, pred, w, cd, cy in states:
        ch = _chains(succ, list(range(n)), entry)
        order = splice(ch, F)
        got = (fall_weight_raw(order, F), order, cd, cy, len(succ), len(ch))
        if best is None or got[0] > best[0]:
            best = got
    _w, order, cd, cy, kept, nchain = best
    stats = {"conflict_events": conf, "cycle_events": cyc,
             "claimed": len(chosen), "kept": kept, "chains": nchain,
             "repair_drops": cd + cy,
             "splice": "dp" if nchain <= SPLICE_CAP else "greedy"}
    return order, stats


def fall_weight_raw(order, F):
    return sum(F.get((order[i], order[i + 1]), 0.0) for i in range(len(order) - 1))


def claimed_weight(edges, bits):
    """What the annealer *thinks* it captured: sum f over the bits it set."""
    return sum(f for i, (_u, _v, f) in enumerate(edges) if i < len(bits) and bits[i])


def local_search(edges, order, F=None, entry=0, max_passes=100):
    """Hill-climb a layout on relocation / swap / segment-reversal moves.

    This is the ExtTSP-shaped half of LLVM's placement: it only accepts strict
    improvements of the dynamic-taken-branch count, it is deterministic, and it is
    handed to BOTH arms (greedy and annealed), because a win that comes from
    post-processing one side is not a win. The entry block is pinned first --
    control starts there, so a "better" order that moves it is not a layout.
    """
    F = F if F is not None else weight_of(edges)
    order = list(order)
    n = len(order)
    if n < 3:
        return order, 0
    if order[0] != entry:                     # repair() guarantees this; belt and braces
        k = order.index(entry)
        order = [entry] + order[:k] + order[k + 1:]
    best = order
    gain = fall_weight_raw(best, F)
    moves = 0
    for _ in range(max_passes):
        improved = False
        for i in range(1, n):
            # `b` is re-read inside the inner loop on purpose. The first version of
            # this pass hoisted it out, and because `best` changes the moment a move
            # is accepted, the hoisted element was still in the list: the next
            # candidate duplicated it and dropped whatever now sat at `i`. The
            # hill-climb was then scoring non-permutations, i.e. layouts with a
            # phantom block and a missing one. A local search that edits the
            # permutation it is given is not a local search.
            for j in range(1, n):
                if i == j:
                    continue
                b = best[i]
                rest = best[:i] + best[i + 1:]
                cand = rest[:j] + [b] + rest[j:]
                g = fall_weight_raw(cand, F)
                if g > gain + 1e-12:
                    best, gain, improved, moves = cand, g, True, moves + 1
        for i in range(1, n):
            for j in range(i + 1, n):
                cand = list(best)
                cand[i], cand[j] = cand[j], cand[i]
                g = fall_weight_raw(cand, F)
                if g > gain + 1e-12:
                    best, gain, improved, moves = cand, g, True, moves + 1
        for i in range(1, n):
            for j in range(i + 2, n):
                cand = best[:i] + best[i:j + 1][::-1] + best[j + 1:]
                g = fall_weight_raw(cand, F)
                if g > gain + 1e-12:
                    best, gain, improved, moves = cand, g, True, moves + 1
        if not improved:
            break
    if sorted(best) != sorted(order):          # invariant guard: a move must permute
        GUARD["ls_corrupt"] += 1
        return order, 0
    return best, moves


# ---------------------------------------------------------------- baselines

def static_layout(n, entry=0):
    """No reordering at all: the pre-emit reverse-postorder numbering."""
    rest = [b for b in range(n) if b != entry]
    return [entry] + rest


def iterated_local_search(edges, n, iters=120, entry=0, seed=1, start=None):
    """ILS: hill-climb, kick, hill-climb again, keep the best. `start` seeds the
    walk from a given layout (used to ask "what does the annealer's answer become
    under the SAME classical post-processing, given more effort?").

    This is the baseline that a classical optimiser would actually deploy, so it
    is the one an annealing claim has to survive: random restarts of the same
    local search, plus double-dive kicks (two random relocations) that let it leave
    a relocation-optimal layout. Deterministic given `seed`.
    """
    import random as _random

    F = weight_of(edges)
    rng = _random.Random(seed)
    cur = list(start) if start else greedy_layout(edges, n, entry=entry)
    cur, _ = local_search(edges, cur, F, entry=entry)
    best, best_g = cur, fall_weight_raw(cur, F)
    kicks = 0
    for _ in range(iters):
        cand = list(cur)
        k = len(cand)
        for _ in range(2 if k > 6 else 1):        # double-dive
            i = rng.randrange(1, k) if k > 1 else 0
            j = rng.randrange(1, k) if k > 1 else 0
            if i == j:
                continue
            b = cand.pop(i)
            cand.insert(j, b)
        cand, _ = local_search(edges, cand, F, entry=entry)
        g = fall_weight_raw(cand, F)
        kicks += 1
        if g > best_g + 1e-12:
            best, best_g = cand, g
        cur = cand if g > best_g - 1e-9 else best
    return best, layout_cost(edges, best), kicks


def greedy_layout(edges, n, entry=0, seed_order=None):
    """LLVM MachineBlockPlacement-shaped greedy.

    Walk forward from the entry always taking the heaviest unplaced successor, so
    the hot path becomes a chain; when it dead-ends, seed a new chain from the
    most likely next block (`seed_order` = placement-probability order or plain
    numbering); finally splice chains by the heaviest join. Irrevocable choice is
    the point: a heavy edge taken early blocks two medium ones later.
    """
    F = weight_of(edges)
    succ = {}
    for u, v, f in edges:
        succ.setdefault(u, []).append((v, f))
    for k in succ:
        succ[k].sort(key=lambda t: (-t[1], t[0]))
    seeds = list(seed_order) if seed_order else list(range(n))
    placed = {entry}
    chains, cur = [], entry
    ch = [cur]
    while True:
        nxt = next((v for v, _f in succ.get(cur, []) if v not in placed), None)
        if nxt is None:
            chains.append(ch)
            cand = [b for b in seeds if b not in placed]
            if not cand:
                break
            start = cand[0]
            placed.add(start)
            ch = [start]
            cur = start
            continue
        placed.add(nxt)
        ch.append(nxt)
        cur = nxt
    chains = [c for c in chains if c]
    order, tail = [], None
    while chains:
        if tail is None:
            pick = 0
        else:
            pick = max(range(len(chains)),
                       key=lambda i: (F.get((tail, chains[i][0]), 0.0), -chains[i][0]))
        c = chains.pop(pick)
        order.extend(c)
        tail = c[-1]
    return order


# ------------------------------------------------------------- exact reference

def held_karp(edges, n, entry=0):
    """Exact optimum layout by subset DP: returns (cost, order, proved).

    Maximises fall-through weight over every permutation that starts at `entry`,
    so it is a proof and not a hope at the sizes T04 sweeps. O(2^n * n^2) with no
    pruning: `EXACT_CAP` keeps a sweep from spending its wall on the reference.
    """
    if n > EXACT_CAP:
        return None, None, False
    W = [[0.0] * n for _ in range(n)]
    for u, v, f in edges:            # += so a parallel arc is counted, not maxed
        W[u][v] += f                 # (fall_weight sums them too; `canonical` is moot)
    size = 1 << n
    dp = [[-1.0] * n for _ in range(size)]
    pr = [[-1] * n for _ in range(size)]
    dp[1 << entry][entry] = 0.0
    for mask in range(size):
        if not (mask >> entry) & 1:
            continue
        row = dp[mask]
        for last in range(n):
            base = row[last]
            if base < 0.0:
                continue
            wrow = W[last]
            for nxt in range(n):
                if (mask >> nxt) & 1:
                    continue
                val = base + wrow[nxt]
                nm = mask | (1 << nxt)
                if val > dp[nm][nxt]:
                    dp[nm][nxt] = val
                    pr[nm][nxt] = last
    full = size - 1
    best, blast = -1.0, -1
    for last in range(n):
        if dp[full][last] > best:
            best, blast = dp[full][last], last
    order, cur, mask = [], blast, full
    while cur != -1:
        order.append(cur)
        prev = pr[mask][cur]
        mask ^= (1 << cur)
        cur = prev
    order.reverse()
    if len(order) != n or order[0] != entry:      # reconstruction guard
        return None, None, False
    return total_freq(edges) - best, order, True



# -------------------------------------------------------------------- solver

def to_bits(seq):
    """Normalise whatever qbsolve hands back into 0/1.

    The response carries two conventions: `best_x` is binary, while the per-rank
    `solution` arrays are Ising spins, and above n = 256 both collapse to a digit
    string. Silently treating a spin vector as a bit vector would flip the whole
    layout, so the convention is detected rather than assumed.
    """
    if isinstance(seq, str):
        t = seq.strip()
        if set(t) <= set("+-1") and "-" in t:
            return [0 if c == "+" else 1 for c in t]
        return [int(c) for c in t or "0"]
    v = list(seq or [])
    if v and min(v) < 0:
        return [0 if int(s) > 0 else 1 for s in v]
    return [int(s) for s in v]


def solve_layout(edges, n, *, solver=None, budget_ms=500, seed=None, algo="pt",
                 replicas=8, top_k=1, entry=0, name="layout", rounds=0,
                 polish=True, want_solutions=True, encoding=None):
    """Build the QUBO, run qbsolve --json, verify, repair and score every candidate.

    Only keys the solver actually accepts are sent (`is_key_ok` in qbsolve.c lists
    them); a typo'd key is silently ignored there, which is how a run can look
    reproducible and not be. `rounds` defaults to 0 on purpose: `rounds > 0` makes
    the walk *finite and bit-reproducible but stops ignoring budget_ms*, so a sweep
    over budgets under that flag measures nothing about budgets. Reproducibility is
    kept where it is claimed: same seed, same engine, statistically.

    Returns raw bookkeeping plus repaired layouts: the number qbsolve optimises is
    a path-cover relaxation, not a layout cost, so the caller compares layouts and
    never energies.
    """
    path = find_solver(solver)
    terms, P = (encoding or layout_qubo)(edges, entry=entry)
    F = weight_of(edges)
    task = {"name": name, "n": len(edges), "qubo": terms,
            "budget_ms": int(budget_ms), "algo": algo,
            "replicas": int(replicas), "top_k": int(top_k),
            "want_solutions": bool(want_solutions)}
    if seed is not None:
        task["seed"] = int(seed)
    if rounds:
        task["rounds"] = int(rounds)
    proc = subprocess.run([path, "--json"], input=json.dumps(task),
                          capture_output=True, text=True, timeout=600)
    if proc.returncode != 0:
        raise RuntimeError(f"qbsolve failed: {proc.stderr.strip()[:400]}")
    res = json.loads(proc.stdout)
    if not res.get("ok"):
        raise RuntimeError(f"qbsolve error: {res.get('error')}")
    warns = res.get("warnings") or []
    qb = res.get("qubo") or {}
    nv = len(edges)

    def decode(bits):
        chosen = [(u, v, f) for i, (u, v, f) in enumerate(edges) if i < len(bits) and bits[i]]
        order, stats = repair(chosen, n, F, entry=entry)
        raw = sum(f for _u, _v, f in chosen)
        pre = layout_cost(edges, order)
        post, moves = (local_search(edges, order, F) if polish else (order, 0))
        return {"layout": order, "stats": stats, "claimed": round(raw, 9),
                "cost_pre": round(pre, 9), "cost": round(layout_cost(edges, post), 9),
                "fall": round(fall_weight(edges, post), 9), "moves": moves,
                "legal": int(sorted(post) == list(range(n)) and post[0] == entry)}

    bx = to_bits(res.get("best_x"))
    short = len(bx) < nv
    d = decode(bx + [0] * (nv - len(bx)))
    ex = energy(terms, bx + [0] * (nv - len(bx)))
    cand = []
    for s in (res.get("solutions") or []):
        cx = to_bits(s.get("solution", s.get("x")))
        if len(cx) != nv:
            continue
        cd = decode(cx)
        cand.append({**cd, "x": cx,
                     "qubo_energy": s.get("qubo_energy"),
                     "exact_energy": energy(terms, cx),
                     "reported": s.get("energy"),
                     "rank": s.get("rank"),
                     "distance_to_best": s.get("distance_to_best")})
    best_cand = min(cand, key=lambda c: c["cost"]) if cand else None
    return {
        "vars": nv, "terms": len(terms), "P": P,
        "reported_energy": res.get("qubo_energy"),
        "best_energy": res.get("best_energy"),
        "exact_energy": ex,
        "energy_mismatch": round(abs(ex - (res.get("qubo_energy") or 0.0)), 9),
        "short_x": int(short),
        "float32_rounded": qb.get("float32_rounded_terms"),
        "rounded_coefficients": qb.get("rounded_coefficients"),
        "constant_shift_c": qb.get("constant_shift_c"),
        "shift_identity": round(abs((res.get("qubo_energy") or 0.0)
                                    - ((res.get("best_energy") or 0.0)
                                       + (qb.get("constant_shift_c") or 0.0))), 9),
        "warnings": warns,
        "layout": d["layout"], "repairs": d["stats"],
        "cost": d["cost"], "cost_pre": d["cost_pre"], "fall": d["fall"],
        "claimed": d["claimed"], "moves": d["moves"], "legal": d["legal"],
        "candidates": cand,
        "best_topk_cost": (best_cand["cost"] if best_cand else None),
        "best_topk_layout": (best_cand["layout"] if best_cand else None),
        "best_topk_pre": (best_cand["cost_pre"] if best_cand else None),
        "candidate_energy_mismatch": max(
            (round(abs(c["exact_energy"] - (c["qubo_energy"] or 0.0)), 9) for c in cand),
            default=0.0),
        "runtime_ms": res.get("runtime_ms"),
        "budget_met": res.get("time_budget_met"),
        "deterministic": res.get("deterministic"),
        "engine": res.get("engine"),
        "flips_per_sec": res.get("flips_per_sec"),
        "greedy_gap_pct": res.get("greedy_gap_pct"),
        "swap_acceptance": res.get("swap_acceptance_overall_effective"),
        "temperatures_source": (res.get("temperatures") or {}).get("source"),
        "t_min": (res.get("temperatures") or {}).get("t_min"),
        "t_max": (res.get("temperatures") or {}).get("t_max"),
        "rounds_done": res.get("rounds_done"),
        "notes": res.get("notes"),
    }


def main():
    import argparse
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--budget-ms", type=int, default=300)
    ap.add_argument("--replicas", type=int, default=8)
    a = ap.parse_args()
    # a diamond with a loop: the smallest CFG where the greedy choice is wrong
    edges = quantize([(0, 1, 1.0), (1, 2, 0.6), (1, 3, 0.4), (2, 4, 0.6),
                      (3, 4, 0.4), (4, 5, 1.0), (5, 4, 3.0), (5, 6, 1.0)])
    n = 7
    r = solve_layout(edges, n, budget_ms=a.budget_ms, replicas=a.replicas, seed=7)
    g = greedy_layout(edges, n)
    gp, _ = local_search(edges, g)
    ex, exo, ok = held_karp(edges, n)
    print(f"vars={r['vars']} terms={r['terms']} P={r['P']}")
    print(f"exact    cost={ex:.4f} order={exo} proved={ok}")
    print(f"greedy   cost={layout_cost(edges, g):.4f}  +LS {layout_cost(edges, gp):.4f}")
    print(f"qbsolve  cost={r['cost']:.4f} (pre-LS {r['cost_pre']:.4f}) "
          f"layout={r['layout']}")
    print(f"         claimed={r['claimed']} kept={r['repairs']} moves={r['moves']}")
    print(f"energy reported={r['reported_energy']} exact={r['exact_energy']} "
          f"mismatch={r['energy_mismatch']} shift={r['shift_identity']} "
          f"rounded={r['float32_rounded']} warnings={len(r['warnings'])}")
    print(f"top-k    best={r['best_topk_cost']} over {len(r['candidates'])} candidates")


if __name__ == "__main__":
    main()
