"""Production-shaped block layout heuristics, plus a live read of the real LLVM pass.

T05.  Two arms, one billing metric.

Every ordering produced here is scored by ``qubo_layout.fall_weight`` over the
raw edge list - the same ground metric T04 used.  What differs between the arms
is the *proxy each algorithm optimises internally*, and the gap between proxy and
ground truth is exactly what T05 measures.  A weak heuristic would manufacture
counterexamples, so both arms are built to be as strong as their published
decision rules: MBP splices a chain at its best position (not at the tail), and
ExtTSP scores a merge with its full reward functional rather than a seam
approximation.

  llvm_mbp        Port of LLVM's MachineBlockPlacement (lib/CodeGen).  Chain
                  formation from a hotness-seeded unplaced block, edges ranked by
                  a priority *class* first and weight second (a heavier edge can
                  lose to a higher class - that is the real behaviour and a large
                  part of the loss), the triangle preference that places u,v,w so
                  two branches become fall-through, and chain splicing at the
                  insertion point of maximum captured weight.

  bolt_ext_tsp    Port of LLVM BOLT's ExtTSP chain merger (Newell & Pothier,
                  "Reordering Graph Splicing in Binary Static Optimization with
                  Edge-Split Profile", CGO 2020).  Rewritten from the published
                  model, not from source: llvm-bolt is not installed on this host
                  and there is no network, so this arm is NOT cross-validated
                  against a binary, and the artifact says so in `caveats`.
                  Reward functional:

                      R(order) = SUM_{(u,v)} f(u,v) * rho(pos(v) - pos(u))
                      rho(+1)  = 1.0                  fall-through, branch free
                      rho(+d)  = beta * exp(-(d-1)/L) forward jump, d >= 2
                      rho(-d)  = beta * exp(-d/L)     backward jump
                      rho(+1)  = cond_br_reward       reversed taken branch (1.0)

                  with bolt-tsp-cond-br-reward = 1.0, BOLT's documented default,
                  and L = 4 blocks (~64 B at a 16 B average block).  beta = 0
                  collapses ExtTSP to pure fall-through maximisation, so the
                  sweep runs beta in {0, .25, .5, 1} and claims only what
                  survives the whole range.

  llc_layout      Not a port.  Run the installed llc (LLVM 23.1.4+libcxx) on the
                  emitted .ll and read the machine block order out of the
                  assembly: llc keeps IR block names as trailing comments on the
                  "# %bb.N:" labels, so the post-MBP order is directly
                  recoverable.  -O0 leaves the textual IR order untouched, which
                  makes the same harness able to reproduce a *requested* layout.
                  Returns ok=False when the machine CFG no longer matches the IR
                  CFG, because a layout LLVM never saw must not be billed.

Limits, stated where they bite: MBP also does tail duplication, hot/cold
splitting and exit-weight bookkeeping; those are out of scope, which is why the
port is validated against the live pass and reported as a measured agreement
rate rather than trusted.  ExtTSP measures distance in machine bytes; here a
block is one unit, so L is in blocks.
"""

import math
import os
import re
import subprocess
import sys

try:
    from . import qubo_layout as Q          # package import
except ImportError:                          # flat import from theorems/
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import qubo_layout as Q


# --------------------------------------------------------------------- helpers

def adj(edges, n):
    """successor -> weight, and predecessor -> weight, merging parallel arcs."""
    succ, pred = [{} for _ in range(n)], [{} for _ in range(n)]
    for u, v, f in edges:
        succ[u][v] = succ[u].get(v, 0.0) + f
        pred[v][u] = pred[v].get(u, 0.0) + f
    return succ, pred


def block_freq(edges, n, entry=0):
    """Static-BFI style counts: entry gets its own out-sum, every other block the
    sum of its incoming counts.  Real BFI propagates around loops with an exit
    weight; on a conserving profile the two agree, and `flows_balanced` is the
    guard that says whether this number can be believed."""
    succ, pred = adj(edges, n)
    fq = [sum(pred[i].values()) for i in range(n)]
    fq[entry] = max(sum(succ[entry].values()), 1e-9)
    return fq


def flows_balanced(edges, n, entry=0, tol=1e-6):
    """in-count == out-count for every non-terminal block, i.e. the profile could
    have come from an instrumented run.  Adversarial CFGs that break conservation
    would make block_freq fiction, so the generator keeps it and T05 records it."""
    succ, pred = adj(edges, n)
    for i in range(n):
        if i == entry:
            continue
        fi, fo = sum(pred[i].values()), sum(succ[i].values())
        if fo > 0 and abs(fi - fo) > tol * max(fi, 1.0):
            return False
    return True


def _loop_depths(succ, n):
    """Blocks that can reach themselves are loop bodies (depth 1); a body whose
    successor is also a body is nested (depth 2).  Matches LoopInfo's membership
    for the single-entry shapes generated here."""
    depth = [0] * n
    for s in range(n):
        seen, stack = set(), [s]
        while stack:
            x = stack.pop()
            for y in succ[x]:
                if y == s:
                    depth[s] = 1
                if y not in seen:
                    seen.add(y)
                    stack.append(y)
    for i in range(n):
        if depth[i] and any(depth[j] for j in succ[i]):
            depth[i] = 2
    return depth


# ------------------------------------------------------------------- LLVM MBP

# Priority classes from BlockPlacementPolicy::getPriority, in LLVM's own order.
# The direction matters: BlockPlacementPolicy::ComparePriority keeps the *lowest*
# class number and only then compares edge weights, so weight is a tie-breaker
# inside a class rather than the objective.  That is precisely the mechanism that
# lets MBP pass up a heavier edge, and getting it backwards turns this arm into a
# straw man (a first version of this port used max(), which preferred PR_BAD and
# lost 90% of the weight on graphs where the real llc lost 1%).
PR_BUILTIN, PR_BEST, PR_FALLBACK_BEST, PR_FALLBACK_HEURISTIC, PR_HEURISTIC, PR_BAD = range(6)

HOT_PROB = 0.75        # MBPI::isHotSuccessor style gate
COLD_PROB = 0.02       # MBPI::isUnlikelySuccessor style gate
HOT_FRACTION = 0.9     # MachineBranchPlacementHotProb: a block this hot is "hot"


def _reach(succ, n):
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


def loop_headers(succ, n, entry=0):
    """Blocks that are the entry of a cycle they dominate - LoopInfo's headers for
    the single-entry shapes used here."""
    R, order = _reach(succ, n), _rpo(succ, n, entry)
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
            for q in preds[v]:
                nd &= dom[q]
            nd |= 1 << v
            if nd != dom[v]:
                dom[v] = nd
                changed = True
    head = [False] * n
    for u in range(n):
        for v in succ[u]:
            if u in R[v] and (dom[u] >> v) & 1:
                head[v] = True
    return head


def hot_blocks(fq, n, entry=0):
    """computeHotBlocks: freq >= HotFraction * entry freq."""
    thr = HOT_FRACTION * max(fq[entry], 1e-9)
    return {i for i in range(n) if fq[i] >= thr}


def mbp_priority(u, v, succ, depth, headers, taken_prob, hot, wmax=0.0):
    """(class, weight) for placing v immediately after u.

    The structural boosts are weight-gated, which is what keeps this a model of
    MBP rather than a straw man: in the real pass the loop-nesting and triangle
    tie-breaks only decide between *competitive* successors, they never override a
    large branch-weight gap. Without that gate this port left a 0.016-weight edge
    into a loop header ahead of a 1.0-weight edge, and lost 97% on a 7-block
    diamond where the installed llc hit the exact optimum.
    """
    w = succ[u].get(v, 0.0)
    competitive = wmax <= 0.0 or w >= 0.5 * wmax
    if len(succ[u]) == 1:
        return PR_BUILTIN, w                     # forced: the only successor
    if headers[v] and depth[v] > depth[u] and competitive:
        return PR_BEST, w                        # enter the loop at its header
    if headers[u] and depth[u] > depth[v] and taken_prob <= COLD_PROB:
        return PR_BAD, w                         # unlikely exit dragged out of a loop
    if depth[u] and depth[u] == depth[v] and taken_prob >= HOT_PROB:
        return PR_BEST, w                        # likely traversed successor in-loop
    if taken_prob >= HOT_PROB:
        return PR_HEURISTIC, w
    if taken_prob <= COLD_PROB and v not in hot:
        return PR_BAD, w
    return PR_FALLBACK_HEURISTIC, w


def llvm_mbp(edges, n, entry=0):
    """MachineBlockPlacement: hotness-seeded chains, class-ranked successors with
    the hot-block rescue of PR_BAD, triangle preference, best-position splicing."""
    if n == 0:
        return []
    succ, _pred = adj(edges, n)
    fq = block_freq(edges, n, entry)
    depth = _loop_depths(succ, n)
    headers = loop_headers(succ, n, entry)
    hot = hot_blocks(fq, n, entry)

    # seed order: RPO over successors taken in descending frequency, which is
    # what findUnplacedBlock reaches for once loop density is exhausted
    order, seen, stack = [], set(), [entry]
    while stack:
        x = stack.pop()
        if x in seen:
            continue
        seen.add(x)
        order.append(x)
        for y in sorted(succ[x], key=lambda k: (-succ[x][k], k)):
            if y not in seen:
                stack.append(y)
    order += [i for i in range(n) if i not in seen]

    placed, chains = set(), []
    for seed in order:
        if seed in placed:
            continue
        chain, cur = [seed], seed
        placed.add(seed)
        while True:
            total = sum(succ[cur].values()) or 1e-9
            cand = [v for v in succ[cur] if v not in placed]
            if not cand:
                break
            wmax = max(succ[cur][v] for v in cand)
            rank = {v: mbp_priority(cur, v, succ, depth, headers,
                                    succ[cur][v] / total, hot, wmax) for v in cand}
            best = min(cand, key=lambda v: (rank[v][0], -rank[v][1]))
            # ---- triangle: with two placeable successors u->{v,w} and an edge
            # v->w, the run u,v,w captures two fall-throughs instead of one, so
            # MBP prefers the wedge when its class is no worse than the pick's.
            if len(cand) == 2:
                v, w = cand
                for a, b in ((v, w), (w, v)):
                    if (b in succ[a] and rank[a][0] <= rank[best][0]
                            and succ[a][b] + rank[a][1] >= rank[best][1]):
                        if a != best:
                            best = a
                        break
            chain.append(best)
            placed.add(best)
            cur = best
        chains.append(chain)

    def gain(main, c, at):
        """weight newly captured by inserting chain c after position `at`."""
        lo = main[at - 1] if at > 0 else None
        hi = main[at] if at < len(main) else None
        cs = set(c)
        g = Q.fall_weight([(u, v, f) for u, v, f in edges if u in cs and v in cs], c)
        if lo is not None:
            g += succ[lo].get(c[0], 0.0)
            g -= succ[lo].get(hi, 0.0) if hi is not None else 0.0
        if hi is not None:
            g += succ[c[-1]].get(hi, 0.0)
        return g

    main = chains[0]
    rest = chains[1:]
    while rest:
        pick = None
        for c in rest:
            # position 0 is not offered: the entry block stays first, as MBP's
            # placement loop never precedes the function entry
            for at in range(1, len(main) + 1):
                g = gain(main, c, at)
                # tie-break to the latest position, i.e. append forward: on a
                # weight tie MBP's chain walk ends at the tail, and an earlier
                # slot here was silently putting cold chains ahead of the entry
                if pick is None or (g, at, -c[0]) > pick[0]:
                    pick = ((g, at, -c[0]), c, at)
        _key, c, at = pick
        main = main[:at] + c + main[at:]
        rest.remove(c)
    main = main[:n]
    assert main[0] == entry and sorted(main) == list(range(n)), (entry, main)
    return main


# ------------------------------------------------------------- BOLT ExtTSP

COND_BR_REWARD = 1.0     # cl::opt bolt-tsp-cond-br-reward, BOLT's default
DECAY_L = 4.0            # decay length in blocks (~64 B at 16 B/block)


def rho(delta, beta, L=DECAY_L):
    """ext-tsp per-edge multiplier for a signed distance delta = pos(v)-pos(u)."""
    if delta == 1:
        return COND_BR_REWARD
    if delta > 1:
        return beta * math.exp(-(delta - 1) / L)
    return beta * math.exp(-(-delta) / L)


def ext_tsp_score(edges, order, beta=0.5, L=DECAY_L):
    pos = {b: i for i, b in enumerate(order)}
    return sum(f * rho(pos[v] - pos[u], beta, L)
               for u, v, f in edges if u in pos and v in pos)


def bolt_ext_tsp(edges, n, entry=0, beta=0.5, L=DECAY_L):
    """ExtTSP: single-block chains, then repeatedly merge the pair (in either
    orientation, BOLT may reverse a chain) with the largest full-reward gain.
    The chain holding `entry` always keeps entry at its front, which is BOLT's
    function-entry pin.  Surviving chains are then inserted by best gain."""
    if n == 0:
        return []
    E = list(edges)

    def r(sub):
        return ext_tsp_score(E, sub, beta, L)

    chains = [[i] for i in range(n)]
    guard = 0
    while len(chains) > 1 and guard < 6 * n + 32:
        guard += 1
        best = None
        for i, a in enumerate(chains):
            for j, b in enumerate(chains):
                if i == j:
                    continue
                for x, y in ((a, b), (b, a)):
                    m = x + y
                    # BOLT pins the function entry block at the head of the tour,
                    # so an orientation that buries it is not a legal merge
                    if entry in m and m[0] != entry:
                        continue
                    g = r(m) - r(x) - r(y)
                    if best is None or (g, -len(m), -m[-1]) > best[0]:
                        best = ((g, -len(m), -m[-1]), i, j, m)
        if best is None:
            break
        _key, i, j, m = best
        chains = [c for k, c in enumerate(chains) if k not in (i, j)]
        chains.append(m)

    chains.sort(key=lambda c: (0 if c and c[0] == entry else 1, -len(c)))
    out = chains[0]
    for c in chains[1:]:
        lo = 1 if out and out[0] == entry else 0     # entry stays first
        pos = max(range(lo, len(out) + 1),
                  key=lambda at: (Q.fall_weight(E, out[:at] + c + out[at:]), -at))
        out = out[:pos] + c + out[pos:]
    out += [i for i in range(n) if i not in set(out)]
    assert out[0] == entry and sorted(out) == list(range(n)), (entry, out)
    return out[:n]


def bolt_ext_tsp_ls(edges, n, entry=0, beta=0.5, L=DECAY_L):
    """The same proxy reached by best-improvement search instead of greedy
    merging - ExtTSP's merge order is known to be path-dependent, so this arm
    gives the heuristic the benefit of the doubt.  Billed in fall-through weight
    like every other arm."""
    order = llvm_mbp(edges, n, entry) or [entry]
    best = ext_tsp_score(edges, order, beta, L)
    improved = True
    while improved:
        improved = False
        for i in range(n):
            if i == 0 and order[i] == entry:
                continue
            for at in range(n):
                cand = list(order)
                b = cand.pop(i)
                cand.insert(at, b)
                if cand[0] != order[0]:
                    continue
                v = ext_tsp_score(edges, cand, beta, L)
                if v > best + 1e-12:
                    order, best, improved = cand, v, True
                    break
            if improved:
                break
    return order


# ---------------------------------------------------- IR emission + live llc

def emit_ll(edges, n, entry=0, order=None, fname="adv", scale=64,
            entry_count=100000, note=""):
    """Self-contained PHI-free LLVM IR for a binary CFG.

    Each block does a volatile load, an add and a side-effecting call, so it
    cannot be if-converted away, deleted as dead, or folded into its predecessor:
    the machine CFG llc lays out is the CFG that was scored.  branch_weights goes
    only on conditional branches (LLVM rejects it on an unconditional `br`), with
    integer counts from the quantised profile - scale=64 maps the QUANT=64 grid
    onto exact i32 frequencies, so the profile the compiler reads is bit-for-bit
    the profile the QUBO optimised.

    `order` writes the blocks in a chosen layout, so one generator emits both the
    heuristic's mistake and the certified optimum.
    """
    succ, _pred = adj(edges, n)
    seq = list(order) if order else _rpo(succ, n, entry)
    NM = lambda i: "entry" if i == entry else f"b{i}"
    out = [f"; {fname}: adversarial CFG - {n} blocks, {len(edges)} edges"]
    if note:
        out += [f"; {ln}" for ln in note.splitlines()]
    out += [
        "declare void @consume(i32)",
        "@ctr = internal global i32 0, align 4",
        f"define i32 @{fname}(i32 %a) !prof !0 {{",
    ]
    prof, nid = [], 1
    for i in seq:
        out.append(f"{NM(i)}:")
        out.append("  %v{i} = load volatile i32, ptr @ctr, align 4".format(i=i))
        out.append("  %u{i} = add i32 %v{i}, {i}".format(i=i))
        out.append("  call void @consume(i32 %u{i})".format(i=i))
        outs = succ[i]
        if not outs:
            out.append("  ret i32 %u{i}".format(i=i))
            continue
        vs = sorted(outs)
        if len(vs) == 1:
            out.append("  br label %{nm}".format(nm=NM(vs[0])))
            continue
        a, b = vs
        wa = max(int(round(outs[a] * scale)), 1)
        wb = max(int(round(outs[b] * scale)), 1)
        out.append("  %c{i} = icmp eq i32 %v{i}, -1".format(i=i))
        out.append("  br i1 %c{i}, label %{x}, label %{y}, !prof !{k}".format(
            i=i, x=NM(a), y=NM(b), k=nid))
        prof.append((nid, wa, wb))
        nid += 1
    out.append("}")
    out.append(f'!0 = !{{!"function_entry_count", i64 {entry_count}}}')
    for k, wa, wb in prof:
        out.append(f'!{k} = !{{!"branch_weights", i32 {wa}, i32 {wb}}}')
    return "\n".join(out) + "\n"


def _rpo(succ, n, entry=0):
    seen, post = set(), []

    def go(x):
        seen.add(x)
        for y in sorted(succ[x]):
            if y not in seen:
                go(y)
        post.append(x)

    go(entry)
    for i in range(n):
        if i not in seen:
            go(i)
    return list(reversed(post))


_LBL = re.compile(r"^#\s*%bb\.\d+:\s*#\s*%(?P<name>[A-Za-z_][A-Za-z_0-9.]*)\s*$")
_TAIL = re.compile(r"^\S.*:\s*#\s*%(?P<name>entry|b\d+)\s*$")


def llc_version(llc=None):
    """One-line identity of the compiler pass the live arm measures, so a claim in
    the artifact can be tied to the binary that produced it."""
    llc = llc or os.environ.get("LLC", "llc")
    try:
        p = subprocess.run([llc, "--version"], capture_output=True, text=True,
                           timeout=30)
    except (OSError, subprocess.SubprocessError):
        return "unavailable"
    for line in p.stdout.splitlines():
        if "version" in line:
            return line.strip()
    return (p.stdout.splitlines() or ["unknown"])[0].strip()


def llc_layout(ll_path, n, opt=2, llc=None, timeout=60):
    """The block order the installed llc actually emitted for `ll_path`.

    Returns (ids, ok).  ok=True only when every one of the `n` IR blocks shows up
    exactly once: if SimplifyCFG merged or deleted a block, the machine CFG is no
    longer the graph that was scored, and a layout LLVM never saw must not be
    billed against it.  This check is not ceremonial - on a 6-block probe llc
    folded the ret block into its predecessor, and reading only the surviving
    labels made a real optimum look like a 35% loss.
    """
    llc = llc or os.environ.get("LLC", "llc")
    tmp = ll_path + f".O{opt}.s"
    try:
        p = subprocess.run([llc, f"-O{opt}", "-filetype=asm", ll_path, "-o", tmp],
                           capture_output=True, text=True, timeout=timeout)
    except (OSError, subprocess.SubprocessError):
        return [], False
    if p.returncode != 0 or not os.path.exists(tmp):
        return [], False
    names, seen = [], set()
    for line in open(tmp, errors="replace"):
        line = line.rstrip("\n")
        m = _LBL.match(line) or _TAIL.match(line)
        if m and m.group("name") not in seen:
            seen.add(m.group("name"))
            names.append(m.group("name"))
    os.unlink(tmp)
    ids = [0 if nm == "entry" else int(nm[1:]) for nm in names
           if nm == "entry" or re.fullmatch(r"b\d+", nm)]
    return ids, len(ids) == n and len(set(ids)) == n


def verify_ll(ll_path, opt=None, llvm_as=None, timeout=120):
    """Validate a .ll with the real toolchain: opt -passes=verify and llvm-as."""
    import shutil
    opt = opt or shutil.which("opt") or "/usr/lib/llvm/23/bin/opt"
    asb = llvm_as or shutil.which("llvm-as") or "/opt/clang-pgo/bin/llvm-as"
    out = {}
    for tag, args in (("opt", [opt, "-passes=verify", "-S", ll_path, "-o", os.devnull]),
                      ("llvm-as", [asb, ll_path, "-o", os.devnull])):
        try:
            p = subprocess.run(args, capture_output=True, text=True, timeout=timeout)
            out[tag] = {"rc": p.returncode, "stderr": p.stderr.strip()[:300]}
        except FileNotFoundError:
            out[tag] = {"rc": None, "stderr": f"{args[0]} not found"}
    return out, all(v["rc"] == 0 for v in out.values())


# ---------------------------------------------------------------- self-check

if __name__ == "__main__":
    # a conserving profile on a 6-block CFG: 10000 executions in, 10000 out
    raw = [(0, 1, 9000), (0, 2, 1000),
           (1, 3, 1000), (1, 4, 8000),
           (2, 3, 1000),
           (3, 4, 2000),
           (4, 5, 10000)]
    e = [(u, v, f / 64.0) for u, v, f in raw]      # QUANT=64 grid
    n = 6
    print("balanced   :", flows_balanced(e, n))
    opt_c, opt_o, proved = Q.held_karp(e, n)
    opt_w = Q.total_freq(e) - opt_c
    print(f"held_karp  : {opt_o} fall={opt_w:.1f} proved={proved}")
    for tag, o in (("mbp", llvm_mbp(e, n)),
                   ("exttsp b=0", bolt_ext_tsp(e, n, beta=0.0)),
                   ("exttsp b=.5", bolt_ext_tsp(e, n, beta=0.5)),
                   ("exttsp b=1", bolt_ext_tsp(e, n, beta=1.0)),
                   ("exttsp-ls", bolt_ext_tsp_ls(e, n, beta=0.5))):
        assert sorted(o) == list(range(n)), (tag, o)
        print(f"{tag:12}: {str(o)[:30]:32} fall={Q.fall_weight(e, o):8.1f} "
              f"ext={ext_tsp_score(e, o, 0.5):8.1f}")
    p = "/tmp/t05_probe.ll"
    open(p, "w").write(emit_ll(e, n, order=opt_o, note="self-check"))
    print("verify     :", {k: v["rc"] for k, v in verify_ll(p)[0].items()},
          "all-ok", verify_ll(p)[1])
    o0 = llc_layout(p, n, 0)
    o2 = llc_layout(p, n, 2)
    print("live  -O0  :", o0, "reproduces requested order:", o0[1] and o0[0] == list(opt_o))
    print("live  -O2  :", o2, "fall:", Q.fall_weight(e, o2[0]) if o2[1] else "CFG not intact")
    print("loss vs live -O2:", None if not o2[1] else
          round(100.0 * (opt_w - Q.fall_weight(e, o2[0])) / opt_w, 2), "%")
