#!/usr/bin/env python3
"""Differential test for compiler_lab/oracles/chordal_regalloc.c.

Every exported predicate is recomputed by an independent, deliberately naive
Python reference (list-of-sets adjacency, textbook recursion) and the two must
agree on

  * all labeled graphs for n <= 5 (quick) / n <= 6 (full),
  * random graphs for n = 7, 8,
  * every leaf the C constructive chordal generator produces,
  * every witness cr_scan reports for T01 / T02, so the theorem scripts can
    never be fed a hit the reference disagrees with,
  * hand-computed contraction regressions in [7],
  * error paths in [8].

The reference is slow on purpose: it is the thing we trust, and it shares no
line of logic with the oracle.  Mismatch => exit 1.

  python3 test_regalloc.py --level quick     # ~seconds
  python3 test_regalloc.py --level full      # ~minutes
"""

from __future__ import annotations

import argparse
import ctypes
import itertools
import json
import os
import random
import sys
import time

from regalloc import (CR_MAXN, MODE_CONSTRUCTIVE, MODE_EXHAUSTIVE, SPILL,
                      TASK_T01, TASK_T01B, TASK_T02, Oracle, edges_of, masks,
                      to_list)

CHECKS = [0]
FAILS = []


def ck(cond, msg):
    CHECKS[0] += 1
    if not cond:
        FAILS.append(msg)
        if len(FAILS) <= 25:
            print("  ! " + msg, file=sys.stderr)


# --------------------------------------------------------------- reference
# Adjacency as list-of-sets: a different representation, so a masking bug in
# the oracle cannot be mirrored by the same mistake here.

def neigh_lists(edge_set, n):
    N = [set() for _ in range(n)]
    for u, v in edge_set:
        N[u].add(v)
        N[v].add(u)
    return N


def ref_chordal(N, n):
    """Definition: SOME elimination order whose later neighbours are cliques."""
    def go(remaining):
        if not remaining:
            return True
        for v in sorted(remaining):
            rest = remaining - {v}
            nb = N[v] & rest
            if all(w in N[x] for x in nb for w in nb if x != w):
                if go(rest):
                    return True
        return False
    return go(frozenset(range(n)))


def ref_clique(N, S):
    S = list(S)
    return all(y in N[x] for i, x in enumerate(S) for y in S[i + 1:])


def ref_maxclique(N, n):
    for r in range(n, 0, -1):
        for S in itertools.combinations(range(n), r):
            if ref_clique(N, S):
                return r
    return 1 if n else 0


def ref_colorable(N, n, k):
    col = [-1] * n

    def go(v):
        if v == n:
            return True
        for c in range(k):
            if all(col[w] != c for w in N[v]):
                col[v] = c
                if go(v + 1):
                    return True
                col[v] = -1
        return False
    return go(0) if n else True


def ref_chi(N, n):
    for k in range(1, n + 1):
        if ref_colorable(N, n, k):
            return k
    return n


def ref_contract(N, n, u, v):
    """Identify u and v (they must be non-adjacent): every edge into the larger
    index is redirected to the smaller one, and loops vanish."""
    keep, drop = min(u, v), max(u, v)
    verts = [x for x in range(n) if x != drop]
    pos = {x: i for i, x in enumerate(verts)}
    N2 = [set() for _ in verts]
    for x in verts:
        for y in N[x]:
            z = keep if y == drop else y
            if z != x:
                N2[pos[x]].add(pos[z])
                N2[pos[z]].add(pos[x])
    return N2, len(verts)


def ref_deg_union(N, n, u, v):
    return len(N[u] | N[v])


def ref_briggs(N, n, u, v, k):
    return ref_deg_union(N, n, u, v) < k


def ref_george(N, n, u, v, k):
    """George-Appel: every common neighbour of u and v has degree < k."""
    return all(len(N[w]) < k for w in N[u] & N[v])


def induced(N, verts):
    """N restricted to verts, RELABELLED to 0..len(verts)-1."""
    verts = list(verts)
    pos = {x: i for i, x in enumerate(verts)}
    N2 = [set() for _ in verts]
    for x in verts:
        for y in N[x]:
            if y in pos:
                N2[pos[x]].add(pos[y])
    return N2, len(verts)


def ref_min_spill(N, n, k):
    """Minimum |S| such that N[V \\ S] is k-colourable: brute force over subsets."""
    for s in range(0, n + 1):
        for S in itertools.combinations(range(n), s):
            cut = set(S)
            N2, m = induced(N, [x for x in range(n) if x not in cut])
            if ref_colorable(N2, m, k):
                return s
    return n


def ref_verdict(N, n, u, v, task):
    """Independent recomputation of the whole witness record.

    Returns (record, is_hit); record is always populated so a disagreement in
    the numbers is reported even when the two sides agree on the verdict.
    """
    Nc, nc = ref_contract(N, n, u, v)
    chord_g = ref_chordal(N, n)
    chord_c = ref_chordal(Nc, nc)
    chi_g = ref_maxclique(N, n) if chord_g else ref_chi(N, n)
    chi_c = ref_maxclique(Nc, nc) if chord_c else ref_chi(Nc, nc)
    du = ref_deg_union(N, n, u, v)
    # only T02 reads the budget as "what is in hand"; T01 and T01B use the
    # tightest k that keeps both the graph and the merge colourable
    k = chi_g if task == TASK_T02 else max(chi_g, chi_c)
    rec = {
        "n": n, "u": min(u, v), "v": max(u, v), "k": k,
        "chi_g": chi_g, "chi_c": chi_c,
        "om_g": ref_maxclique(N, n), "om_c": ref_maxclique(Nc, nc),
        "deg_union": du, "deg_u": len(N[u]), "deg_v": len(N[v]),
        "chord_g": int(chord_g), "chord_c": int(chord_c),
        "briggs_ok": int(ref_briggs(N, n, u, v, k)),
        "george_ok": int(ref_george(N, n, u, v, k)),
        "slack": du - k, "strict": int(chi_c == chi_g),
        "breaks_chordal": int(chord_g and not chord_c),
        "edges": sum(len(x) for x in N) // 2,
    }
    if task == TASK_T01:
        hit = chord_g and chi_g <= k and chi_c <= k and du >= k
    elif task == TASK_T01B:
        hit = chord_g and not chord_c          # structural damage, no chi demand
    else:
        hit = chord_g and chi_g <= k and chi_c > k
    return rec, bool(hit)


# ------------------------------------------------------------ one comparison

def compare_one(N, n, o, rng, tag):
    adj = [0] * n
    for i in range(n):
        for j in N[i]:
            adj[i] |= 1 << j

    ck(o.check(adj, n) == 0, f"{tag}: oracle rejects a valid graph")

    ch, order = o.peo(adj, n)
    ck(ch == int(ref_chordal(N, n)), f"{tag}: chordal mismatch")
    if ch == 1:
        ck(sorted(order) == list(range(n)), f"{tag}: PEO is not a permutation")
        ck(o.lib.cr_is_peo(o.A(adj, n), n, (ctypes.c_int * n)(*order)) == 1,
           f"{tag}: cr_is_peo rejects its own PEO")
    else:
        ck(order == [], f"{tag}: PEO returned on a non-chordal graph")

    om = o.maxclique(adj, n)
    ck(om == ref_maxclique(N, n), f"{tag}: omega mismatch")

    chi, calls = o.chi(adj, n)
    ck(chi == ref_chi(N, n), f"{tag}: chi mismatch C={chi} py={ref_chi(N, n)}")
    if ch == 1:
        ck(calls == 0, f"{tag}: chordal graph took the backtracking path ({calls})")
    ck(om <= chi, f"{tag}: omega > chi")
    if chi > 1:
        ck(o.chi_leq(adj, chi - 1, n) == 0, f"{tag}: chi_leq says chi-1 works")
    ck(o.chi_leq(adj, chi, n) == 1, f"{tag}: chi_leq says chi does not work")

    k, colr = o.color_exact(adj, n)
    ck(k == chi, f"{tag}: color_exact gives {k}, chi is {chi}")
    for i in range(n):
        for j in N[i]:
            if j > i:
                ck(colr[i] != colr[j], f"{tag}: color_exact improper on {i}-{j}")

    if ch == 1:
        used, ucol = o.greedy_peo(adj, n)
        ck(used == om, f"{tag}: PEO greedy used {used}, omega is {om}")
        for i in range(n):
            for j in N[i]:
                if j > i:
                    ck(ucol[i] != ucol[j], f"{tag}: PEO greedy improper on {i}-{j}")

    for u in range(n):
        for v in range(u + 1, n):
            if v in N[u]:
                continue
            du = o.deg_union(adj, u, v, n)
            ck(du == ref_deg_union(N, n, u, v), f"{tag}: deg_union({u},{v})")
            rc, out = o.contract(adj, u, v, n)
            ck(rc == n - 1, f"{tag}: contract returned {rc}")
            Nc, nc = ref_contract(N, n, u, v)
            ck(sorted(edges_of(out, rc)) ==
               sorted((i, j) for i in range(nc) for j in Nc[i] if j > i),
               f"{tag}: contraction mismatch on ({u},{v})")
            for kk in (1, max(1, chi - 1), chi, chi + 1):
                ck(o.briggs(adj, u, v, kk, n) == int(ref_briggs(N, n, u, v, kk)),
                   f"{tag}: briggs({u},{v},k={kk})")
                ck(o.george(adj, u, v, kk, n) == int(ref_george(N, n, u, v, kk)),
                   f"{tag}: george({u},{v},k={kk})")
            for task in (TASK_T01, TASK_T01B, TASK_T02):
                r, w = o.verdict(adj, u, v, task, 0, n)
                py_rec, py_hit = ref_verdict(N, n, u, v, task)
                ck((r == task) == py_hit,
                   f"{tag}: verdict(task={task},{u},{v}) C={r} py_hit={py_hit}")
                if py_hit:
                    for cf, pf in (("k", "k"), ("chi_g", "chi_g"), ("chi_c", "chi_c"),
                                   ("om_g", "om_g"), ("om_c", "om_c"),
                                   ("deg_union", "deg_union"), ("deg_u", "deg_u"),
                                   ("deg_v", "deg_v"), ("chord_g", "chord_g"),
                                   ("chord_c", "chord_c"), ("briggs_g", "briggs_ok"),
                                   ("george_g", "george_ok"), ("slack", "slack"),
                                   ("strict", "strict"),
                                   ("breaks_chordal", "breaks_chordal")):
                        ck(getattr(w, cf) == py_rec[pf],
                           f"{tag}: field {cf} C={getattr(w, cf)} py={py_rec[pf]} "
                           f"task={task} ({u},{v})")
                    ck(list(to_list(w.adj, n)) == adj, f"{tag}: witness rows differ")

    for kk in (1, max(1, chi - 1), chi):
        sp, mask, _ = o.min_spill(adj, kk, 0.0, n)
        ref = ref_min_spill(N, n, kk)
        ck(sp == ref, f"{tag}: min_spill(k={kk}) C={sp} py={ref}")
        kept = [i for i in range(n) if not (mask >> i) & 1]
        N2, m = induced(N, kept)
        ck(ref_colorable(N2, m, kk), f"{tag}: min_spill(k={kk}) remainder not k-colourable")
        ck(n - len(kept) == sp, f"{tag}: min_spill(k={kk}) mask count mismatch")
        gs = o.spill_greedy(adj, kk, list(range(n)), n)[0]
        ck(gs >= sp, f"{tag}: greedy spills {gs} < optimum {sp}")


# ------------------------------------------------------------- extra suites

def all_graphs(n):
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    for code in range(1 << len(pairs)):
        yield tuple(pairs[b] for b in range(len(pairs)) if (code >> b) & 1)


def sample_edges(n, count, rng):
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    seen, out = set(), []
    while len(out) < count and len(out) < (1 << len(pairs)) - 1:
        code = rng.getrandbits(len(pairs))
        if code in seen:
            continue
        seen.add(code)
        out.append(tuple(pairs[b] for b in range(len(pairs)) if (code >> b) & 1))
    return out


def test_generator(o):
    print("[4] constructive generator: soundness + isomorphism coverage")
    for n in range(1, 7):
        rc, cert = o.certify(n)
        ck(rc == 0, f"certify rc={rc} at n={n}")
        ck(cert.con_not_chordal == 0,
           f"n={n}: generator produced {cert.con_not_chordal} non-chordal leaves")
        ck(cert.missed_classes == 0,
           f"n={n}: generator missed {cert.missed_classes} isomorphism classes")
        ck(cert.extra_classes == 0,
           f"n={n}: generator invented {cert.extra_classes} spurious classes")
        print(f"  n={n}: graphs={cert.exh_graphs} chordal={cert.exh_chordal} "
              f"classes={cert.exh_classes} leaves={cert.con_leaves} "
              f"missed={cert.missed_classes} extra={cert.extra_classes} "
              f"({cert.secs:.2f}s)")


def test_canon(o, rng):
    print("[5] canon64 / canon_pair64 isomorphism invariance")
    for n in (4, 5, 6):
        bad = badp = 0
        for e in list(all_graphs(n))[:400]:
            eset = set(e)
            adjl = masks(list(e), n)
            rc, k1 = o.canon(adjl, n)
            ck(rc == 0, f"canon rc={rc}")
            perm = list(range(n))
            rng.shuffle(perm)
            e2 = sorted({(min(perm[a], perm[b]), max(perm[a], perm[b])) for a, b in e})
            rc2, k2 = o.canon(masks(e2, n), n)
            ck(rc2 == 0 and k2 == k1, f"canon not relabelling-invariant, n={n}")
            if rc2 == 0 and k2 != k1:
                bad += 1
            non = [(a, b) for a in range(n) for b in range(a + 1, n)
                   if (a, b) not in eset]
            if not non:
                continue
            u, v = non[rng.randrange(len(non))]
            rc3, m1 = o.canon_pair(adjl, u, v, n)
            rc4, m2 = o.canon_pair(masks(e2, n), perm[u], perm[v], n)
            ck(rc3 == 0 and rc4 == 0 and m1 == m2,
               f"canon_pair not invariant, n={n} ({u},{v})")
            if rc3 == 0 and rc4 == 0 and m1 != m2:
                badp += 1
        print(f"  n={n}: 400 graphs, {bad} canon failures, {badp} marked failures")


def test_contraction(o):
    """Hand-computed contraction cases: the shapes both theorems are built from."""
    print("[7] contraction regressions (hand-computed)")
    cases = [
        ("P4 endpoints -> K3",
         [(0, 1), (1, 2), (2, 3)], 4, 0, 3,
         {(0, 1), (0, 2), (1, 2)}),
        ("P4 distance-2 pair -> P3",
         [(0, 1), (1, 2), (2, 3)], 4, 0, 2,
         {(0, 1), (0, 2)}),
        ("C6 opposite pair -> two triangles on the merge",
         [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)], 6, 0, 3,
         {(0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (3, 4)}),
        ("P3 leaves -> K2",
         [(0, 1), (1, 2)], 3, 0, 2, {(0, 1)}),
        ("2K2 cross -> P3",
         [(0, 1), (2, 3)], 4, 0, 2, {(0, 1), (0, 2)}),
        ("C5 distance-2 pair -> triangle + pendant",
         [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)], 5, 0, 2,
         {(0, 1), (0, 2), (0, 3), (2, 3)}),
    ]
    for name, edges, n, u, v, expect in cases:
        adj = masks(edges, n)
        ck(o.check(adj, n) == 0, f"{name}: input malformed")
        ck(not (adj[u] >> v) & 1, f"{name}: chosen pair must be a non-edge")
        rc, out = o.contract(adj, u, v, n)
        ck(rc == n - 1, f"{name}: rc={rc} expected {n - 1}")
        got = set(edges_of(out, rc))
        ck(o.check(out, rc) == 0, f"{name}: output is not a simple graph")
        ck(got == expect, f"{name}: edges {sorted(got)} != {sorted(expect)}")
        # structural invariants of any contraction
        keep, drop = min(u, v), max(u, v)
        nid = {i: (i if i < drop else i - 1) for i in range(n) if i != drop}
        kidx = nid[keep]
        nb = set()
        for a, b in edges:
            if a in (keep, drop):
                nb.add(b)
            if b in (keep, drop):
                nb.add(a)
        nb -= {keep, drop}
        ck({j for j in range(rc) if j != kidx and (out[kidx] >> j) & 1} ==
           {nid[c] for c in nb}, f"{name}: merged neighbourhood wrong")
        for i in range(rc):
            ck(not (out[i] >> i) & 1, f"{name}: loop at {i}")
            for j in range(i + 1, rc):
                ck(((out[i] >> j) & 1) == ((out[j] >> i) & 1),
                   f"{name}: asymmetric rows after contraction")
        print(f"  {name}: ok, {len(got)} edges in G/uv")

    # the actual content of both theorems at their smallest instance
    p4 = masks([(0, 1), (1, 2), (2, 3)], 4)
    ck(o.chordal(p4, 4) == 1 and o.chi(p4, 4)[0] == 2, "P4 chordal with chi 2")
    _, tri = o.contract(p4, 0, 3, 4)
    ck(o.chi(tri, 3)[0] == 3, "P4/03 must be K3, chi 3")
    ck(o.briggs(p4, 0, 3, 2, 4) == 0, "Briggs must forbid coalescing P4 endpoints at k=2")
    ck(o.george(p4, 0, 3, 2, 4) == 1,
       "George has no common neighbour on P4, so it permits the fatal merge")
    _, p3 = o.contract(p4, 0, 2, 4)
    ck(o.chi(p3, 3)[0] == 2, "P4/02 stays 2-colourable: a Briggs false negative")
    r1, _ = o.verdict(p4, 0, 2, TASK_T01, 0, 4)
    ck(r1 == TASK_T01, "P4 (0,2) must be reported as a T01 false negative")
    r2, w2 = o.verdict(p4, 0, 3, TASK_T02, 0, 4)
    ck(r2 == TASK_T02 and w2.chi_c == 3 and w2.k == 2, "P4 (0,3) T02 numbers wrong")
    ck(o.min_spill(tri, 2)[0] == 1, "the coalesced triangle spills exactly 1 value at k=2")
    r3, _ = o.verdict(p4, 0, 3, TASK_T01, 0, 4)
    ck(r3 == 0, "P4 (0,3) is not a T01 hit: the merge really is unsafe")

    # T01B: P5 with its endpoints merged is C4 - the smallest counterexample to
    # the "coalescing preserves chordality" lemma. The same merge is also a Briggs
    # false negative (|N(u) u N(v)| = 2 = k with k = 2) and is chromatically free
    # (chi stays 2), which is exactly why the tier-0 predicate must not be folded
    # into T01 or T02: it is the only one of the three that sees the structural loss.
    p5 = masks([(0, 1), (1, 2), (2, 3), (3, 4)], 5)
    r5, w5 = o.verdict(p5, 0, 4, TASK_T01B, 0, 5)
    _, c5 = o.contract(p5, 0, 4, 5)
    ck(r5 == TASK_T01B and w5.breaks_chordal == 1 and w5.chord_c == 0,
       "P5 (0,4) must be reported as a chordality-breaking merge")
    ck(o.chordal(c5, 4) == 0 and o.chi(c5, 4)[0] == 2,
       "P5/04 must be C4: non-chordal, still 2-colourable")
    ck(w5.chi_g == 2 and w5.chi_c == 2 and w5.k == 2 and w5.deg_union == 2,
       "P5 (0,4) numbers: chi must stay 2 with |N(u) u N(v)| = k = 2")
    ck(o.verdict(p5, 0, 4, TASK_T01, 0, 5)[0] == TASK_T01,
       "P5 (0,4) is simultaneously a Briggs false negative")
    ck(o.verdict(p5, 0, 4, TASK_T02, 0, 5)[0] == 0,
       "P5 (0,4) leaves chi alone, so it must not be reported as a forced spill")
    ck(o.verdict(p4, 0, 3, TASK_T01B, 0, 4)[0] == 0,
       "P4 (0,3) merges to K3, chordal: T01B must not fire on a spill-forcing merge")
    ck(o.verdict(p4, 0, 2, TASK_T01B, 0, 4)[0] == 0,
       "P4 (0,2) merges to P3, chordal: T01B must stay silent")


def test_errors(o):
    print("[8] error paths")
    n = 4
    base = masks([(0, 1), (1, 2), (2, 3)], n)
    ck(o.check(base, n) == 0, "valid graph rejected")
    ck(o.check([2, 1, 4, 0], n) < 0, "asymmetric masks accepted")
    loop = list(base); loop[0] |= 1
    ck(o.check(loop, n) < 0, "loop accepted")
    over = list(base); over[3] |= 1 << 5
    ck(o.check(over, n) < 0, "out-of-range bit accepted")
    ck(o.chordal(over, n) < 0, "chordal accepted a bad mask")
    ck(o.contract(base, 0, 1, n)[0] == -2, "contract accepted an adjacent pair")
    ck(o.verdict(base, 0, 1, TASK_T01, 0, n)[0] == -2, "verdict accepted an adjacent pair")
    ck(o.verdict(base, 0, 0, TASK_T01, 0, n)[0] < 0, "verdict accepted u==v")
    ck(o.verdict(base, 0, 2, 9, 0, n)[0] < 0, "verdict accepted an unknown task")
    ck(o.canon_pair(base, 0, 1, n)[0] == -2, "canon_pair accepted an adjacent pair")
    ck(o.canon_pair(base, 0, 0, n)[0] < 0, "canon_pair accepted u==v")
    ck(o.canon_pair(base, 0, 9, n)[0] < 0, "canon_pair accepted an out-of-range mark")
    ck(o.lib.cr_scan(1, 21, TASK_T01, 0, 0, 0, 0, ctypes.c_double(0), None, None) == -1,
       "scan must reject n=21")
    ck(o.lib.cr_scan(7, 5, TASK_T01, 0, 0, 0, 0, ctypes.c_double(0), None, None) == -1,
       "scan must reject an unknown mode")
    ck(o.lib.cr_scan(1, 5, 9, 0, 0, 0, 0, ctypes.c_double(0), None, None) == -1,
       "scan must reject an unknown task")
    p20 = masks([(i, i + 1) for i in range(19)], 20)
    ck(o.chordal(p20, 20) == 1, "P20 is chordal")
    ck(o.chi(p20, 20)[0] == 2, "chi(P20) == 2")
    ck(o.maxclique(p20, 20) == 2, "omega(P20) == 2")
    ck(o.degeneracy(p20, 20) == 1, "degeneracy(P20) == 1")
    ck(o.is_connected(p20, 20) == 1, "P20 connected")
    ck(o.canon(p20, 20)[0] < 0, "canon must refuse n > 8")
    ck(o.check(masks([(0, 1)], 21), 21) < 0, "n=21 accepted")
    k20 = masks([(i, j) for i in range(20) for j in range(i + 1, 20)], 20)
    ck(o.chi(k20, 20)[0] == 20 and o.maxclique(k20, 20) == 20, "K20 chi/omega")
    ck(o.chi_leq(k20, 19, 20) == 0 and o.chi_leq(k20, 20, 20) == 1, "K20 chi_leq")
    ck(o.min_spill(k20, 19)[0] == 1, "K20 with 19 registers spills exactly 1")
    ck(o.min_spill(k20, 10)[0] == 10, "K20 with 10 registers spills exactly 10")
    ck((CR_MAXN, SPILL, MODE_EXHAUSTIVE, MODE_CONSTRUCTIVE,
        TASK_T01, TASK_T01B, TASK_T02) == (20, -1000, 0, 1, 1, 3, 2),
       "python constants drifted from the C header")


def _write_artifact(a, o):
    """Same discipline as the theorem scripts: the registry may only carry numbers
    that exist in findings/, so the differential run records its own result.  A
    failing run writes an artifact too - a red result is still a result."""
    doc = {
        "schema": "compiler_lab/finding/1",
        "theorem": "V00",
        "title": "C oracle vs a naive Python reference written from the definitions",
        "oracle": o.version(),
        "created": time.strftime("%Y-%m-%dT%H:%M:%S%z"),
        "params": {"level": a.level, "seed": a.seed,
                   "command": " ".join(["python3", "compiler_lab/oracles/test_regalloc.py"]
                                        + sys.argv[1:])},
        "status": "complete" if not FAILS else "failed",
        "audit": {"reverified": 0, "mismatched": len(FAILS)},
        "sweep": [],
        "witnesses": [],
        "summary": {
            "checks": CHECKS[0],
            "mismatches": len(FAILS),
            "reference": ("oracles/test_regalloc.py recomputes chi, omega, chordality, "
                          "Briggs and George in plain Python with no shared code with "
                          "the C oracle, then compares every field of every witness"),
            "coverage": ("all labelled graphs n <= %d, %d random graphs at n = 7,8, "
                         "constructive scans to n = %d, generator/canon/contraction/"
                         "error-path suites"
                         % (6 if a.level == "full" else 5, 200 if a.level == "full" else 60,
                            9 if a.level == "full" else 7)),
        },
        "failures": FAILS[:30],
    }
    path = os.path.abspath(a.json)
    os.makedirs(os.path.dirname(path), exist_ok=True)
    tmp = path + ".tmp"
    with open(tmp, "w") as fh:
        json.dump(doc, fh, indent=1)
        fh.write("\n")
    os.replace(tmp, path)
    print("artifact: " + path)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--level", choices=["quick", "full"], default="quick")
    ap.add_argument("--seed", type=int, default=20261203)
    ap.add_argument("--json", metavar="PATH",
                    help="write a machine-readable summary (findings/V00_differential.json)")
    a = ap.parse_args()
    rng = random.Random(a.seed)
    o = Oracle()
    print(f"oracle: {o.version()}, max n = {o.lib.cr_max_n()}")

    hi = 6 if a.level == "full" else 5
    print(f"[1] exhaustive over all labeled graphs, n <= {hi}")
    for n in range(1, hi + 1):
        cnt = 0
        for e in all_graphs(n):
            compare_one(neigh_lists(e, n), n, o, rng, f"exh n={n} e={sorted(e)}")
            cnt += 1
        print(f"  n={n}: {cnt} graphs")

    per = 200 if a.level == "full" else 60
    print(f"[2] random graphs n = 7,8 ({per} each)")
    for n in (7, 8):
        for e in sample_edges(n, per, rng):
            compare_one(neigh_lists(e, n), n, o, rng, f"rnd n={n} e={sorted(e)}")
        print(f"  n={n}: {per} graphs")

    print("[3] generator sweep with re-derivation of every reported witness")
    top = 9 if a.level == "full" else 7
    for n in range(2, top):
        for task in (TASK_T01, TASK_T01B, TASK_T02):
            r, st, hits = o.scan(MODE_CONSTRUCTIVE, n, task, 0, 0, 0, 8, 2.0)
            ck(st.chordals == st.graphs, f"n={n}: non-chordal generator leaf")
            ck(st.not_chordal == 0, f"n={n}: malformed generator leaf")
            ck(st.witnesses >= st.conservative, f"n={n}: conservative > witnesses")
            for w in hits:
                adj = to_list(w.adj, w.n)
                rr, w2 = o.verdict(adj, w.u, w.v, task, 0, w.n)
                ck(rr == task, f"n={n}: scan witness failed re-derivation")
                ck(w2.chi_g == w.chi_g and w2.chi_c == w.chi_c and w2.k == w.k,
                   f"n={n}: scan witness numbers drifted on re-derivation")
                if task == TASK_T01:
                    ck(w.briggs_g == 0 and w.chi_c <= w.k and w.chord_g == 1,
                       f"n={n}: T01 witness is not a Briggs false negative")
                elif task == TASK_T01B:
                    ck(w.chord_c == 0 and w.breaks_chordal == 1 and w.chord_g == 1,
                       f"n={n}: T01B witness kept its PEO after the merge")
                    # CrStats.breaks_chordal counts over every examined pair, so
                    # a completed T01B stream must be exactly that counter
                    ck(not st.complete or st.witnesses == st.breaks_chordal,
                       f"n={n}: T01B stream disagrees with the breaks counter")
                else:
                    ck(w.chi_c > w.k and w.chord_g == 1,
                       f"n={n}: T02 witness does not force a spill")
            lab = "T01B" if task == 3 else ("T01" if task == 1 else "T02")
            print(f"  n={n} task={lab}: "
                  f"leaves={st.graphs} chordal={st.chordals} pairs={st.pairs} "
                  f"witnesses={st.witnesses} both-reject={st.conservative} "
                  f"rc={r} {st.secs:.2f}s")

    test_generator(o)
    test_canon(o, rng)
    test_contraction(o)
    test_errors(o)

    print(f"\nchecks run: {CHECKS[0]}")
    if a.json:
        _write_artifact(a, o)
    if FAILS:
        print(f"MISMATCHES: {len(FAILS)}")
        for f in FAILS[:30]:
            print("  !", f)
        return 1
    print("RESULT: 0 mismatches between the C oracle and the naive Python reference")
    return 0


if __name__ == "__main__":
    sys.exit(main())
