#!/usr/bin/env python3
"""C02: which coalescing criterion is actually stronger than which?

The README used to assert, in one line, that "Briggs is stronger (fewer merges):
|N(u) union N(v)| < k implies each common neighbour has degree < k, so
Briggs-accept => George-accept".  That sentence is false, and the smallest
refutation is three vertices:

    P3 = 1-0-2,  u,v = 1,2,  k = 2
    |N(u) union N(v)| = |{0}| = 1 < k      -> the shipped cr_briggs_ok ACCEPTS
    deg(0) = 2 >= k                        -> cr_george_ok REFUSES

The confusion is historical as well as mathematical.  Briggs et al.'s published
rule does not count neighbours, it counts neighbours of *significant* degree
(degree >= K); the size test |N(u) union N(v)| < k is a stricter shortcut that
this lab happens to ship under the name "briggs".  This artifact separates the
three questions that were being conflated:

  1. Inclusion.  Is the shipped size rule inside the published one?  Yes, and
     provably: fewer than k vertices in the union means fewer than k significant
     ones, and contraction only lowers a common neighbour's degree, so
     size <= simplified <= full.  The audit columns size_bless_simpl_refuse and
     size_bless_full_refuse must both be zero, and the script looks for the
     boundary examples that make each containment proper.
  2. Comparability with George.  Neither direction holds; the audit prints a
     witness for each and the counts on both sides grow with n.
  3. Soundness against spill-forcing merges (T02).  The size rule is sound by
     Lemma 1, so its blessed count is zero as a theorem and the sweep confirms
     it.  The published Briggs variants also bless zero such merges in every
     exhaustively swept size.  George blesses many - and the P_{2m} family below
     shows this is unbounded rather than an artefact of the range: for every
     even n >= 4 the path P_n is a tree with chi = 2, its endpoints have no
     common neighbour (so George accepts vacuously), and merging them produces
     the odd cycle C_{n-1} with chi = 3.

Inputs are the self-describing `n=...` lines written by oracles/criteria_audit.c
into a log directory, plus the published T01/T02 exhaustive artifacts, so no
number that a sweep already produced gets retyped here.

Usage:
  python3 theorems/c02_criteria_audit.py --logs logs \
      --json findings/C02_criteria_audit.json
"""

from __future__ import annotations

import glob
import itertools
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
LAB = os.path.dirname(HERE)
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(LAB, "oracles"))

import lablib  # noqa: E402

KV = re.compile(r'(\w+)=("[^"]*"|\S+)')

# every counter the audit prints, so a renamed column shows up as a missing key
# rather than silently as a zero
NAT = ("graphs", "chordal", "pairs", "hits_size", "hits_simplified", "hits_full",
       "tier2_size_and_george", "size_bless_george_refuse",
       "george_bless_size_refuse", "simpl_bless_george_refuse",
       "full_bless_george_refuse", "george_bless_full_refuse",
       "size_bless_simpl_refuse", "size_bless_full_refuse",
       "simpl_bless_full_refuse", "george_pre_vs_post_differs",
       "t02_forced", "t02_blessed_size",
       "t02_blessed_simplified", "t02_blessed_full", "t02_blessed_george",
       "tier2_blessed_simplified", "tier2_blessed_full", "tier2_blessed_neither",
       "published_briggs_derivation_check",
       "predicate_mismatch", "chi_calls")

# a nonzero value here refutes a proof, not a guess
INVARIANTS = ("size_bless_simpl_refuse", "size_bless_full_refuse",
              "simpl_bless_full_refuse", "published_briggs_derivation_check",
              "predicate_mismatch", "t02_blessed_size")
# expected-spill-safe inside the swept range, but by observation rather than the
# one-line Lemma 1 argument
BRIGGS_T02_SAFE = ("t02_blessed_simplified", "t02_blessed_full")


def graphs_at(n):
    return 1 << (n * (n - 1) // 2)


def pc(m):
    return bin(m).count("1")


# --------------------------------------------------------------- log parsing

def parse(paths):
    """Collect `n=...` and `witness ...` lines.  Shard lines of one size are
    keyed by (part, oracle) so a size logged twice is not added twice."""
    slots, rows, witness = {}, [], []
    for path in paths:
        try:
            lines = open(path, errors="replace").read().splitlines()
        except OSError:
            continue
        for line in lines:
            line = line.strip()
            if line.startswith("witness "):
                d = dict(KV.findall(line[len("witness "):]))
                if d.get("adj"):
                    witness.append(d)
                continue
            if not line.startswith("n="):
                continue
            d = dict(KV.findall(line))
            slots.setdefault(int(d["n"]), {})[(d.get("part") or "0/1",
                                               d.get("oracle") or "")] = d
    for n in sorted(slots):
        rec = {k: 0 for k in NAT}
        shards = list(slots[n].values())
        for d in shards:
            missing = [k for k in NAT if k not in d]
            if missing:
                print("  ! n=%d line lacks %s" % (n, ",".join(missing)))
            for k in NAT:
                rec[k] += int(d.get(k) or 0)
        rows.append({"n": n, "shards": len(shards),
                     "complete": sum(1 for d in shards if d.get("complete") == "1"),
                     **rec})
    return rows, witness


def decode(adj_str):
    m = [int(x, 16) for x in adj_str.split(",")]
    n = len(m)
    return n, m, [(i, j) for i in range(n) for j in range(i + 1, n) if (m[i] >> j) & 1]


def edge_str(adj, n):
    return lablib.fmt_edges([(i, j) for i in range(n) for j in range(i + 1, n)
                             if (adj[i] >> j) & 1])


# ------------------------------------------------------------- re-derivation

def sig(adj, n, u, v, k, after):
    """Briggs et al.'s published rule, re-implemented from the statement George &
    Appel quote (TOPLAS 1996): the coalesced node must have fewer than K
    neighbours of significant degree, significant meaning degree >= K.  `after`
    scores those degrees in G/uv instead of G."""
    nb = adj[u] | adj[v]
    com = adj[u] & adj[v]
    cnt = 0
    for w in range(n):
        if w in (u, v) or not (nb >> w) & 1:
            continue
        d = pc(adj[w])
        if after and (com >> w) & 1:
            d -= 1              # a common neighbour loses one edge to the merge
        if d >= k:
            cnt += 1
    return cnt < k


def record(o, adj, n, u, v, k):
    """Everything a reader needs to re-check one claim, all of it re-derived
    here from the adjacency rather than copied out of a log."""
    r, G = o.contract(adj, u, v, n)
    return {"n": n, "u": u, "v": v, "k": k,
            "edges": edge_str(adj, n), "edge_count": sum(pc(a) for a in adj) // 2,
            "adj": [int(x) for x in adj],
            "chordal_g": o.chordal(adj, n),
            "chi_g": o.chi(adj, n)[0],
            "chi_guv": o.chi(G, r)[0] if r > 0 else None,
            "chordal_guv": o.chordal(G, r) if r > 0 else None,
            "deg_union": o.deg_union(adj, u, v, n),
            "common_neighbours": pc(adj[u] & adj[v]),
            "max_common_deg": max([pc(adj[w]) for w in range(n)
                                   if (adj[u] & adj[v]) >> w & 1] or [0]),
            "briggs_size": bool(o.briggs(adj, u, v, k, n)),
            "briggs_simplified": sig(adj=adj, n=n, u=u, v=v, k=k, after=False),
            "briggs_full": sig(adj=adj, n=n, u=u, v=v, k=k, after=True),
            "george": bool(o.george(adj, u, v, k, n))}


def certify(o, wlines):
    """Re-derive each printed witness and check the audit's claimed direction.
    Each entry is a list of (field, expected) so a witness that makes a four-way
    claim - tier2_blessed_by_published_briggs does - is checked completely
    rather than on two of its four legs."""
    expect = {
        "size_blesses_george_refuses": [("briggs_size", True), ("george", False)],
        "george_blesses_size_refuses": [("george", True), ("briggs_size", False)],
        "simplified_briggs_blesses_george_refuses": [("briggs_simplified", True),
                                                     ("george", False)],
        "full_briggs_blesses_george_refuses": [("briggs_full", True), ("george", False)],
        "george_blesses_full_briggs_refuses": [("george", True), ("briggs_full", False)],
        "free_merge_refused_by_full_briggs": [("briggs_full", False)],
        # the four-way one: both shipped criteria refuse, both published forms
        # accept, and the merge is genuinely free at that budget
        "tier2_blessed_by_published_briggs": [
            ("briggs_size", False), ("george", False),
            ("briggs_simplified", True), ("briggs_full", True)],
    }
    seen, out, bad = set(), [], []
    for w in wlines:
        kind = w.get("kind")
        if kind in seen:
            continue
        n, adj, _ = decode(w["adj"])
        rec = record(o, adj, n, int(w["u"]), int(w["v"]), int(w["k"]))
        rec["kind"] = kind
        seen.add(kind)
        for field, want in expect.get(kind, []):
            if rec[field] is not want:
                bad.append({"kind": kind, "field": field,
                            "expected": want, "derived": rec[field]})
        if int(w.get("deg_union", rec["deg_union"])) != rec["deg_union"]:
            bad.append({"kind": kind, "field": "deg_union",
                        "printed": w.get("deg_union"), "derived": rec["deg_union"]})
        out.append(rec)
    return out, bad


# ------------------------------------------------------- searches for edges

def boundary_examples(o, max_n=6):
    """Put every pairwise direction between the four criteria to the test, on
    chordal graphs only, at the T01 budget k = max(chi(G), chi(G/uv)).

    Each probe has an expected verdict.  `impossible` probes refute a claimed
    containment if anything is found for them; `strictness` probes are the
    witnesses that make a containment proper, and a containment whose
    strictness probe comes back empty is an untested guess; `incomparable`
    probes just record that both criteria have something the other lacks.
    """
    probes = {
        # claimed containments: these must stay empty
        "size_accepts_simplified_refuses": ("briggs_size", "briggs_simplified", "impossible"),
        "size_accepts_full_refuses": ("briggs_size", "briggs_full", "impossible"),
        "simplified_accepts_full_refuses": ("briggs_simplified", "briggs_full", "impossible"),
        # the same containments from the other side: these make them proper
        "simplified_accepts_size_refuses": ("briggs_simplified", "briggs_size", "strictness"),
        "full_accepts_simplified_refuses": ("briggs_full", "briggs_simplified", "strictness"),
        "full_accepts_size_refuses": ("briggs_full", "briggs_size", "strictness"),
        # George against each Briggs form: neither direction can be empty if the
        # README's implication really failed as claimed
        "size_accepts_george_refuses": ("briggs_size", "george", "incomparable"),
        "george_accepts_size_refuses": ("george", "briggs_size", "incomparable"),
        "simplified_accepts_george_refuses": ("briggs_simplified", "george", "incomparable"),
        "george_accepts_simplified_refuses": ("george", "briggs_simplified", "incomparable"),
        "full_accepts_george_refuses": ("briggs_full", "george", "incomparable"),
        "george_accepts_full_refuses": ("george", "briggs_full", "incomparable"),
    }

    def acc(name, adj, n, u, v, k):
        if name == "briggs_size":
            return bool(o.briggs(adj, u, v, k, n))
        if name == "george":
            return bool(o.george(adj, u, v, k, n))
        return sig(adj, n, u, v, k, after=(name == "briggs_full"))

    found, need = {}, sum(1 for _, _, w in probes.values() if w != "impossible")
    for n in range(2, max_n + 1):
        for code in range(graphs_at(n)):
            adj = [0] * n
            b = 0
            for i in range(n):
                for j in range(i + 1, n):
                    if (code >> b) & 1:
                        adj[i] |= 1 << j
                        adj[j] |= 1 << i
                    b += 1
            if o.chordal(adj, n) != 1:
                continue
            kg = o.chi(adj, n)[0]
            for u, v in itertools.combinations(range(n), 2):
                if (adj[u] >> v) & 1:
                    continue
                r, G = o.contract(adj, u, v, n)
                k = max(kg, o.chi(G, r)[0])
                vals = {}
                for name in ("briggs_size", "briggs_simplified", "briggs_full", "george"):
                    if name not in vals:
                        vals[name] = acc(name, adj, n, u, v, k)
                for pname, (wide, narrow, why) in probes.items():
                    if pname in found:
                        continue
                    if vals[wide] and not vals[narrow]:
                        found[pname] = record(o, adj, n, u, v, k)
            if len(found) == need:
                return found, probes
    return found, probes


def george_spill_witness(o, max_n=6):
    """Smallest chordal graph, at its own budget k = chi(G), where George blesses
    a merge that forces a spill."""
    for n in range(2, max_n + 1):
        for code in range(graphs_at(n)):
            adj = [0] * n
            b = 0
            for i in range(n):
                for j in range(i + 1, n):
                    if (code >> b) & 1:
                        adj[i] |= 1 << j
                        adj[j] |= 1 << i
                    b += 1
            if o.chordal(adj, n) != 1:
                continue
            k = o.chi(adj, n)[0]
            if k < 2:
                continue
            for u, v in itertools.combinations(range(n), 2):
                if (adj[u] >> v) & 1:
                    continue
                r, G = o.contract(adj, u, v, n)
                if o.chi(G, r)[0] <= k:
                    continue
                if not o.george(adj, u, v, k, n):
                    continue
                rec = record(o, adj, n, u, v, k)
                rec["spill_forcing"] = rec["chi_guv"] > k
                return rec
    return None


def path_family(o, nmax):
    """P_{2m} endpoint merges: the unbounded direction for George."""
    out = []
    for n in range(4, nmax + 1, 2):
        adj = [0] * n
        for i in range(n - 1):
            adj[i] |= 1 << (i + 1)
            adj[i + 1] |= 1 << i
        k = o.chi(adj, n)[0]
        rec = record(o, adj, n, 0, n - 1, k)
        rec["graph"], rec["merged_into"] = "P%d" % n, "C%d" % (n - 1)
        out.append(rec)
    return out


def contiguous(rows):
    have = {r["n"] for r in rows}
    n = 0
    while n + 1 in have:
        n += 1
    return n


# -------------------------------------------------------------------- main

def main(argv):
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("--logs", default=os.path.join(LAB, "logs"))
    ap.add_argument("--json", default=os.path.join(lablib.FINDINGS,
                                                   "C02_criteria_audit.json"))
    ap.add_argument("--family-max-n", type=int, default=20)
    ap.add_argument("--search-max-n", type=int, default=6)
    args = ap.parse_args(argv[1:])

    from regalloc import Oracle                      # noqa: E402
    o = Oracle()

    paths = sorted(glob.glob(os.path.join(args.logs, "criteria_audit*.log")))
    rows, wlines = parse(paths)
    if not rows:
        print("no criteria_audit lines in %s" % args.logs)
        return 1
    print("parsed %d log file(s): sizes %s, %d witness line(s)"
          % (len(paths), [r["n"] for r in rows], len(wlines)))

    swept = [r for r in rows if r["complete"] and r["complete"] == r["shards"]]
    broken = [r["n"] for r in rows if r not in swept]

    # 1. does the audit measure what the published sweeps measured?
    chk = []
    for name in ("T01_exhaustive_n8.json", "T02_exhaustive_n8.json"):
        doc = lablib.load_state(os.path.join(lablib.FINDINGS, name))
        if not doc:
            print("  ! missing %s" % name)
            continue
        pub = {s["n"]: s for s in doc.get("sweep", [])}
        for r in swept:
            s = pub.get(r["n"])
            if not s:
                continue
            pairs = ([("hits_size", "hits"), ("tier2_size_and_george", "tier2_hits"),
                      ("chordal", "chordal"), ("graphs", "graphs")]
                     if name.startswith("T01") else
                     [("t02_forced", "hits"), ("t02_blessed_size", "briggs_blessed_hits"),
                      ("chordal", "chordal")])
            for mine, theirs in pairs:
                if s.get(theirs) is None:
                    continue
                chk.append({"artifact": name, "n": r["n"], "column": theirs,
                            "audit": r[mine], "published": s[theirs],
                            "equal": r[mine] == s[theirs]})
    bad_chk = [c for c in chk if not c["equal"]]

    # 2. do the printed witnesses survive re-derivation?
    wit, wit_bad = certify(o, wlines)

    # 3. are the containments proper, and does every claimed direction hold?
    bounds, probes = boundary_examples(o, args.search_max_n)
    refute_hits = [p for p, (w, z, why) in probes.items()
                   if why == "impossible" and p in bounds]
    missing = [p for p, (w, z, why) in probes.items()
               if why != "impossible" and p not in bounds]
    gspill = george_spill_witness(o, args.search_max_n)
    fam = path_family(o, args.family_max_n)
    fam_bad = [f for f in fam if not (f["k"] == 2 and f["chi_guv"] == 3 and f["george"]
                                      and not f["briggs_size"]
                                      and not f["briggs_simplified"]
                                      and not f["briggs_full"])]

    inv_bad = [r["n"] for r in swept for c in INVARIANTS if r[c]]
    t02_bad = [r["n"] for r in swept for c in BRIGGS_T02_SAFE if r[c]]
    incomparable = ("size_blesses_george_refuses" in {w["kind"] for w in wit}
                    and "george_blesses_size_refuses" in {w["kind"] for w in wit})

    doc = lablib.new_doc("C02", "exhaustive comparison of the coalescing criteria",
                         o.version(),
                         {"logs": [os.path.basename(p) for p in paths],
                          "binary": "oracles/criteria_audit.c",
                          "predicates": {
                              "briggs_size": "shipped cr_briggs_ok: |N(u) u N(v)| < k",
                              "briggs_simplified": "Briggs 1994 as published, degrees in G",
                              "briggs_full": "the same rule, degrees taken in G/uv",
                              "george": "shipped cr_george_ok: no common neighbour of "
                                        "degree >= k"},
                          "budgets": {"criteria rows": "k = max(chi(G), chi(G/uv))",
                                      "t02 rows": "k = chi(G)"}})
    doc["sweep"] = swept
    doc["incomplete_sizes"] = broken
    doc["crosscheck_published"] = {
        "comparisons": len(chk),
        "mismatched": [{"artifact": c["artifact"], "n": c["n"], "column": c["column"],
                        "audit": c["audit"], "published": c["published"]}
                       for c in bad_chk],
        "note": ("the size column must reproduce the T01 sweep and t02_forced the T02 "
                 "sweep: if they do not, the audit evaluates a different predicate and "
                 "none of its comparisons say anything about the published artifacts")}
    doc["invariants"] = {
        "size_bless_simpl_refuse": sum(r["size_bless_simpl_refuse"] for r in swept),
        "size_bless_full_refuse": sum(r["size_bless_full_refuse"] for r in swept),
        "simpl_bless_full_refuse": sum(r["simpl_bless_full_refuse"] for r in swept),
        "published_briggs_derivation_check": sum(
            r["published_briggs_derivation_check"] for r in swept),
        "predicate_mismatch": sum(r["predicate_mismatch"] for r in swept),
        "t02_blessed_size": sum(r["t02_blessed_size"] for r in swept),
        "t02_blessed_simplified": sum(r["t02_blessed_simplified"] for r in swept),
        "t02_blessed_full": sum(r["t02_blessed_full"] for r in swept),
        "violated_sizes": inv_bad,
        "briggs_t02_unsafe_sizes": t02_bad,
    }
    doc["witnesses"] = wit
    doc["witness_certification"] = {"re_derived": len(wit), "contradictions": wit_bad}
    doc["boundary_examples"] = {
        "probes": {p: {"accepts": w, "refuses": z, "expected": why}
                   for p, (w, z, why) in probes.items()},
        "found": bounds,
        "containment_refuted": refute_hits,
        "expected_but_missing": missing,
    }
    # 4. what tier 2 actually means.  The published census defines tier 2 as
    #    "the shipped size rule and George both refuse", which reads like "the
    #    whole conservative family loses this merge".  It does not: the two
    #    published Briggs forms bless most of those pairs.  The direct columns
    #    (tier2_blessed_*) are cross-checked against the older ones, since
    #    simplified/full accept superset-strictly-larger union sets, so
    #    tier2_blessed_x = (x blesses, George refuses) - (x blesses, size blesses)
    #    and size => x collapses that to PG - SG and FG - SG.
    tier2 = {"by_size": [
        {"n": r["n"],
         "tier2_shipped_size_and_george": r["tier2_size_and_george"],
         "blessed_by_published_simplified": r["tier2_blessed_simplified"],
         "blessed_by_published_full": r["tier2_blessed_full"],
         "refused_by_all_four": r["tier2_blessed_neither"],
         "share_blessed_by_full": (round(r["tier2_blessed_full"]
                                         / r["tier2_size_and_george"], 6)
                                   if r["tier2_size_and_george"] else None),
         "derivation_from_older_columns":
             (r["simpl_bless_george_refuse"] - r["size_bless_george_refuse"]
              == r["tier2_blessed_simplified"]
              and r["full_bless_george_refuse"] - r["size_bless_george_refuse"]
              == r["tier2_blessed_full"]
              and r["tier2_size_and_george"] - r["tier2_blessed_full"]
              == r["tier2_blessed_neither"])}
        for r in swept],
        "note": ("tier 2 is a statement about the TWO criteria this lab ships, not "
                 "about the conservative family as published; a reader who wants the "
                 "whole family refusing must use refused_by_all_four")}
    first_all4 = next((x["n"] for x in tier2["by_size"]
                       if x["refused_by_all_four"]), None)
    tier2["first_size_where_all_four_refuse"] = first_all4
    tier2["derivation_holds_all_sizes"] = all(
        x["derivation_from_older_columns"] for x in tier2["by_size"])
    tier2["tier2_blessed_by_published_full_total"] = sum(
        x["blessed_by_published_full"] for x in tier2["by_size"])
    tier2["tier2_refused_by_all_four_total"] = sum(
        x["refused_by_all_four"] for x in tier2["by_size"])
    # cross-check against the ctypes walk: an independent implementation of the
    # same four predicates, enumerating the same graphs in the same order.  If
    # the C audit and the Python walk disagree on a per-size count, one of the
    # two implementations of the published rule is wrong, and neither the
    # containment chain nor the tier-2 correction is established.
    t2 = lablib.load_state(os.path.join(lablib.FINDINGS, "TIER2_smallest.json"))
    if t2:
        agree, diff = [], []
        for row in t2.get("per_size", {}).items():
            n, vals = row
            mine = next((r for r in swept if r["n"] == int(n)), None)
            if not mine:
                continue
            for their, ours in (("tier2_size_and_george", "tier2_size_and_george"),
                                ("tier2_all_four_refuse", "tier2_blessed_neither")):
                same = vals.get(their) == mine[ours]
                (agree if same else diff).append(
                    {"n": n, "column": their, "ctypes_walk": vals.get(their),
                     "c_audit": mine[ours]})
        tier2["ctypes_walk_crosscheck"] = {
            "compared": len(agree) + len(diff), "agreeing": len(agree),
            "differing": diff,
            "smallest_tier2_blessed_by_published": bool(
                t2.get("smallest_tier2_shipped_pair", {})
                .get("simplified_accepts")) and bool(
                t2.get("smallest_tier2_shipped_pair", {}).get("full_accepts")),
            "smallest_all_four_edges": (t2.get("smallest_tier2_all_four") or {}).get("edges"),
        }
        tier2["ctypes_walk_disagreements"] = len(diff)
    else:
        tier2["ctypes_walk_crosscheck"] = {"absent": "TIER2_smallest.json"}
        tier2["ctypes_walk_disagreements"] = None

    doc["tier2_published_briggs"] = tier2

    doc["george_spill_forcing"] = gspill
    doc["family"] = {
        "statement": ("for every even n >= 4, P_n is a tree (chordal) with chi = 2, its "
                      "endpoints are at distance n-1 >= 3 so they share no neighbour and "
                      "George accepts vacuously, and merging them yields C_(n-1), an odd "
                      "cycle with chi = 3: a spill-forcing merge George blesses, at every "
                      "even size, while all three Briggs forms refuse"),
        "rows": fam, "violating": len(fam_bad),
    }
    doc["summary"] = {
        "sizes_swept_complete": [r["n"] for r in swept],
        "max_n_contiguous_agreement": contiguous(swept),
        "crosscheck_comparisons": len(chk),
        "crosscheck_mismatched": len(bad_chk),
        "containment_chain_holds": not inv_bad,
        "chain": "briggs_size <= briggs_simplified <= briggs_full",
        "chain_is_strict": all(k in bounds for k in
                               ("simplified_accepts_size_refuses",
                                "full_accepts_simplified_refuses")),
        "containment_refuted": refute_hits,
        "expected_directions_missing": missing,
        "briggs_blessed_spill_forcing_total": sum(
            r["t02_blessed_size"] + r["t02_blessed_simplified"] + r["t02_blessed_full"]
            for r in swept),
        "george_blessed_spill_forcing_total": sum(r["t02_blessed_george"] for r in swept),
        "george_blessed_spill_forcing_by_size": {r["n"]: r["t02_blessed_george"]
                                                 for r in swept},
        "george_incomparable_with_size": incomparable,
        "george_incomparable_with_published_briggs":
            "george_blesses_full_briggs_refuses" in {w["kind"] for w in wit}
            and "full_briggs_blesses_george_refuses" in {w["kind"] for w in wit},
        "george_blesses_spill_forcing_unbounded": bool(fam) and not fam_bad,
        "george_degree_variants_differ": sum(r["george_pre_vs_post_differs"] for r in swept),
        "tier2_is_not_the_whole_conservative_family": (
            tier2["tier2_blessed_by_published_full_total"],
            tier2["tier2_refused_by_all_four_total"]),
        "tier2_first_size_refused_by_all_four": first_all4,
        "claim_refuted": ("|N(u) u N(v)| < k does not imply every common neighbour has "
                          "degree < k; and the shipped size rule is not the published "
                          "Briggs rule, it is a stricter shortcut carrying the same name"),
        "tier2_claim_refuted": None,   # filled in below, once the n=8 row is named
        "statement": ("the shipped size rule sits inside both published Briggs forms and "
                      "is the only criterion here with a one-line proof that it never "
                      "blesses a spill-forcing merge; George-Appel is incomparable with "
                      "all three and blesses spill-forcing merges at every even size"),
        "documentation_fix": ("the README implication 'Briggs-accept => George-accept' "
                              "is false from n = 3, and 'George cannot bless a bad "
                              "merge in this sample' is false from n = 4"),
    }
    top = max(tier2["by_size"], key=lambda x: x["n"])
    doc["summary"]["tier2_claim_refuted"] = (
        f"tier 2 counts the merges the SHIPPED size rule and George both refuse; it is "
        f"not true that the published conservative family loses them too. At n = {top['n']} "
        f"the published Briggs rule blesses {top['blessed_by_published_full']:,} of the "
        f"{top['tier2_shipped_size_and_george']:,} tier 2 merges "
        f"({100.0 * top['share_blessed_by_full']:.1f}%), and the smallest tier 2 merge "
        f"(P4, n = 4) is blessed by both published forms. All four criteria first refuse "
        f"the same free merge at n = {first_all4}."
    )

    doc["status"] = ("complete" if swept and not inv_bad and not t02_bad and not bad_chk
                     and not fam_bad and not broken and not wit_bad and not refute_hits
                     and not missing and incomparable
                     and tier2["derivation_holds_all_sizes"]
                     and not tier2["ctypes_walk_disagreements"] else "partial")
    lablib.save(args.json, doc)

    for r in swept:
        print("  n=%d graphs=%d hits_size=%d t02_forced=%d t02_blessed_george=%d "
              "size>bigger=%d mismatch=%d" % (r["n"], r["graphs"], r["hits_size"],
                                              r["t02_forced"], r["t02_blessed_george"],
                                              r["size_bless_simpl_refuse"],
                                              r["predicate_mismatch"]))
    print("\nwrote %s\n  status=%s  crosscheck %d/%d equal  witnesses %d (contradictions %d)  "
          "invariants %s  chain strict %s  family bad %d  incomplete %s"
          % (args.json, doc["status"], len(chk) - len(bad_chk), len(chk), len(wit),
             len(wit_bad),
             "hold" if not inv_bad else inv_bad,
             doc["summary"]["chain_is_strict"], len(fam_bad), broken or "none"))
    for name, rec in sorted(bounds.items()):
        print("    %-34s n=%d  %s  u=%d v=%d k=%d"
              % (name, rec["n"], rec["edges"], rec["u"], rec["v"], rec["k"]))
    return 0 if doc["status"] == "complete" else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
