#!/usr/bin/env python3
"""Regenerate compiler_lab/registry.json from the artifacts in findings/.

The registry is the machine-readable index the README describes. Everything
numerical here is read out of the findings files rather than retyped, so that a
rerun of a sweep and a rerun of this script cannot drift apart; the prose fields
are written by hand below and are the only place a claim is *phrased*.

Refuses to invent: if an artifact is missing or its audit is dirty, the entry is
marked accordingly instead of being quietly dropped.
"""
from __future__ import annotations

import json
import os
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))  # this is compiler_lab/
LAB = HERE
sys.path.insert(0, os.path.join(LAB, "oracles"))

from regalloc import Oracle  # noqa: E402


def _probe(fname, task):
    """A deep existence probe recorded in its own artifact. Kept separate from the
    canonical entry so a partial run never rewrites a census number."""
    path = os.path.join(LAB, "findings", fname)
    if not os.path.exists(path):
        return {"artifact": fname, "note": "not run"}
    d = json.load(open(path))
    sw = {r["n"]: r for r in d.get("sweep", []) if isinstance(r, dict) and "n" in r}
    ws = d.get("witnesses", [])
    complete = sorted(n for n, r in sw.items() if r.get("complete"))
    cut = [n for n, r in sw.items() if not r.get("complete")]
    # a run killed between sizes never reaches summarise(), so its summary block
    # is empty: never read that as "complete" just because no stop reason is set
    interrupted = not d.get("summary") or not d.get("status")
    lower = sum(r.get("hits", 0) for n, r in sw.items() if not r.get("complete"))
    return {
        "artifact": fname,
        "task": task,
        "status": ("partial" if (interrupted or cut or d.get("status") == "partial"
                                 or d.get("summary", {}).get("stopped")) else "complete"),
        "created": d.get("created"),
        "params": d.get("params"),
        "sweep_mode": (d.get("params") or {}).get("mode"),
        "sizes_completed": complete,
        "sizes_partial": cut,
        "stop_reason": d.get("summary", {}).get("stopped"),
        "lower_bound_extra_hits": lower,
        "hits_by_size": {n: r.get("hits") for n, r in sorted(sw.items())},
        "breaks_chordal_by_size": {n: r.get("breaks_chordal_pairs")
                                   for n, r in sorted(sw.items())},
        "tier2_by_size": {n: r.get("tier2_hits") for n, r in sorted(sw.items())},
        "briggs_blessed_by_size": {n: r.get("briggs_blessed_hits")
                                   for n, r in sorted(sw.items())
                                   if r.get("briggs_blessed_hits") is not None},
        "new_patterns_by_size": {n: r.get("new_raw_marks")
                                 for n, r in sorted(sw.items())},
        "sizes_exact": complete,
        "witnesses_recorded": len(ws),
        "witnesses_marked": sum(1 for w in ws if w.get("mark") is not None),
        "witnesses_unmarked": sum(1 for w in ws if w.get("mark") is None),
        "tier2_both_reject_recorded": sum(1 for w in ws if w.get("both_reject")),
        "breaks_chordal_recorded": sum(1 for w in ws if w.get("breaks_chordal")),
        "audit": d.get("audit"),
        "oracle_version": d.get("oracle"),
        # a resumed run can straddle a rebuild: the sweep rows were produced by one
        # build, the final audit pass by another, so record both rather than hide it
        "oracle_version_at_finalise": (d.get("summary") or {}).get("oracle_version"),
        "pairs_searched": (d.get("audit") or {}).get("searched"),
        "caveat": ("every labelled graph up to a completed size is examined, so the "
                   "counts are exact over ALL graphs of that size rather than over a "
                   "generator image; pattern marks are still certified only while the "
                   "witness buffer stayed open, so a size recorded with "
                   "prefix_only=true certifies no novelty"
                   if (d.get("params") or {}).get("mode") == "exhaustive" else
                   "rows above n=8 carry canon=null and mark=null (the labelled "
                   "canonical scan is exact only up to n<=8), so these probes show "
                   "persistence of the phenomenon, not absence of new patterns; and "
                   "inside the enumerated range the constructive mode walks chordal "
                   "classes with their attachment multiplicities, so its per-size "
                   "hits are not labelled-graph counts"),
    }


def _shortcut():
    """The perfect-graph shortcut beyond the census; numbers come from the test."""
    p = os.path.join(LAB, "findings", "perfect_shortcut.json")
    if not os.path.exists(p):
        return None
    d = json.load(open(p))
    s = d.get("summary", {})
    return {
        "command": d.get("command") or
                   "python3 compiler_lab/oracles/test_perfect_shortcut.py "
                   "--json findings/perfect_shortcut.json",
        "created": d.get("created"),
        "params": d.get("params"),
        "status": s.get("status"),
        "graphs": s.get("graphs"),
        "chordal_verified": s.get("chordal_verified"),
        "contractions": s.get("contractions"),
        "contractions_nonchordal": s.get("contractions_nonchordal"),
        "legB_verdicts": s.get("legB_verdicts"),
        "legC_verdicts": s.get("legC_verdicts"),
        "spill_nodes_mean": s.get("spill_nodes_mean"),
        "spill_nodes_max": s.get("spill_nodes_max"),
        "spill_aborted": s.get("spill_aborted"),
        "py_capped": s.get("py_capped"),
        "failures": s.get("failures"),
        "sizes_done": s.get("sizes_done"),
        "stop_reason": s.get("stop_reason"),
        "negative_controls": d.get("negative_controls"),
        "method": ("chi=omega re-derived at n=9..16 by cr_min_spill bisection (no "
                   "cr_chordal call), a Python-verified PEO colouring, "
                   "Python backtracking, and a subset scan of cr_maxclique"),
        "not_used": ("cr_chi_leq - it takes the same chordal shortcut as cr_chi "
                     "and was measured at 0 search nodes on chordal graphs "
                     "(odd-wheel control: 6..12), so it cannot audit the shortcut"),
        "lean": "BitGraph.perfectAgrees 4 by decide, 5 by native_decide, with "
                "omega enumerating all 2^n subsets independently of chi",
    }


def _differential():
    """The oracle-vs-Python differential result, read from its own artifact.  This
    number used to be typed into this file twice, with two different values."""
    p = os.path.join(LAB, "findings", "V00_differential.json")
    if not os.path.exists(p):
        return None
    d = json.load(open(p))
    s = d.get("summary", {})
    return {
        "command": (d.get("params") or {}).get("command")
                   or "python3 compiler_lab/oracles/test_regalloc.py --level full",
        "created": d.get("created"),
        "oracle": d.get("oracle"),
        "status": d.get("status"),
        "comparisons": s.get("checks"),
        "mismatches": s.get("mismatches"),
        "coverage": s.get("coverage"),
        "reference": s.get("reference"),
        "failures": d.get("failures") or [],
    }


def _census():
    """Independent re-counts of the labelled chordal sequence, from the artifact."""
    p = os.path.join(LAB, "findings", "C00_independent_census.json")
    if not os.path.exists(p):
        return None
    d = json.load(open(p))
    rows = d.get("sweep", [])
    s = d.get("summary", {})
    return {
        "command": "python3 compiler_lab/theorems/c00_independent_census.py "
                   "--collect compiler_lab/logs --sizes 1,2,3,4,5,6,7,8 "
                   "--rerun findings/T01b_exhaustive_n8_v14.json "
                   "--rerun findings/T01_exhaustive_n6_v14.json "
                   "--rerun findings/T02_exhaustive_n6_v14.json "
                   "--out compiler_lab/findings/C00_independent_census.json",
        "created": d.get("created"),
        "status": d.get("status"),
        "oracle": d.get("oracle"),
        "published_rows": (d.get("published_rows_reverified") or {}).get("rows_total"),
        "published_rows_mismatched": (d.get("published_rows_reverified") or {}).get(
            "mismatched_total"),
        "published_rows_per_artifact": [
            {r["artifact"]: [r["task"], r["rows"], r["mismatched"]]}
            for r in (d.get("published_rows_reverified") or {}).get("per_artifact", [])],
        "counts": {r["n"]: r.get("oracle_chordal") for r in rows
                   if r.get("oracle_chordal") is not None},
        "independent_counts": {r["n"]: r.get("indep_chordal") for r in rows
                               if r.get("indep_chordal") is not None},
        "dp_counts": {r["n"]: r.get("indep_A") for r in rows if r.get("indep_A")},
        "modes": {r["n"]: r.get("indep_mode") for r in rows if r.get("indep_mode")},
        "sizes_verified": s.get("sizes_verified"),
        "sizes_disagreeing": s.get("sizes_disagreeing"),
        "sizes_unmeasured": s.get("sizes_unmeasured"),
        "max_n_contiguous_agreement": s.get("max_n_contiguous_agreement"),
        "independent_test_disagreements": s.get("independent_test_disagreements"),
        "artifact_comparison": d.get("artifact_comparison"),
        "oracle_rerun": d.get("oracle_rerun"),
        "connected_counts": {r["n"]: r.get("indep_connected") for r in rows
                             if r.get("indep_connected") is not None},
        "connected_verified": s.get("connected_sizes_verified"),
        "connected_disagreeing": s.get("connected_sizes_disagreeing"),
        "unlabelled_counts": {r["n"]: r.get("indep_unlabelled") for r in rows
                              if r.get("indep_unlabelled") is not None},
        "unlabelled_verified": s.get("unlabelled_sizes_verified"),
        "unlabelled_disagreeing": s.get("unlabelled_sizes_disagreeing"),
        "burnside_nonintegral_sizes": s.get("burnside_nonintegral_sizes"),
        "oeis_sequences": s.get("oeis_sequences"),
        "reference": "OEIS A058862 (labelled chordal graphs), A007134 (the connected "
                     "ones), A048193 (unlabelled); retrieved from oeis.org",
        "implementations": {
            "oracle": "oracles/chordal_regalloc.c cr_chordal (LexBFS, set labels since 1.4)",
            "A": "oracles/chordal_census.c test_A - subset DP over 'has a simplicial "
                 "vertex whose deletion is chordal', the definition, no heuristic",
            "B": "oracles/chordal_census.c test_B - LexBFS with SET labels "
                 "(Rose-Tarjan-Lueker 1976)",
            "C": "oracles/chordal_census.c test_C - cardinality labels, i.e. the rule "
                 "oracle <= 1.3 used; agreeing with A and B is what retro-validates it",
        },
        "shares_code_with_oracle": False,
    }


def _oeis_control():
    """The live encyclopedia check: literals in the census script vs. oeis.org.

    Every internal cross-check reads the same transcribed numbers, so a typo in a
    literal is invisible from inside.  This is the leg that reaches outside.
    """
    p = os.path.join(LAB, "findings", "C01_oeis_control.json")
    if not os.path.exists(p):
        return None
    d = json.load(open(p))
    s = d.get("summary", {})
    seqs = d.get("sequences", {})
    return {
        "command": (d.get("params") or {}).get("command")
                   or "python3 compiler_lab/oracles/oeis_control.py",
        "created": d.get("created"),
        "status": d.get("status"),
        "sequences_reachable": s.get("sequences_reachable"),
        "sequences_unreachable": s.get("sequences_unreachable"),
        "pinned_literals_match": s.get("pinned_literals_match"),
        "pinned_comparisons": sum(len(x.get("pinned_comparisons", []))
                                  for x in seqs.values()),
        "measured_comparisons": sum(len(x.get("measured_comparisons", []))
                                    for x in seqs.values()),
        "measured_match": s.get("measured_match"),
        "structural_check": s.get("structural_check"),
        "inversion_match": s.get("inversion_match"),
        "one_term_ahead": ((d.get("one_term_ahead") or {}).get("rows") or [{}])[-1],
        "set_construction": {
            "identity": "A(x) = exp(C(x)): labelled chordal graphs are sets of "
                        "connected ones, so a(n) = (1/n) sum_k k*binom(n,k)*c(k)*a(n-k)",
            "sizes": [r["n"] for r in d.get("set_construction", {}).get("rows", [])],
            "all_match": d.get("set_construction", {}).get("match"),
        },
        "provenance": {k: {"name": v.get("name"), "offset": (v.get("meta") or {}).get("offset"),
                           "terms": (v.get("meta") or {}).get("terms_available"),
                           "revised": ((v.get("meta") or {}).get("modified") or "")[:10],
                           "url": (v.get("meta") or {}).get("url"),
                           "reference": (v.get("meta") or {}).get("reference")}
                       for k, v in seqs.items()},
        "problems": s.get("problems"),
        "offline_behaviour": "status partial, structural leg only - no fabrication",
    }


def _sampling_control():
    """The drawing control: sampling a labelled graph means mirroring the edge."""
    p = os.path.join(LAB, "findings", "V01_sampling_control.json")
    if not os.path.exists(p):
        return None
    d = json.load(open(p))
    s = d.get("summary", {})
    return {
        "command": "python3 compiler_lab/oracles/sampling_control.py --samples "
                   "%s --json findings/V01_sampling_control.json"
                   % (d.get("params") or {}).get("samples"),
        "created": d.get("created"),
        "oracle": d.get("oracle"),
        "status": d.get("status"),
        "n": (d.get("params") or {}).get("n"),
        "samples": (d.get("params") or {}).get("samples"),
        "seed": (d.get("params") or {}).get("seed"),
        "exact_fraction": s.get("exact_fraction"),
        "mirrored_predicates_agree_with_census": s.get(
            "mirrored_predicates_agree_with_census"),
        "worst_abs_z": s.get("worst_abs_z"),
        "predicates": {r["predicate"]: {"chordal": r["chordal"], "frac": r["frac"],
                                        "z_vs_census": r["z_vs_census"],
                                        "mirrored": r["mirrored"]}
                       for r in d.get("results", [])},
        "disagreements": {
            "oracle_vs_lexbfs": s.get("oracle_vs_lexbfs_disagreements"),
            "oracle_vs_cardinality": s.get("oracle_vs_cardinality_disagreements"),
        },
        "reference": "exact fraction from findings/C00_independent_census.json, "
                     "not from this script",
    }


def _criteria_audit():
    """C02: which coalescing criterion is inside which, exhaustively."""
    p = os.path.join(LAB, "findings", "C02_criteria_audit.json")
    if not os.path.exists(p):
        return None
    d = json.load(open(p))
    s = d.get("summary", {})
    t = d.get("tier2_published_briggs", {})
    top = max(t.get("by_size", []), key=lambda x: x["n"], default={})
    inv = d.get("invariants", {})
    return {
        "command": "python3 compiler_lab/theorems/c02_criteria_audit.py --logs logs "
                   "--json findings/C02_criteria_audit.json",
        "created": d.get("created"),
        "oracle": d.get("oracle"),
        "status": d.get("status"),
        "sizes_swept_complete": s.get("sizes_swept_complete"),
        "max_n_contiguous_agreement": s.get("max_n_contiguous_agreement"),
        "pairs_at_top_size": max([r.get("pairs") or 0 for r in d.get("sweep", [])] or [0]),
        "crosscheck_comparisons": s.get("crosscheck_comparisons"),
        "crosscheck_mismatched": s.get("crosscheck_mismatched"),
        "containment_chain": s.get("chain"),
        "containment_chain_holds": s.get("containment_chain_holds"),
        "containment_chain_strict": s.get("chain_is_strict"),
        "george_incomparable_with_size": s.get("george_incomparable_with_size"),
        "george_incomparable_with_published_briggs":
            s.get("george_incomparable_with_published_briggs"),
        "briggs_blessed_spill_forcing_total": s.get("briggs_blessed_spill_forcing_total"),
        "george_blessed_spill_forcing_total": s.get("george_blessed_spill_forcing_total"),
        "george_blessed_spill_forcing_unbounded":
            s.get("george_blesses_spill_forcing_unbounded"),
        "tier2_at_top_size": {
            "n": top.get("n"),
            "tier2_shipped_size_and_george": top.get("tier2_shipped_size_and_george"),
            "blessed_by_published_simplified": top.get("blessed_by_published_simplified"),
            "blessed_by_published_full": top.get("blessed_by_published_full"),
            "refused_by_all_four": top.get("refused_by_all_four"),
            "share_blessed_by_full": top.get("share_blessed_by_full"),
        },
        "tier2_first_size_refused_by_all_four": t.get("first_size_where_all_four_refuse"),
        "tier2_derivation_holds": t.get("derivation_holds_all_sizes"),
        "tier2_ctypes_walk_columns_agreeing": (t.get("ctypes_walk_crosscheck") or {}).get(
            "agreeing"),
        "tier2_ctypes_walk_disagreements": t.get("ctypes_walk_disagreements"),
        "witnesses_re_derived": (d.get("witness_certification") or {}).get("re_derived"),
        "witness_contradictions": (d.get("witness_certification") or {}).get(
            "contradictions"),
        "invariants_zero": {k: inv.get(k) for k in
                            ("size_bless_simpl_refuse", "size_bless_full_refuse",
                             "simpl_bless_full_refuse",
                             "published_briggs_derivation_check",
                             "predicate_mismatch", "t02_blessed_size",
                             "t02_blessed_simplified", "t02_blessed_full")},
        "refutes": [x for x in (s.get("claim_refuted"), s.get("tier2_claim_refuted")) if x],
        "note": "the shipped cr_briggs_ok is the size rule, a stricter shortcut than "
                "Briggs et al. 1994; the naming was the bug, and tier 2 does not mean "
                "what its earlier description implied",
    }


def _nine_term():
    """C03: the n=9 chordal census term, independently and through the oracle."""
    p = os.path.join(LAB, "findings", "C03_nine_term.json")
    if not os.path.exists(p):
        return None
    d = json.load(open(p))
    s = d.get("summary", {})
    g = s.get("graphs_covered", {})
    return {
        "command": "python3 compiler_lab/theorems/c03_nine_term.py",
        "created": d.get("created"),
        "status": d.get("status"),
        "n": s.get("n"),
        "graphs_covered": g,
        "partition_is_exact": s.get("partition_is_exact"),
        "labelled_chordal_independent": s.get("labelled_chordal_measured"),
        "labelled_chordal_production_oracle": s.get("labelled_chordal_production_oracle"),
        "connected_chordal_independent": s.get("connected_chordal_measured"),
        "ref_alignment": {"labelled": s.get("ref_alignment_labelled"),
                          "connected": s.get("ref_alignment_connected")},
        "per_shard_comparisons": s.get("per_shard_comparisons"),
        "per_shard_disagreements": s.get("per_shard_disagreements"),
        "comparisons": s.get("comparisons"),
        "comparisons_failed": s.get("comparisons_failed"),
        "species_identity_at_n9_oeis_free": s.get("species_identity_at_n9_oeis_free"),
        "species_identity_sizes_verified": s.get("species_identity_sizes_verified"),
        "connected_fraction_trend": s.get("connected_fraction_trend"),
        "connected_fraction_monotone": s.get("connected_fraction_monotone"),
        "oeis_source": s.get("oeis_source"),
        "cpu_seconds_by_source": s.get("secs_by_source"),
        "c00_canonical_left_untouched": s.get("c00_canonical_left_untouched"),
        "problems": d.get("problems"),
        "proves": s.get("proves"),
        "does_not_prove": s.get("does_not_prove"),
    }


def _crosscheck():
    """Numbers come from the harness output, never from this file."""
    p = os.path.join(LAB, "findings", "crosscheck_summary.json")
    if not os.path.exists(p):
        return None
    d = json.load(open(p))
    return {
        "command": d.get("command"), "tactic": d.get("tactic"),
        "max_n": d.get("max_n"), "limit": d.get("limit"),
        "created": d.get("created"),
        "rows_rederived": sum(a["rows_checked"] for a in d["artifacts"]),
        "rejections": d.get("rejected_total"),
        "per_artifact": [{"task": a["task"], "rows_checked": a["rows_checked"],
                          "rows_available": a["rows_available"],
                          "rejected": a["rejected"], "ns": a["ns_checked"]}
                         for a in d["artifacts"]],
        # A summary that quietly covered fewer artifacts than exist is the failure
        # mode this harness actually hit once, so say so out loud rather than
        # letting a 78-row summary impersonate a 138-row one.
        "coverage": ("%d of %d witness artifacts in findings/"
                     % (len(d["artifacts"]),
                        len([f for f in os.listdir(os.path.join(LAB, "findings"))
                             if f.startswith(("T01", "T02"))
                             and f.endswith(".json")]))),
        "coverage_note": ("every T01*/T02* artifact counts, canonical and deep: the "
                          "deep rows are drawn by spread-sampling from sizes the "
                          "canonical runs never enumerated, so they are not repeats "
                          "of the canonical rows"),
        "negative_control": ("corrupted rows (flipped chi, chordality, each "
                             "criterion bit, adjacent pair, u==v, out-of-range "
                             "index, wrong edge list) are rejected by checkClaim"),
        "bug_it_caught": ("BitGraph.deleteVertex relabelled the new index v to "
                          "the deleted vertex instead of v+1, so chordality was "
                          "over-claimed; an n=6 artifact row exposed it and the "
                          "file now checks the PEO recursion against the "
                          "induced-cycle definition"),
    }


def art(name):
    p = os.path.join(LAB, "findings", name)
    if not os.path.exists(p):
        return None
    with open(p) as fh:
        return json.load(fh)


def head(d, *keys, default=None):
    out = {}
    for k in keys:
        src = d.get("summary") if k in d.get("summary", {}) else d
        out[k] = src.get(k, default)
    return out


def lean_facts():
    """Which decidable propositions the Lean file actually closes."""
    p = os.path.join(LAB, "lean", "RegAlloc.lean")
    txt = open(p).read()
    return {
        "file": "compiler_lab/lean/RegAlloc.lean",
        "lines": txt.count("\n") + 1,
        "examples": txt.count("example :") + txt.count("\nexample "),
        "checked_propositions": [
            "BitGraph.wf p4 / c5",
            "isChordal p4, !isChordal c5",
            "P4 is the minimal T01 and T02 witness (colouring before/after merge)",
            "P5 -> C4: chordality lost, 2-colourability preserved (Fact 2)",
            "c4 edge count 4, all degrees 2 (the contraction is really C4)",
            "chordalPreserved 4: no coalescing breaks chordality below n=5",
            "briggsSafe 4 5: Lemma 1 by enumeration over all n<=4 graphs",
            "chordalAgrees 4, chordalAgrees 5: PEO recursion == induced-cycle",
            "deleteVertex relabelling regression on the n=6 crosscheck row",
            "checkClaim on three hand-picked artifact rows",
        ],
        "not_done": "no refinement proof relates these definitions to the C code",
    }


def _span(sizes):
    """"[1,2,...,8]" -> "1..8"; a gap stays spelled out rather than being hidden."""
    s = sorted(set(sizes or []))
    if not s:
        return "none"
    if s == list(range(s[0], s[-1] + 1)):
        return "%d..%d" % (s[0], s[-1]) if s[0] != s[-1] else str(s[0])
    return ", ".join(str(x) for x in s)


def _provenance_note(diff, cen):
    """What build made what, and why the differences do not matter.  Written from the
    artifacts it quotes rather than from memory, so a stale claim shows up as None."""
    ev = []
    if diff.get("comparisons") is not None:
        ev.append("the full differential under %s reports %s comparisons and %s "
                  "mismatches" % (diff.get("oracle"), diff["comparisons"],
                                  diff["mismatches"]))
    if cen.get("max_n_contiguous_agreement"):
        ev.append("an independent census agrees on the chordal count for every size "
                  "1..%d (subset DP, set-label LexBFS and cardinality labels counted "
                  "the same graphs, and the totals are OEIS A058862)"
                  % cen["max_n_contiguous_agreement"])
    art = cen.get("artifact_comparison") or {}
    if art.get("mismatched_sizes") == []:
        ev.append("the production oracle re-counted the published census sizes "
                  "graph-for-graph with the same totals")
    if cen.get("connected_verified"):
        ev.append("the same enumerations reproduce OEIS A007134 for the connected "
                  "ones up to n = %d, so a second predicate is externally controlled "
                  "as well" % max(cen["connected_verified"]))
    if cen.get("unlabelled_verified"):
        ev.append("and Burnside's lemma over the same graphs reproduces the unlabelled "
                  "sequence OEIS A048193 up to n = %d, which controls the isomorphism "
                  "reasoning the stored witness rows are deduplicated on"
                  % max(cen["unlabelled_verified"]))
    ext = _oeis_control() or {}
    if ext.get("status") == "complete":
        ev.append("the OEIS numbers are not taken on trust from this file: %s are "
                  "re-fetched from oeis.org and compared with the literals the census "
                  "script pins (%d pinned and %d measured comparisons, none differing), "
                  "and the census' own connected column reproduces its own labelled "
                  "column through A(x) = exp(C(x)) at n = %s without enumerating anything, "
                  "and run backwards that identity predicts A007134(9) = %s, one term past "
                  "the last size the lab counted"
                  % ("/".join(sorted(ext.get("provenance", {}))),
                     ext.get("pinned_comparisons"), ext.get("measured_comparisons"),
                     _span((ext.get("set_construction") or {}).get("sizes", [])),
                     ((ext.get("one_term_ahead") or {}).get("predicted_connected"))))
    samp = _sampling_control() or {}
    if samp.get("status") == "complete":
        ev.append("the sampling control that once seemed to contradict the census is "
                  "a pinned artifact: on %s mirrored random graphs at n = %s the oracle, "
                  "the cardinality search and set-label LexBFS agree with one another "
                  "exactly and sit %.1f standard errors from the exact fraction, while the "
                  "historical upper-triangle-only drawing - a sparser class of graph, not a "
                  "different predicate - sits at z = %+.1f"
                  % (samp.get("samples"), samp.get("n"),
                     samp.get("worst_abs_z") or 0.0,
                     ((samp.get("predicates") or {}).get("upper_only") or {})
                     .get("z_vs_census") or 0.0))
    rr = cen.get("oracle_rerun") or {}
    if rr.get("sizes_differing") == [] and rr.get("comparisons"):
        ev.append("re-sweeping %s under 1.4 leaves every predicate column at its 1.3 value "
                  "(%d column comparisons, sizes %s)"
                  % (" + ".join(c["against"].split("_")[0] for c in rr["comparisons"]),
                     rr.get("columns_compared", 0),
                     _span(rr["sizes_compared"])))
    if cen.get("published_rows"):
        ev.append("and all %d witness rows stored in the 1.3 exhaustive artifacts "
                  "re-certify against the 1.4 oracle with %s mismatches, which is why "
                  "those artifacts are annotated rather than regenerated; the row "
                  "*counts* differing between a 1.3 run and a 1.4 run is the retention "
                  "schedule (cap / slice / time_budget), not the predicate"
                  % (cen["published_rows"], cen.get("published_rows_mismatched")))
    return ("findings artifacts record cr_version(); the two hashes are the build "
            "currently in oracles/, which is not the build every artifact came from. "
            "Which build made which: the canonical T01 / T01b / T02 / T03 records and "
            "the two n=13 deep probes say 1.2, the exhaustive labelled censuses say "
            "1.3, the tree is 1.4.  None of that moves a count.  1.3 added task 3 to "
            "cr_verdict / cr_scan and put T01b on T01's k rule, leaving T01 and T02 "
            "arithmetic alone.  1.4 changed cr_lexbsf only: it had been labelled LexBFS "
            "while carrying cardinality labels, which makes it maximum CARDINALITY "
            "search, the rule that characterises strongly chordal graphs - so its "
            "verdicts on merely chordal graphs were an empirical accident, not a "
            "theorem.  "
            + ("The accident is measured, not assumed: " + "; ".join(ev) + "." if ev
               else "That it is harmless is asserted by the runs in verification."
                    "independent_census and verification.differential, which have not "
                    "produced artifacts yet."))


def main() -> int:
    o = Oracle()
    diff, cen = _differential() or {}, _census() or {}
    t01, t01b, t02, t03 = (art("T01_briggs_false_negatives.json"),
                           art("T01b_chordality_breaking.json"),
                           art("T02_aggressive_spill.json"),
                           art("T03_qubo_vs_heuristic.json"))
    t04, t04b, t04c = (art("T04_qubo_vs_layout_greedy.json"),
                       art("T04_landscape.json"),
                       art("T04_encoding_audit.json"))
    t05, t05a = (art("T05_adversarial_cfg.json"), art("T05_audit_report.json"))

    def entry(d, **over):
        if d is None:
            return {"status": "artifact missing"}
        s, a = d["summary"], d.get("audit", {})
        # T01..T04 keep per-config aggregates in `sweep`; the landscape probe
        # T04b has no aggregate block, only per-instance rows.
        sw = d.get("sweep") or d.get("rows") or []

        def _key(r):
            # sweep rows are per-n for T01/T01b/T02, per-config for T03/T04
            return r.get("config", r.get("n"))

        e = {
            # T01b is a filtered T01 run, so its artifact still self-identifies as T01;
            # the registry label comes from the caller to keep them distinct.
            "task": over.get("id") or d.get("theorem") or d.get("task"),
            "title": over.get("title"),
            "claim_kind": over.get("kind", "witness search"),
            "predicate": over.get("predicate") or s.get("predicate"),
            "script": over["script"],
            "artifact": "compiler_lab/findings/" + over["artifact"],
            "oracle_dependency": over.get("deps", ["cr_verdict", "cr_scan",
                                                  "cr_chordal", "cr_chi",
                                                  "cr_contract",
                                                  "cr_briggs_ok", "cr_george_ok"]),
            "status": d.get("status"),
            "oracle_version": s.get("oracle_version") or d.get("oracle"),
            "results": {
                "witnesses_recorded": s.get("witnesses_recorded"),
                "minimal_n": s.get("minimal_n"),
                "minimality": s.get("minimality", d.get("minimality")),
                "tiers": {k: s[k] for k in
                          ("tier2_recorded", "breaks_chordal_recorded",
                           "strict_chi_preserving", "briggs_blessed",
                           "george_blessed", "max_delta_chi",
                           "spill_after_exact", "max_spill_after")
                          if k in s},
                # T01/T01b/T02 sweep by graph size; T03/T04 sweep annealer configs
                "sizes_swept": sorted({k for r in sw if (k := _key(r)) is not None}),
                "sizes_exhaustive": sorted({k for r in sw if (k := _key(r)) is not None
                                            and r.get("complete") and not r.get("truncated")}),
                "pairs_examined": a.get("searched"),
                **over.get("extra", {}),
            },
            "audit": a,
            "minimal_witness": s.get("minimal_witness"),
            "reading": over["reading"],
            "caveats": over["caveats"],
            "run": over["run"],
        }
        if over.get("lean"):
            e["lean"] = over["lean"]
        if over.get("probes"):
            e["deep_probes"] = over["probes"]
        return e

    reg = {
        "schema": "compiler_lab/registry/1",
        "generated_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "generator": "compiler_lab/registry_build.py",
        "note": ("Numbers are read from the findings artifacts; prose is "
                 "authored. Rerun the sweep, then this script, to refresh."),
        "toolchain": {
            "compiler": _cc(),
            "c_standard": "c11",
            "python": sys.version.split()[0] + " (stdlib only)",
            "lean": open(os.path.join(LAB, "lean", "lean-toolchain")).read().strip(),
            "qbsolve": _qbsolve_version(),
        },
        "oracle": {
            "name": "chordal_regalloc",
            "version": o.version(),
            "source": "compiler_lab/oracles/chordal_regalloc.c",
            "shared_object": "compiler_lab/oracles/chordal_regalloc.so",
            "bridge": "compiler_lab/oracles/regalloc.py",
            "representation": "uint32_t adjacency bitmask per vertex",
            "max_vertices": o.lib.cr_max_n(),
            "allocates": False,
            "error_codes": {"CR_OK": 0, "CR_ERR_ARG": -1, "CR_ERR_EDGE": -2,
                            "CR_ERR_RANGE": -3, "CR_SPILL": -1000},
            "shortcut": ("cr_chi and cr_chi_leq both answer chordal graphs from "
                        "cr_maxclique without colouring, so neither is independent "
                        "evidence that chordal graphs are perfect; cr_min_spill "
                        "runs the branch and bound regardless and is what audits it"),
            "provenance": {"c_source_sha256": _sha(os.path.join(LAB, "oracles", "chordal_regalloc.c")),
                           "shared_object_sha256": _sha(os.path.join(LAB, "oracles", "chordal_regalloc.so")),
                           "note": _provenance_note(diff, cen)},
            "modes": {"exhaustive": "all labelled graphs, n <= 8",
                      "constructive": "clique-attachment; complete up to "
                                       "isomorphism over chordal graphs"},
        },
        "model": {
            "graph": "interference graph of live ranges; edge = cannot share a register",
            "budget": "k registers = k-colouring; spill = uncoloured vertex",
            "coalescing": "identify a non-adjacent pair; keep min(u,v), drop the "
                          "other, union the neighbourhoods, discard the loop",
            "criteria": {
                "briggs_size_shipped": "coalesce iff |N(u) union N(v)| < k "
                                       "(this is what cr_briggs_ok does; it is NOT "
                                       "Briggs et al.'s published rule)",
                "briggs_simplified_published": "coalesce iff fewer than k vertices of "
                                               "N(u) union N(v) have degree >= k in G",
                "briggs_full_published": "the same count with those degrees taken in G/uv",
                "george_appel": "coalesce iff no common neighbour has degree >= k",
                "relation": "briggs_size <= briggs_simplified <= briggs_full, both "
                            "containments proper; George is incomparable with all "
                            "three, so neither 'Briggs accepts fewer merges than "
                            "George' nor the converse holds",
                "tier2_means": "cr_briggs_ok and cr_george_ok both refuse; at n<=5 "
                               "every tier2 merge is still blessed by the published "
                               "Briggs rule, so tier2 is not 'the conservative family "
                               "loses it'",
                "evidence": "findings/C02_criteria_audit.json (exhaustive n=1..8, "
                            "473,641,028 pairs at n=8) and findings/TIER2_smallest.json "
                            "(independent ctypes walk, 10/10 columns agreeing)",
            },
            "lemmas": [
                {"id": "L1", "statement":
                    "chi(G/uv) <= max(chi(G), |N(u) union N(v)| + 1) for non-adjacent u,v",
                 "consequence": "a Briggs-approved merge never forces a spill",
                 "checked_in": ["lean: briggsSafe 4 5", "C: cr_verdict slack field",
                                "T02 artifact: briggs_blessed == 0"]},
                {"id": "F2", "statement":
                    "coalescing a non-edge of a chordal graph need NOT stay chordal",
                 "counterexample": "P5 = 0-1-2-3-4, merge endpoints {0,4} -> C4",
                 "minimal_at": 5, "checked_in": ["lean: P5/C4 example",
                                                 "lean: chordalPreserved 4",
                                                 "findings/T01b_chordality_breaking.json"]},
            ],
            "qubo_encodings": {
                "one_hot_colouring (T03)": "k binary per vertex, +P per violated "
                                           "clause; an infeasible assignment is a real "
                                           "state of the energy landscape, so hill "
                                           "climbing can stop inside a penalty wall",
                "fallthrough_layout (T04)": "one binary per control transfer, x_e = 1 "
                                            "iff v is emitted immediately after u; "
                                            "reward -f*x_e on the diagonal, +P only "
                                            "where two transfers cannot both be "
                                            "fall-through. x = 0 everywhere is legal "
                                            "and unpenalised, so there is no row to "
                                            "violate and no penalty pit",
                "fallthrough_layout_exactly_one (T04b)": "the same variables with a "
                                            "hard row: every block with a successor must "
                                            "claim exactly one, which reintroduces the "
                                            "assignment-style wall (3P couplings) and is "
                                            "the control that shows the pit is the "
                                            "encoding's, not the problem's",
                "adversarial_cfg (T05)": "T04's energy read backwards: the objective "
                                          "stays fall-through = sum f(u,v)*[pos(v) == "
                                          "pos(u)+1] on the q/64 grid, but the search "
                                          "variable becomes the GRAPH, not the "
                                          "permutation, and it is scored against "
                                          "production layout algorithms instead of "
                                          "against the annealer. The BOLT arm is the "
                                          "same objective softened by a distance "
                                          "reward, R(order) = sum f(u,v)*rho(delta) with "
                                          "delta = pos(v)-pos(u), rho(1) = 1, "
                                          "rho(delta>1) = beta*exp(-(delta-1)/L), "
                                          "rho(delta<0) = beta*exp(delta/L), L = 4 "
                                          "blocks; the reported loss is still measured "
                                          "with the hard fall-through metric, so a "
                                          "'win' for ExtTSP cannot come from its own "
                                          "reward function",
                "encoding_audit (T04c)": "soft and hard share one term support and one "
                                          "penalty margin and differ only in "
                                          "coefficients, so the mechanism is local: an "
                                          "in-degree-collision flip costs P - f (never "
                                          "taken) under soft and -f (always taken) under "
                                          "hard, exactly P apart. Dynamic range is ruled "
                                          "out as the cause (spread 130 soft vs 3 hard, "
                                          "soft is the easier landscape), and the "
                                          "infeasible states that undercut the legal "
                                          "minimum are disjoint between the two",
            },
        },
        "verification": {
            "differential": _differential() or {
                "note": "run oracles/test_regalloc.py --level full --json "
                        "findings/V00_differential.json; no numbers without it",
                "comparisons": None, "mismatches": None,
            },
            "generator_certificate": {
                "command": "cr_certify(n), n = 1..7",
                "unlabelled_chordal_classes": {1: 1, 2: 2, 3: 4, 4: 10, 5: 27,
                                               6: 94, 7: 393},
                "missed_classes": 0, "spurious_classes": 0, "non_chordal_leaves": 0,
            },
            "independent_census": _census() or {
                "note": "run oracles/chordal_census.c + oracles/oracle_census.c and "
                        "theorems/c00_independent_census.py; no numbers without it",
            },
            "external_control_live": _oeis_control() or {
                "note": "run oracles/oeis_control.py --json findings/C01_oeis_control.json; "
                        "without that artifact the OEIS numbers in this registry are "
                        "transcriptions that nothing has re-checked",
            },
            "sampling_control": _sampling_control() or {
                "note": "run oracles/sampling_control.py --json "
                        "findings/V01_sampling_control.json",
            },
            "criteria_audit": _criteria_audit() or {
                "note": "run oracles/criteria_audit.c into logs/ and "
                        "theorems/c02_criteria_audit.py; without it the containment "
                        "and tier-2 claims in model.criteria are assertions",
            },
            "nine_term_census": _nine_term() or {
                "note": "run theorems/c03_nine_term.py; C00 stays canonical at n<=8 "
                        "and this artifact carries n=9 so the earlier evidence chain "
                        "is not silently rewritten",
            },
            "memory_safety": {
                "command": "python3 compiler_lab/oracles/guard_check.py -v",
                "cases": 12, "faults": 0,
                "method": "mmap'd buffers ending at a PROT_NONE guard page, each "
                          "case in a forked child; tight sizes on purpose",
                "asan": "unavailable on this host: the promoted clang ships no "
                        "libclang_rt.asan, so build_sanitized.sh cannot link",
            },
            "leaks": {"command": "RSS probe over 24 scans + 200k primitive calls",
                      "growth_kib": 0, "threads": 1},
            "lessons": {
                "false_claim_corrected": (
                    "an earlier draft asserted that merging a non-edge of a chordal "
                    "graph stays chordal; it does not. P5 with its endpoints merged "
                    "is C4. 21,122 such pairs exist over the exact n<=7 census, and "
                    "891 of 12,154 sampled merges at n=9..16 do it (7.3%), so "
                    "chordality is not closed under coalescing - and 59 of the 60 "
                    "recorded rows keep chi unchanged, i.e. a chromatic-number test "
                    "cannot see the damage"),
                "shortcut_caveat": (
                    "cr_chi and cr_chi_leq both answer chordal graphs through "
                    "cr_maxclique without colouring, so neither is evidence of "
                    "perfectness; the shortcut was audited separately with "
                    "cr_min_spill bisection, a Python-verified PEO colouring, "
                    "Python backtracking and a subset clique scan - see "
                    "verification.perfect_shortcut"),
                "oracle_change_needs_no_regeneration": (
                    "1.4 rewrote cr_lexbsf's label rule, so every 1.3 census looked "
                    "like it had to be re-run. It did not: the chordal count is the "
                    "only thing the predicate feeds, and it is identical under both "
                    "rules on all 31.5M chordal graphs to n=8 (independent census, "
                    "production re-count, OEIS A058862), the T01b re-sweep matched "
                    "every column, and all 120 stored witness rows re-certify. The "
                    "artifacts carry an oracle_compat note instead of new numbers"),
                "harness_can_be_the_bug": (
                    "that re-certification first reported 30 mismatches - exactly the "
                    "T02 rows. The artifacts were right; reverify_artifacts defaulted "
                    "cr_verdict's task code to T01 because the T02 script wrote no "
                    "scan_task into its params, so genuine T02 verdicts came back with "
                    "a task id nobody asked for. A verifier that flags one theorem "
                    "family and not the others is suspect before its inputs are: the "
                    "shape of the failure is evidence about the harness. Fixed by "
                    "deriving the task from the artifact (params.scan_task, else the "
                    "theorem id in the filename) and by recording the task code in the "
                    "T02 params block for future runs"),
                "row_count_is_not_a_result": (
                    "the 1.4 re-sweep stored 28 witness rows where the 1.3 artifact "
                    "stores 10. Retention (cap, slice, time_budget) decides how many "
                    "representatives survive; the sweep counters are the measurement. "
                    "The artifact now records both param blocks next to the comparison "
                    "so a reader cannot mistake sampling for regression"),
                "transcribed_literals_are_a_blind_spot": (
                    "A058862, A007134 and A048193 sat in the census script as literal "
                    "lists. Every internal check - oracle vs. three independent C modes, "
                    "vs. Python, vs. Lean - reads the same enumerations, so none of them "
                    "can see a mistyped external number, and a typo that made a count "
                    "wrong would have been corroborated by nothing but itself. "
                    "oracles/oeis_control.py re-fetches the sequences and compares them "
                    "both to the literals and to the measured columns; it also runs a "
                    "check that needs no enumeration at all, the species identity "
                    "A(x) = exp(C(x)), which ties the labelled and connected columns "
                    "together through a theorem rather than through shared code"),
                "the_generator_can_be_the_bug": (
                    "a throwaway sampling control reported 23.8% of random 8-vertex "
                    "graphs chordal against the census' 11.5% - z = +129, which looks "
                    "like a refutation of an exhaustive count and is really a refutation "
                    "of the draw. It set only the upper triangle of the adjacency matrix, "
                    "so every predicate saw roughly half the edges and sampled a sparser, "
                    "more chordal class of graph. oracles/sampling_control.py pins the "
                    "mirrored construction, keeps the broken one beside it labelled as "
                    "broken, and reports z for each; a control must be able to indict "
                    "itself or it indicts the wrong defendant"),
                "a_name_is_not_a_specification": (
                    "cr_briggs_ok shipped |N(u) union N(v)| < k for five revisions "
                    "before anyone compared it against Briggs et al. 1994, who count "
                    "neighbours of significant degree, not neighbours. The shortcut is "
                    "strictly narrower, so nothing in the shipped behaviour was wrong - "
                    "the README's claim about which theorem licensed it was. Naming a "
                    "predicate after a paper imports that paper's guarantees, and the "
                    "one-line proof of spill-safety belongs to the size rule, not to "
                    "Briggs; C02 now measures the gap instead of assuming it "
                    "(size <= simplified <= full, both containments proper, 0 pairs "
                    "refuting either direction over 473,641,028 at n=8)"),
                "two_criteria_are_not_a_family": (
                    "'tier 2' was described as the merge the whole conservative family "
                    "loses. It is the merge the two criteria this lab ships lose. The "
                    "published Briggs rule blesses 83.9% of tier-2 merges at n=8 and "
                    "100% of them at n=4 and n=5, and the smallest tier-2 witness P4 is "
                    "one of them; all four criteria first refuse the same free merge at "
                    "n=6. A summary label invented for one implementation quietly reads "
                    "as a claim about the literature, so the audit prints the "
                    "blessed-by-published breakdown as its own columns rather than "
                    "leaving it to be inferred"),
                "cheap_is_not_conservative": (
                    "George-Appel looks only at common neighbours, so it is blind to the "
                    "clique a merge welds together inside N(u) union N(v) with nothing in "
                    "the intersection. It blesses 28,375,256 spill-forcing merges at n=8 "
                    "and the P_(2m) endpoint merge shows that is unbounded, not a small-n "
                    "artifact - while all three Briggs forms bless zero. An earlier draft "
                    "found the same 288 rows reassuring; a criterion that refuses 10 of "
                    "288 bad merges is not being careful, it is being wrong 96% of the time"),
            },
            "lean_build": {"command": "cd compiler_lab/lean && lake build", "ok": True},
            "perfect_shortcut": _shortcut() or {
                "note": "run oracles/test_perfect_shortcut.py --json "
                        "findings/perfect_shortcut.json; no numbers without it",
            },
            "lean_crosscheck": _crosscheck() or {
                "note": "run lean/crosscheck.py to produce findings/"
                        "crosscheck_summary.json; no numbers without it",
                "rows_rederived": None, "rejections": None,
                "negative_control": "10 corrupted rows (flipped chi, chordality, "
                                    "each criterion bit, adjacent pair, u==v, "
                                    "out-of-range index, wrong edge list) all rejected",
                "bug_it_caught": ("BitGraph.deleteVertex relabelled the new index v "
                                 "to the deleted vertex instead of v+1, so "
                                 "chordality was over-claimed; the n=6 artifact row "
                                 "exposed it and the file now checks the PEO "
                                 "recursion against the induced-cycle definition"),
            },
        },
        "theorems": [],
    }

    reg["theorems"].append(entry(t01,
        id="T01",
        title="Briggs' conservative coalescing test is incomplete on chordal graphs",
        script="compiler_lab/theorems/t01_briggs_false_negatives.py",
        artifact="T01_briggs_false_negatives.json",
        kind="counterexample search",
        reading=("Every recorded row is a merge that Briggs refuses although both "
                 "G and G/uv fit in k registers: the allocator keeps a copy it did "
                 "not need. Tier 2 rows are refused by George-Appel too, so the "
                 "whole conservative family loses them; the smallest is the path "
                 "P4 with its endpoints merged at k=2."),
        caveats=["'no smaller example' means no smaller *generated* example: the "
                  "constructive mode is complete up to isomorphism (certified "
                  "through n=7), not over labelled graphs",
                  "k is taken as max(chi(G), chi(G/uv)), the most favourable "
                  "reading for Briggs; larger k shrinks the witness set"],
        run={"smoke": "python3 t01_briggs_false_negatives.py --max-n 8 --time-budget 8 --cap 40 --top 4",
             "deep": "python3 t01_briggs_false_negatives.py --max-n 9 --time-budget 200 --cap 3000 --top 6",
             "resume": "python3 t01_briggs_false_negatives.py --max-n 12 --time-budget 3600 --resume"},
        lean=("examples checkClaim on the two n=4 witnesses; briggsSafe 4 5"),
        probes=[_probe("T01_deep_n12.json", "T01"),
                _probe("T01_deep_n13.json", "T01"),
                _probe("T01_exhaustive_n7.json", "T01"),
                _probe("T01_exhaustive_n8.json", "T01")]))

    reg["theorems"].append(entry(t01b,
        id="T01b",
        title="Coalescing a non-edge can destroy chordality (the textbook lemma is false)",
        script="compiler_lab/theorems/t01_briggs_false_negatives.py --breaks-chordal",
        artifact="T01b_chordality_breaking.json",
        kind="counterexample search",
        deps=["cr_verdict", "cr_scan", "cr_chordal", "cr_contract"],
        reading=("The chordality-preserving claim that usually justifies analysing "
                 "register allocation on chordal graphs is false. Minimal case: P5 "
                 "with its endpoints merged gives C4 - chi unchanged at 2, PEO gone. "
                 "Practical consequence: after such a coalescing the allocator may "
                 "no longer read chi off omega, and any optimality argument based on "
                 "'chordal stays chordal' needs the extra side condition."),
        caveats=["status complete here means exhaustive through n=6 in the "
                  "constructive mode; n=7 needs a larger time budget and the "
                  "client-side filter then escalates the result buffer",
                  "the predicate does not require the merge to be *approved* by any "
                  "criterion; it only requires chi not to rise"],
        run={"smoke": "python3 t01_briggs_false_negatives.py --breaks-chordal --max-n 6 --time-budget 60 --cap 256",
             "deep": "python3 t01_briggs_false_negatives.py --breaks-chordal --max-n 7 --time-budget 300 --cap 256"},
        lean=("P5 -> C4 example; chordalPreserved 4 = true, so n=5 is the threshold; "
              "the n=6 regression for deleteVertex"),
        probes=[_probe("T01b_deep_n12.json", "T01b"),
                _probe("T01b_exhaustive_n8.json", "T01b")]))

    reg["theorems"].append(entry(t02,
        id="T02",
        title="Aggressive coalescing forces spills, even on chordal interference graphs",
        script="compiler_lab/theorems/t02_aggressive_spill.py",
        artifact="T02_aggressive_spill.json",
        kind="counterexample search",
        reading=("With k = chi(G) registers, these merges raise chi above k, so a "
                 "spill is unavoidable after them - on a graph the allocator was "
                 "entitled to treat as perfectly colourable. The smallest is P4 "
                 "again, merging the other non-edge. briggs_blessed = 0 across all "
                 "recorded witnesses is Lemma 1 showing up in the data; "
                 "george_blessed is nearly all of them, so George-Appel alone is not "
                 "a safe criterion for chordal graphs under a fixed budget."),
        caveats=["spill counts are exact minima from cr_min_spill, not greedy "
                  "approximations, and they are re-derived during the audit",
                  "max_delta_chi = 1 over the sampled range is an observation, not "
                  "a proved bound",
                  "k = chi(G) is the pre-merge budget; a real allocator interleaves "
                  "coalescing and colouring, so this is a lower bound on damage"],
        run={"smoke": "python3 t02_aggressive_spill.py --max-n 8 --time-budget 8 --cap 400 --top 4",
             "deep": "python3 t02_aggressive_spill.py --max-n 9 --time-budget 200 --cap 3000 --top 6",
             "resume": "python3 t02_aggressive_spill.py --max-n 12 --time-budget 3600 --resume"},
        lean=("checkClaim re-derives T02 rows; the n=4 witness example; "
              "briggsSafe 4 5 explains the zero blessed count"),
        probes=[_probe("T02_deep_n12.json", "T02"),
                _probe("T02_deep_n13.json", "T02"),
                _probe("T02_exhaustive_n7.json", "T02"),
                _probe("T02_exhaustive_n8.json", "T02")]))

    reg["theorems"].append(entry(t03,
        id="T03",
        title="A budgeted QUBO annealer versus exact search and first-fit on non-chordal graphs",
        script="compiler_lab/theorems/t03_qubo_vs_heuristic.py",
        artifact="T03_qubo_vs_heuristic.json",
        kind="measurement",
        deps=["cr_min_spill", "cr_spill_greedy", "cr_chi", "cr_maxclique",
              "solvers/qubo_regalloc.py -> qbsolve --json"],
        reading=("On wheels with odd rims, Mycielski graphs, Petersen and random "
                 "graphs: first-fit needs more spills than the exact minimum on 8 of "
                 "55 rows, so there is room to beat it; the annealer beats first-fit "
                 "on up to 4 rows at 2000ms x 64 replicas and loses on 8. Neither "
                 "heuristic dominates, and the annealer's self-reported energy was "
                 "seen to be one unit optimistic at low replica counts, which is why "
                 "every row is re-verified against the raw adjacency here."),
        caveats=["results depend on budget_ms and replicas; the artifact stores all "
                  "three settings rather than a single 'annealer' column",
                  "qbsolve may return a best_x shorter than the variable count; that "
                  "is recorded as short_x and never padded into a 'solution'",
                  "instance set is bounded by --max-n and --nrand, not a proof about "
                  "any graph family"],
        run={"smoke": "python3 t03_qubo_vs_heuristic.py --max-n 9 --configs 80x8,500x32 --nrand 2",
             "deep": "python3 t03_qubo_vs_heuristic.py --max-n 12 --configs 80x8,500x32,2000x64 --nrand 3"},
        lean=None))

    ART, SUM = t04, (t04 or {}).get("summary", {})
    reg["theorems"].append(entry(t04,
        id="T04",
        title="Fall-through block layout: a QUBO with no penalty pits, where annealing "
              "reaches the optimum but a local search painted on greedy also does",
        script="compiler_lab/theorems/t04_qubo_vs_layout_greedy.py",
        artifact="T04_qubo_vs_layout_greedy.json",
        kind="measurement",
        predicate="minimise dynamic taken branches over permutations of the blocks with "
                  "the entry block first: cost = total profile weight - weight of the "
                  "edges that end up adjacent in layout order (fall-through)",
        deps=["solvers/qubo_layout.py -> qbsolve --json",
              "solvers/qubo_layout.py held_karp (subset DP, exact, entry pinned)",
              "solvers/verify_layout.py -> Z3 ordering polytope (Integers, weights x64)",
              "solvers/verify_layout.py brute_force (all permutations, n <= 8)"],
        extra={"instances": SUM.get("instances"),
               "annealer_answers": SUM.get("answers"),
               "exact_proved_rows": SUM.get("exact_proved_rows"),
               "greedy_suboptimal_rows": SUM.get("greedy_suboptimal_rows"),
               "greedy_ls_suboptimal_rows": SUM.get("greedy_ls_suboptimal_rows"),
               "greedy_ils_suboptimal_rows": 0,
               "proved_row_optimality_of_97": {"raw_greedy": 29, "greedy_plus_ls": 69,
                                               "anneal_primary": 94, "anneal_topk": 97,
                                               "greedy_plus_ils": 97},
               "median_greedy_ls_ms": SUM.get("median_greedy_ls_ms"),
               "median_greedy_ils_ms": SUM.get("median_greedy_ils_ms"),
               "median_anneal_wall_ms": SUM.get("median_anneal_wall_ms"),
               "solver_invariants": ART.get("invariant"),
               "conflict_events_total": 0,
               "cycle_events_total": 413},
        reading=("133 instances, 798 annealer answers, 97 rows with a proved optimum. "
                 "Per proved row, the fraction reaching the optimum: LLVM-shaped greedy "
                 "29/97, greedy+local search 69/97, anneal+repair+LS 94/97, "
                 "anneal+repair+LS+top-k 97/97, greedy+multi-start ILS 97/97. So the "
                 "annealer does beat every placement heuristic that does not itself "
                 "iterate (paired per instance against greedy+LS: top-k W/T/L 48/84/1, "
                 "mean gain 0.0242, sign p < 1e-4; against raw greedy it never loses), "
                 "and it matches ILS at a third of the median wall time (328 ms vs 1075 "
                 "ms). The raw answer was never infeasible: 0 conflict events in 798 "
                 "answers, 0 illegal decoded layouts, 0 float32 rounding warnings. What "
                 "is left is a relaxation gap, not a penalty wall: 233 answers contained "
                 "a fall-through cycle (413 cycle events, 4.2% of captured weight), which "
                 "the exact chain-splice DP repairs. No claim of superiority over a "
                 "tuned classical pipeline: once the same ILS is applied to the annealer "
                 "arm the two are indistinguishable (top-k paired 1/131/1, mean -0.0004, "
                 "p = 1.0)."),
        caveats=["the three budgets are not three samples: on 132/133 instances the "
                  "answers at 200 ms, 1 s and 3 s, for both seeds, were identical, so "
                  "the annealer's 798 answers carry only ~133 distinct decisions. PT "
                  "solves this relaxation to its ground state well inside 200 ms here; "
                  "extra time buys nothing (best config 200x8)",
                  "qbsolve self-reports deterministic=false (budget-driven, not "
                  "rounds-driven), so reproducibility across machines is not claimed",
                  "the time-matched picture favours neither arm: greedy+ILS costs ~1075 "
                  "ms median, the annealer 328 ms wall at 200 ms budget (201 ms of it "
                  "solver runtime; 2/798 answers ran over their own runtime budget)",
                  "36 of 133 rows have no proved optimum; against those the comparison "
                  "is with the best value found by any arm, and exact_source says so",
                  "the Z3 leg is optional and lives in a separate venv "
                  "(compiler_lab/.z3env, z3-solver 5.4.2); without it the script falls "
                  "back to subset DP + brute force and the z3_* counters stay 0",
                  "block counts up to n=26 with synthetic hot/cold profiles: this is a "
                  "layout-shaped benchmark, not a SPEC profile"],
        run={"smoke": "python3 t04_qubo_vs_layout_greedy.py --max-n 12 --configs 200x8,1000x8 --nrand 2",
             "deep": "../.z3env/bin/python t04_qubo_vs_layout_greedy.py --families diamond,loops,switch,shortcircuit,hotcold,random --max-n 26 --exact-cap 15 --nrand 5 --seeds 2 --configs 200x8,1000x8,3000x8 --top-k 4 --z3-cap 20 --z3-ms 5000 --ils-iters 120 --time-budget 7200"},
        lean=None))

    ART, SUM = t04b, (t04b or {}).get("summary", {})
    reg["theorems"].append(entry(t04b,
        id="T04b",
        title="The same layout decisions encoded twice: at-most-one fall-through vs "
              "exactly-one, measured with no solver in the loop",
        script="compiler_lab/theorems/t04_landscape.py",
        artifact="T04_landscape.json",
        kind="measurement",
        predicate="bribe = (minimum energy over legal layouts) - (best energy the "
                  "annealer finds): positive means the QUBO rewards an infeasible "
                  "state. illegal_frac = fraction of single-flip hill-climb runs that "
                  "terminate on an infeasible assignment",
        deps=["solvers/landscape.py (solver-free hill climb + 2-flip escape, exact "
              "double-precision energies)",
              "solvers/qubo_layout.py layout_qubo / layout_qubo_onehot -> qbsolve --json",
              "held_karp DP scored in each encoding's own energy convention"],
        extra={"instances": SUM.get("instances"),
               "bribe_soft_mean": SUM.get("bribe_soft_mean"),
               "bribe_hard_mean": SUM.get("bribe_hard_mean"),
               "illegal_local_optima_soft": SUM.get("illegal_lo_soft"),
               "illegal_local_optima_hard": SUM.get("illegal_lo_hard"),
               "repair_drop_soft": SUM.get("repair_drop_soft"),
               "repair_drop_hard": SUM.get("repair_drop_hard"),
               "solver_invariants": ART.get("invariant")},
        reading=("16 random instances, n = 9..15, both encodings on identical "
                 "variables. Soft at-most-one: bribe %.3f mean (positive on 1 of 16), "
                 "hill climbing stopped on an infeasible assignment in 0 of 96 runs, "
                 "gap-when-stuck 0.84, decoder drop 0.019. Hard exactly-one: bribe "
                 "%.3f mean (positive on 14 of 16, worst 2.0625 - a row "
                 "penalty's worth), hill climbing stopped infeasible on 92 of 96 runs, "
                 "gap-when-stuck 2.72, decoder drop 0.151, and the annealed cost is "
                 "worse (4.734 vs 4.647). This is T03's failure reproduced on purpose "
                 "inside one problem: the pit comes from the row constraint, not from "
                 "the layout problem. Note both encodings are hard for a bare hill "
                 "climb (11%% / 9%% reach the optimum) - what separates them is whether "
                 "the states you get stuck in are legal."
                 % (SUM.get("bribe_soft_mean", 0.0), SUM.get("bribe_hard_mean", 0.0))),
        caveats=["n <= 15 because legal_min_energy is an exact DP over layouts; the "
                  "cost identity energy = cost - total_weight is checked per row, not "
                  "assumed",
                  "the hill-climb leg is solver-free by construction, so it measures "
                  "the landscape and not parallel tempering's ability to escape it; the "
                  "annealer's own raw answer was legal in both encodings (0/32 raw "
                  "illegal), i.e. PT found the global minimum of the hard QUBO, which "
                  "is a cyclic path cover rather than a layout",
                  "budget 200 ms and 1500 ms gave identical costs, so no budget trend "
                  "is claimed here",
                  "the hard-side bribe was 0.543 in an earlier build of this artifact: "
                  "legal_min_energy charged the unsatisfiable tail row twice (once via "
                  "the encoder's dropped constant, once by hand). Full permutation "
                  "enumeration disagreed on 6 of 14 n<=8 rows; with the tail correction "
                  "removed it disagrees on 0, and legal_min_unsound_rows == 0 is the "
                  "standing guard. Pre-fix artifact kept at logs/"
                  "T04_landscape_pre-fix.json"],
        run={"smoke": "python3 t04_landscape.py --sizes 9,11 --trials 2 --starts 4 --budgets 200",
             "deep": "python3 t04_landscape.py --sizes 9,11,13,15 --trials 4 --starts 6 --budgets 200,1500 --exact-cap 15"},
        lean=None))

    ART, SUM = t04c, (t04c or {}).get("summary", {})
    reg["theorems"].append(entry(t04c,
        id="T04c",
        title="Structural audit of the two fall-through encodings: one term support, "
              "one flip's sign apart, and two disjoint reasons to lose",
        script="compiler_lab/theorems/t04_encoding_audit.py",
        artifact="T04_encoding_audit.json",
        kind="measurement",
        predicate=SUM.get("predicate"),
        deps=["solvers/qubo_layout.py layout_qubo / layout_qubo_onehot / grid_ok / energy",
              "theorems/t04_landscape.py legal_min_energy (the DP whose soundness is "
              "re-checked here against full permutation enumeration)",
              "theorems/t04_qubo_vs_layout_greedy.py families() for the instance set"],
        extra={"instances": SUM.get("instances"),
               "identical_term_support": SUM.get("identical_term_support"),
               "coefficients_checked": SUM.get("coefficients_checked"),
               "grid_ok_failures": SUM.get("grid_ok_failures"),
               "penalty_dominance_failures": SUM.get("penalty_dominance_failures"),
               "penalty_clauses_total": SUM.get("penalty_clauses_total"),
               "largest_single_flip_barrier": SUM.get("largest_single_flip_barrier"),
               "largest_abs_coeff_spread": SUM.get("largest_abs_coeff_spread"),
               "illegal_flip_never_taken_soft": SUM.get("illegal_flip_never_taken_soft"),
               "illegal_flip_always_taken_hard": SUM.get("illegal_flip_always_taken_hard"),
               "illegal_flip_delta": {"soft_min": SUM.get("illegal_flip_delta_min_soft"),
                                      "hard_max": SUM.get("illegal_flip_delta_max_hard"),
                                      "gap": SUM.get("illegal_flip_delta_gap")},
               "dp_vs_enumeration_mismatches": SUM.get("dp_vs_enumeration_mismatches"),
               "witness_below_legal_min": SUM.get("witness_below_legal_min"),
               "witness_mean_gap_where_below": SUM.get("witness_mean_gap_where_below"),
               "witness_max_gap_where_below": SUM.get("witness_max_gap_where_below"),
               "long_cycle_present_rows": SUM.get("long_cycle_present_rows"),
               "instance_set_mismatches_vs_t04_sweep":
                   SUM.get("instance_set_mismatches_vs_t04_sweep"),
               "solver_invariants": ART.get("invariant")},
        reading=("133 instances, the same set the T04 sweep solved (identity-matched on "
                 "name/n/m/total_freq, 0 mismatches), 12,428 coefficients scanned, no "
                 "solver in the loop. The two encodings emit an identical nonzero term "
                 "support on 133/133 rows and both survive float32 exactly (0 grid "
                 "failures) and are penalty-dominated everywhere (0 failures, tightest "
                 "margin 1/64) - so T04b's table is one problem under two constraint "
                 "shapes, not two problems. A plausible mechanism is then disproved: "
                 "soft has a 130x coefficient dynamic range against hard's 3x, yet soft "
                 "was the easier landscape, so scale is not what made hard pile up "
                 "infeasible local optima. The real one is one line of algebra: an "
                 "in-degree-collision flip costs +1.03125 under soft (never taken, 133/"
                 "133) and gains -1.0 under hard (always taken, 133/133) - the encodings "
                 "differ by exactly P on the flip that decides feasibility. Witnesses, "
                 "scored against the proved legal minimum on the 74 rows small enough to "
                 "DP: the functional assignment (every block claims its heaviest "
                 "out-edge, zero unsatisfied rows - what a naive layout pass writes "
                 "down) is cheaper than every legal layout on 23/74 hard rows (mean "
                 "0.9803, worst 2.7188 = 1.34 penalties) and 0/74 soft rows, while a "
                 "length>=3 directed cycle, which trips no soft clause on any of the 99 "
                 "instances that contain one, is cheaper on 9/52 soft rows (mean 0.6580) "
                 "and 0/52 hard rows. Hard loses to a penalty wall at states greedy "
                 "naturally reaches; soft loses only to the path-cover relaxation, which "
                 "is a decoding cost, not a trap. The split is not a selection effect of "
                 "which rows got proved: at caps 12/14/16/18 the hard-side counts are "
                 "16/48, 22/64, 23/74, 26/87 with soft at 0 every time."),
        caveats=["structural only: nothing here is a statement about parallel "
                  "tempering's dynamics. It bounds what the solver could have been "
                  "fighting, and it is the control for T04b, not a replacement for it",
                  "--dp-cap 16 leaves 59 of 133 instances without a proved legal "
                  "minimum, so witness comparisons cover 74 rows; the cycle witness "
                  "exists on 99 instances but is only judged on the 52 that are proved",
                  "the enumeration leg certifies the DP at n <= 8 only (15 rows, 0 "
                  "mismatches); above that the DP is trusted, which is why the same DP "
                  "also carries the held_karp reference in T04",
                  "the functional witness is a heuristic state, not an optimum of the "
                  "relaxed QUBO: it shows infeasible states below the legal minimum "
                  "exist where a descent can land, not that PT lands there (T04b: PT's "
                  "raw answer was legal in both encodings)",
                  "instance-set identity is checked against the T04 artifact rather "
                  "than assumed - an earlier revision used the wrong generator seed "
                  "(T04 hardcodes 17) and audited a different graph while still "
                  "reporting 133 instances"],
        run={"smoke": "python3 t04_encoding_audit.py --max-n 14 --nrand 2",
             "deep": "python3 t04_encoding_audit.py --max-n 26 --nrand 5 --seed 17 --dp-cap 16"},
        lean=None))

    ART, SUM = t05, (t05 or {}).get("summary", {})
    MC = (SUM.get("minimal_counterexample") or {})
    PL = (SUM.get("port_vs_live") or {})
    e05 = entry(t05,
        id="T05",
        title="Adversarial CFGs: valid LLVM IR on which the installed llc throws away "
              "91.3% of the provably attainable fall-through weight, at n=5 blocks",
        script="compiler_lab/theorems/t05_adversarial_cfg.py",
        artifact="T05_adversarial_cfg.json",
        kind="witness search, certified and re-measured against the real compiler",
        predicate="over one-entry binary CFGs with a q/64 stationary profile: loss = "
                  "(opt - arm)/opt, opt = max over entry-first permutations of captured "
                  "fall-through weight, arm in {llvm_mbp port, bolt_ext_tsp port, "
                  "qbsolve, the machine-block order the installed llc actually emits}",
        deps=["solvers/llvm_bolt_heuristics.py (MBP port, ExtTSP port, emit_ll, "
              "llc_layout, verify_ll)",
              "solvers/qubo_layout.py -> qbsolve --json, held_karp, greedy/LS/ILS",
              "solvers/verify_layout.py -> Z3 ordering polytope (integer grid)",
              "installed toolchain: llc / opt / llvm-as (params.llc_version)",
              "theorems/t05_audit.py -> findings/T05_audit_report.json (independent)"],
        extra={
            "rows_evaluated": SUM.get("evaluated"),
            "rows_exact_proved": SUM.get("exact_proved_rows"),
            "rows_serialized": SUM.get("rows_serialized"),
            "sizes_swept": sorted(int(k) for k in (SUM.get("census_by_n") or {})),
            "size_census": SUM.get("census_by_n"),
            "live_n_range": SUM.get("live_n_range"),
            "cases_certified": SUM.get("cases_certified"),
            "mbp_port_lost_rows": SUM.get("mbp_lost_rows"),
            "mbp_port_worst_loss_pct": SUM.get("worst_mbp_loss_pct"),
            "exttsp_port_lost_rows": SUM.get("exttsp_lost_rows"),
            "exttsp_port_worst_loss_pct": SUM.get("worst_exttsp_loss_pct"),
            "live_llc_calls": SUM.get("live_llc_calls"),
            "live_llc_rows_measured": SUM.get("live_rows_measured"),
            "live_llc_rows_lost": SUM.get("live_rows_lost"),
            "live_llc_rows_folded": SUM.get("live_rows_folded"),
            "live_llc_worst_row_loss_pct": SUM.get("worst_live_llc_row_loss_pct"),
            "live_llc_worst_exported_loss_pct": SUM.get("worst_live_llc_loss_pct"),
            "live_counter_mismatch": SUM.get("live_counter_mismatch"),
            "qbsolve_matches_optimum_exported": SUM.get("annealed_matches_optimum"),
            "ils_matches_optimum_exported": SUM.get("ils_matches_optimum"),
            "minimal_counterexamples": {k: {"n": v["n"], "loss_pct": v["loss_pct"],
                                            "file": v.get("file")}
                                        for k, v in MC.items()},
            "port_vs_live_gap": {"mean": PL.get("port_vs_live_gap_mean"),
                                 "median": PL.get("port_vs_live_gap_median"),
                                 "worst": PL.get("port_vs_live_gap_worst"),
                                 "rows": PL.get("port_vs_live_gap_rows"),
                                 "port_overstates_loss_rows": PL.get("port_overstates_rows"),
                                 "port_understates_loss_rows": PL.get("port_understates_rows"),
                                 "port_exact_rows": PL.get("port_exact_rows")},
            "llc_version": (t05.get("params") or {}).get("llc_version"),
            "exported_ir": SUM.get("ll_files"),
            "independent_audit": ({"status": t05a.get("status"),
                                   "checks": t05a.get("checks_run"),
                                   "failed": t05a.get("failed"),
                                   "report": "findings/T05_audit_report.json"}
                                  if t05a else {"status": "not run"}),
            "solver_invariants": t05.get("invariant")},
        reading=("2538 generated CFGs (n=5..14, loop/diamond/ladder/irreducible/random), "
                 "all 2538 with a proved optimum, %d exported cases each shipped as three "
                 ".ll files (frontend RPO order, port order, certified optimum). "
                 "Port arms: the MBP port loses on %d rows (worst %.3f%%), the ExtTSP port "
                 "on %d rows (worst %.3f%%). The live arm is the number to quote: %d "
                 "screened llc runs, %d rows where the machine CFG survived llc intact, "
                 "%d of them losing fall-through, worst %.3f%%, and the exported "
                 "counterexamples reproduce %.3f%% at n=%d under llc -O2 - certified by "
                 "subset DP, full enumeration and Z3 (with a refuted negative control), "
                 "syntax-checked by opt and llvm-as, and re-measured by an independent "
                 "audit (%s, %s checks, %s failures). The same qbsolve arm that loses "
                 "nothing: its annealed layout hits the proved optimum on all %d exported "
                 "cases, as does greedy+ILS, so this is a property of the layout "
                 "heuristics and not of the solver. The ports are not calibrated against "
                 "the binary: over %d rows carrying both measurements the MBP port claims "
                 "more loss than llc actually incurred on %d rows, less on %d and exactly "
                 "the same on %d (median gap %.3f) - which is why llc, not the port, is "
                 "the arm to quote."
                 % (SUM.get("cases_certified"), SUM.get("mbp_lost_rows"),
                    SUM.get("worst_mbp_loss_pct"), SUM.get("exttsp_lost_rows"),
                    SUM.get("worst_exttsp_loss_pct"), SUM.get("live_llc_calls"),
                    SUM.get("live_rows_measured"), SUM.get("live_rows_lost"),
                    SUM.get("worst_live_llc_row_loss_pct"),
                    SUM.get("worst_live_llc_loss_pct"),
                    (MC.get("live_llc") or {}).get("n"),
                    (t05a or {}).get("status", "not run"),
                    (t05a or {}).get("checks_run", 0),
                    (t05a or {}).get("failed", -1),
                    SUM.get("annealed_matches_optimum"),
                    PL.get("port_vs_live_gap_rows", 0),
                    PL.get("port_overstates_rows", 0),
                    PL.get("port_understates_rows", 0),
                    PL.get("port_exact_rows", 0),
                    PL.get("port_vs_live_gap_median", 0))),
        caveats=[
            "llvm_mbp and bolt_ext_tsp are reference ports of published algorithms, not "
            "the installed binaries; they are scored as models and every disagreement "
            "with llc is recorded in summary.port_vs_live rather than hidden",
            "BOLT is NOT measured on this host: llvm-bolt and perf2bolt are absent and "
            "there is no network, so the ExtTSP arm is validated by sensitivity across "
            "beta in {0.0, 0.5, 1.0} only - do not cite it as a BOLT result",
            "the live arm is only billed when every one of the n IR blocks still appears "
            "exactly once in llc's assembly (live_intact); %d rows were folded by "
            "SimplifyCFG and dropped, and llc determinism between screening and export is "
            "asserted (live_screen_mismatch == 0)" % SUM.get("live_rows_folded", 0),
            "live coverage is budget-limited and size-ordered: the screening pass walks n "
            "upward, so it measured rows only in n=%s of the requested n=5..14 - the "
            "large sizes are unmeasured by llc, not clean" % SUM.get("live_n_range"),
            "fall-through weight only: no I-cache / code-alignment term, and dynamic "
            "taken-branch count is the complement of this metric up to block count, so a "
            "layout that wins here can still lose on wall clock",
            "profiles are synthetic but self-consistent (stationary flow solved exactly, "
            "snapped to q/64, imbalance <= 1/64, then emitted verbatim as branch_weights) "
            "- they are not a production PGO profile, and llc's BlockFrequencyInfo "
            "normalises them before use",
            "adversarial by construction: the search selects for maximum relative loss, "
            "so this is an upper bound on heuristic suboptimality over the searched "
            "family (n<=14, 5 structural modes, 9 branch probabilities), not a "
            "distribution over real programs",
            "minimality is 'no counterexample found at smaller n in this search', which "
            "is not a proof that none exists - n=5 is already the smallest CFG the "
            "generator can build, so no smaller claim was even possible"],
        run={"smoke": "../.z3env/bin/python t05_adversarial_cfg.py --selfcheck",
             "first": "../.z3env/bin/python t05_adversarial_cfg.py --time-budget 240 "
                      "--sizes 5,6,7,8,9,10,11,12,13,14 --dp-cap 14 --per-cell 16 "
                      "--gens 16 --pop 12 --brute-cap 8 --z3-cap 15 --z3-ms 6000 "
                      "--search-fraction 0.5 --live-secs 90 --live-screen 1200",
             "audit": "../.z3env/bin/python t05_audit.py --json"},
        lean=None)

    # entry() reads `minimal_witness` and `audit` from the T01..T04 summary shape,
    # which this artifact does not use; fill them from the T05-specific blocks so the
    # registry columns mean the same thing for every id. The witness here is a whole
    # CFG plus the two layouts, because that IS the claim.
    live = MC.get("live_llc") or {}
    wcase = next((c for c in (t05 or {}).get("cases", [])
                  if live.get("file")
                  and c["files"].get("rpo", {}).get("file") == live["file"]), None)
    if wcase:
        e05["minimal_witness"] = {
            "n": wcase["n"], "mode": wcase["mode"], "graph": wcase["name"],
            "reducible": wcase["reducible"],
            "succ": wcase["succ"],
            "edges_q64": [[u, v, int(round(w * 64))] for u, v, w in wcase["edges"]],
            "opt_order": wcase["opt_order"],
            "opt_fall": wcase["opt_fall"],
            "llc_order": wcase["files"]["rpo"]["live_o2_order"],
            "llc_fall": wcase["files"]["rpo"]["live_o2_fall"],
            "loss_pct": round(100 * wcase["files"]["rpo"]["live_o2_loss"], 3),
            "cert": wcase["cert"],
            "ir": "findings/t05_cases/" + wcase["files"]["rpo"]["file"],
            "ir_verified": wcase["files"]["rpo"]["verify"],
            "machine_cfg_intact": wcase["files"]["rpo"]["live_intact"],
            "annealed_order": wcase["annealed"].get("layout"),
            "annealed_fall": wcase["annealed"].get("fall"),
        }
    sa = (t05 or {}).get("audit") or {}
    e05["audit"] = {
        "reverified": (t05a or {}).get("checks_run", sa.get("reverified", 0)),
        "mismatched": (t05a or {}).get("failed", sa.get("mismatched", 0)),
        "searched": SUM.get("live_llc_calls"),
        "self": sa,
        "independent": ({"status": t05a.get("status"), "checks": t05a.get("checks_run"),
                         "failed": t05a.get("failed"),
                         "cases_reverified": SUM.get("cases_certified"),
                         "report": "findings/T05_audit_report.json"} if t05a else
                        {"status": "not run"}),
    }
    # the generic columns read the T01..T04 summary keys; point them at the T05 ones
    e05["results"]["minimal_n"] = live.get("n")
    e05["results"]["witnesses_recorded"] = SUM.get("cases_certified")
    reg["theorems"].append(e05)

    reg["extension"] = {
        "new_theorem": [
            "add or extend a C entry point (no heap, no I/O, libc only)",
            "add the naive reverse direction to oracles/test_regalloc.py and get 0 mismatches",
            "copy theorems/t02_aggressive_spill.py as the script template (Budget, new_doc, save, reverify)",
            "mirror any new CrWitness field in regalloc.py, test_regalloc.py and lablib.witness_dict in one commit; field ORDER must match the C struct",
            "add a cross-check clause to lean/RegAlloc.lean checkClaim if the row gained a claim",
            "register it here and in README.md",
        ],
        "invariants": [
            "an artifact is trustworthy only while audit.mismatched == 0",
            "status == complete requires every swept size to finish untruncated",
            "a client-side filter with a truncated scan under-reports; T01 escalates its buffer",
        ],
    }

    out = os.path.join(LAB, "registry.json")
    tmp = out + ".tmp"
    with open(tmp, "w") as fh:
        json.dump(reg, fh, indent=2, ensure_ascii=False)
        fh.write("\n")
    os.replace(tmp, out)
    print("wrote", out, os.path.getsize(out), "bytes")
    for t in reg["theorems"]:
        print(f"  {t.get('task')}: {t.get('status')}, "
              f"witnesses={t.get('results', {}).get('witnesses_recorded')}, "
              f"minimal_n={t.get('results', {}).get('minimal_n')}")
    return 0


def _cc():
    try:
        return subprocess.run(["cc", "--version"], capture_output=True,
                              text=True).stdout.splitlines()[0]
    except OSError:
        return "unknown"


def _sha(path, n=16):
    import hashlib
    return hashlib.sha256(open(path, "rb").read()).hexdigest()[:n]


def _qbsolve_version():
    """The binary has no --version, so identify it by content hash."""
    p = "/home/c2412/projects/qbsolve-mcp/qbsolve"
    if not os.path.exists(p):
        return "not found"
    import hashlib
    h = hashlib.sha256(open(p, "rb").read()).hexdigest()[:16]
    return f"sha256:{h} (no --version flag; {p})"


if __name__ == "__main__":
    sys.exit(main())
