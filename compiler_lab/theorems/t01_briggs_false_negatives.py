#!/usr/bin/env python3
"""T01 -- Briggs coalescing is incomplete even on chordal interference graphs.

Predicate (re-derived inside the C oracle by cr_verdict):

    chordal(G),  u,v non-adjacent,  k := max(chi(G), chi(G/uv)),
    |N(u) union N(v)| >= k                        (Briggs REJECTS the copy),
    chi(G) <= k and chi(G/uv) <= k                (yet the merge is affordable).

The allocator therefore keeps a live copy it did not have to keep.  Two tiers are
reported because they cost different things:

    tier 1  Briggs rejects a safe merge           -> one lost coalescing
    tier 2  Briggs AND George reject it as well    -> the whole conservative
                                                     family loses it

Since G is chordal, cr_verdict takes the perfect-graph shortcut chi = omega, so a
sweep never backtracks: the predicate is polynomial per pair and the cost of the
search is the generator, not the colouring.

Usage:
    python3 t01_briggs_false_negatives.py --max-n 8 --time-budget 10
    python3 t01_briggs_false_negatives.py --max-n 14 --time-budget 3600 --resume
"""

from __future__ import annotations

import argparse
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from lablib import (Budget, FINDINGS, Oracle, TASK_T01, TASK_T01B,  # noqa: E402
                    attach_contraction,
                    fmt_edges, load_state, minimal_witness, new_doc, progress,
                    reverify, save, to_list, witness_dict)

THEOREM = "T01"
TITLE = ("Briggs' conservative coalescing test forbids merges the register file "
         "can still afford, on chordal interference graphs")
DEFAULT_OUT = os.path.join(FINDINGS, "T01_briggs_false_negatives.json")


def make_record(o, w, both_only, breaks_only=False):
    """CrWitness -> audited, deduplicated JSON record (None if filtered out)"""
    # under --breaks-chordal the stream is cr_scan task T01B, so the row is a
    # tier-0 witness; labelling it "T01" would claim a Briggs false negative the
    # native predicate never asked for
    rec = witness_dict(o, to_list(w.adj, w.n), w.n, w.u, w.v, w,
                       "T01b" if breaks_only else THEOREM)
    if both_only and not (rec["briggs_ok"] == 0 and rec["george_ok"] == 0):
        return None
    if breaks_only and not rec["breaks_chordal"]:
        return None
    attach_contraction(o, rec)
    rec["both_reject"] = int(rec["briggs_ok"] == 0 and rec["george_ok"] == 0)
    return rec


# Hard ceiling for the client-side-filter escalation below. The oracle keeps no
# heap state, so the cost of a big buffer is RAM in the caller: ~112 B/record.
CAP_CEILING = 1 << 18


def sweep(o, a, doc, bud):
    done = {r["n"] for r in doc["sweep"] if r.get("complete")} if a.resume else set()
    seen = ({r["mark"] for r in doc["witnesses"] if r.get("mark") is not None}
            if a.resume else set())
    if a.resume and not doc["witnesses"]:
        done = set()
    # oracle 1.3 has the chordality-breaking merge as its own predicate, so the
    # tier-0 filter is evaluated in C and the retained buffer is not wasted on
    # PEO-preserving merges. --both-reject stays a client-side filter.
    scan_task = TASK_T01B if a.breaks_chordal else TASK_T01
    for n in range(1, a.max_n + 1):
        if n in done:
            continue
        if bud.exhausted():
            doc["summary"]["stopped"] = f"time budget exhausted before n={n}"
            return False
        cap = a.cap
        starved = False
        scanned_pairs = 0
        # --slice-cap bounds the *whole size*, not one scan call: the escalation
        # loop below can re-enter cr_scan for the same n, and without a deadline
        # each attempt would get a fresh slice, so one size could still eat the run.
        deadline = (time.time() + a.slice_cap) if a.slice_cap > 0 else None
        while True:
            secs = bud.slice(a.slice, a.slice_cap)
            if deadline is not None:
                secs = min(secs, max(0.05, deadline - time.time()))
            rc, st, hits = o.scan(a.mode_i, n, scan_task, a.kmin, a.kmax,
                                  int(a.strict_only), cap, secs)
            if rc < 0:
                doc["summary"]["stopped"] = f"oracle error {rc} at n={n}"
                return False
            scanned_pairs += st.pairs
            # A client-side filter sees only the first `cap` raw hits, so a
            # truncated scan silently discards matching witnesses. Escalate the
            # buffer instead of reporting a filtered count that is really a
            # sampling artefact.
            if (a.both_reject and st.witnesses > cap and cap < CAP_CEILING
                    and not bud.exhausted()
                    and (deadline is None or time.time() < deadline)):
                starved = True
                cap = min(2 * cap, CAP_CEILING)
                continue
            break
        rows, fresh = [], set()
        raw_marks = set()          # distinct patterns among the raw prefix
        for w in hits:
            rec = make_record(o, w, a.both_reject, a.breaks_chordal)
            if rec is None:
                continue
            if rec["mark"] is not None:
                raw_marks.add(rec["mark"])
            mark = rec["mark"]
            if mark is not None:
                if mark in seen or mark in fresh:
                    continue          # same marked isomorphism type
                fresh.add(mark)
            rows.append(rec)
        new_raw = raw_marks - seen
        seen |= fresh
        # A time-truncated size yields rows whose canonical mark is unavailable,
        # so they bypass the isomorphism dedup above and would otherwise flood the
        # sample with one arbitrary size. Bound each size and spread the pick.
        unmarked = sum(1 for r in rows if r.get("mark") is None)
        sampled = False
        if a.per_n and len(rows) > a.per_n:
            step = len(rows) / a.per_n
            rows = [rows[int(i * step)] for i in range(a.per_n)]
            sampled = True
        doc["witnesses"].extend(rows)
        doc["audit"]["searched"] = doc["audit"].get("searched", 0) + scanned_pairs
        reverify(o, doc, rows, scan_task)
        doc["sweep"] = [r for r in doc["sweep"] if r["n"] != n] + [{
            "n": n,
            "graphs": st.graphs, "chordal": st.chordals, "pairs": st.pairs,
            "hits": st.witnesses, "tier2_hits": st.conservative,
            "breaks_chordal_pairs": st.breaks_chordal,
            "retained": len(rows), "truncated": st.witnesses > cap,
            "unmarked": unmarked, "spread_sampled": sampled,
            "distinct_raw_marks": len(raw_marks) or None,
            "new_raw_marks": len(new_raw),
            "prefix_only": bool(st.witnesses > cap),
            "cap_used": cap, "cap_escalated": starved,
            "chi_backtrack_nodes": st.chi_calls,
            "complete": bool(st.complete), "secs": round(st.secs, 3),
        }]
        progress(n, st.graphs, st.chordals, st.pairs, st.witnesses, st.secs,
                 (f"tier2={st.conservative} " if st.conservative else "") +
                 ("" if st.complete else "PARTIAL"))
        save(a.findings, doc)
        if rows and a.first_hit_stop:
            doc["summary"]["stopped"] = f"first hit at n={n} (--first-hit-stop)"
            return False
    return True


def summarise(o, doc, a):
    ws = [w for w in doc["witnesses"]
          if not a.both_reject or w["both_reject"]]
    rows = doc["sweep"]
    doc["summary"].update({
        "witnesses_recorded": len(ws),
        "tier2_recorded": sum(w["both_reject"] for w in ws),
        "breaks_chordal_recorded": sum(w["breaks_chordal"] for w in ws),
        "strict_chi_preserving": sum(w["strict"] for w in ws),
        "minimal_n": min((w["n"] for w in ws), default=None),
        "minimal_witness": minimal_witness(ws),
        "sweep_complete": all(r["complete"] and not r["truncated"] for r in rows),
        "predicate": (
            ("chordal(G) and G/uv is NOT chordal, evaluated by cr_scan task T01B "
             "(oracle >= 1.3); k = max(chi(G), chi(G/uv)) is recorded, not constrained"
             if a.breaks_chordal else
             "chordal(G) and |N(u) u N(v)| >= k and chi(G) <= k and "
             "chi(G/uv) <= k, with k = max(chi(G), chi(G/uv))")
            + (" and George rejects too" if a.both_reject else "")),
    })
    top = sorted(ws, key=lambda w: (w["n"], w["edges"], -w["slack"], w["mark"] or 0))
    doc["summary"]["smallest"] = [
        {"n": w["n"], "k": w["k"], "pair": [w["u"], w["v"]], "edges": w["edges"],
         "chi_g": w["chi_g"], "chi_c": w["chi_c"], "deg_union": w["deg_union"],
         "slack": w["slack"], "both_reject": w["both_reject"],
         "graph": fmt_edges([tuple(e) for e in w["edges"]])}
        for w in top[:a.top]]
    if doc["summary"]["minimal_n"] is not None:
        nmin = doc["summary"]["minimal_n"]
        r = next((x for x in rows if x["n"] == nmin), None)
        doc["summary"]["minimality"] = (
            f"no witness exists for n < {nmin}"
            if r and r["complete"] and not r["truncated"] and
            all(x["complete"] for x in rows if x["n"] < nmin)
            else f"search below n={nmin} was not completed")
    doc["status"] = ("complete" if doc["summary"]["sweep_complete"] and
                     "stopped" not in doc["summary"] else "partial")


def main():
    ap = argparse.ArgumentParser(description=TITLE)
    ap.add_argument("--max-n", type=int, default=8)
    ap.add_argument("--time-budget", type=float, default=0.0,
                    help="hard wall-clock cap in seconds (0 = unlimited)")
    ap.add_argument("--slice", type=float, default=3.0,
                    help="per-n time slice handed to the C sweep")
    ap.add_argument("--resume", action="store_true",
                    help="extend the existing artifact instead of overwriting")
    ap.add_argument("--mode", choices=["constructive", "exhaustive"],
                    default="constructive")
    ap.add_argument("--kmin", type=int, default=0)
    ap.add_argument("--kmax", type=int, default=0)
    ap.add_argument("--strict-only", action="store_true",
                    help="only merges with chi(G/uv) == chi(G)")
    ap.add_argument("--breaks-chordal", action="store_true",
                    help="tier 0: keep only merges whose contraction is NOT chordal"
                    )
    ap.add_argument("--both-reject", action="store_true",
                    help="tier 2: George's test must reject the merge as well")
    ap.add_argument("--cap", type=int, default=20000,
                    help="how many witnesses the C sweep may retain")
    ap.add_argument("--top", type=int, default=8, help="smallest witnesses to print")
    ap.add_argument("--slice-cap", type=float, default=0.0,
                    help="hard ceiling on the seconds one size may consume; 0 = no "
                         "ceiling (a big size then eats the whole budget)")
    ap.add_argument("--per-n", type=int, default=250,
                    help="max witness rows kept per size (0 = unlimited)")
    ap.add_argument("--first-hit-stop", action="store_true",
                    help="stop at the first n that yields a witness")
    ap.add_argument("--findings", default=DEFAULT_OUT)
    ap.add_argument("--quiet", action="store_true")
    a = ap.parse_args()
    a.mode_i = 0 if a.mode == "exhaustive" else 1
    if a.quiet:
        def _q(*_x, **_k):
            return None
        globals()["progress"] = _q

    os.makedirs(FINDINGS, exist_ok=True)
    o = Oracle()
    doc = load_state(a.findings) if a.resume else None
    if doc is None:
        doc = new_doc(THEOREM, TITLE, o.version(), {
            "max_n": a.max_n, "time_budget": a.time_budget, "mode": a.mode,
            "kmin": a.kmin, "kmax": a.kmax, "strict_only": a.strict_only,
            "both_reject": a.both_reject, "cap": a.cap, "per_n": a.per_n,
            "breaks_chordal": a.breaks_chordal, "slice": a.slice,
            "slice_cap": a.slice_cap, "findings": a.findings,
            # which cr_scan predicate filled the buffer: T01 with a client-side
            # tier-0 filter (oracle <=1.2) or the native T01B predicate (>=1.3)
            "scan_task": "T01B" if a.breaks_chordal else "T01",
        })
    if doc.get("witnesses"):
        print(f"[resume] {len(doc['witnesses'])} witnesses, "
              f"{len(doc['sweep'])} sizes already swept", flush=True)

    bud = Budget(a.time_budget)
    finished = sweep(o, a, doc, bud)
    doc["summary"]["elapsed_secs"] = round(bud.elapsed(), 3)
    doc["summary"]["oracle_version"] = o.version()
    summarise(o, doc, a)
    doc["summary"]["finished_all_sizes"] = bool(finished)
    save(a.findings, doc)

    s = doc["summary"]
    print(f"\nT01  {s['witnesses_recorded']} witnesses recorded, "
          f"minimal n = {s['minimal_n']}, tier2 = {s['tier2_recorded']}, "
          f"chordality-breaking = {s['breaks_chordal_recorded']}, "
          f"status = {doc['status']}")
    if s.get("minimality"):
        print(f"     {s['minimality']}")
    for w in s["smallest"]:
        print(f"  n={w['n']:<2} k={w['k']} pair={w['pair']} "
              f"|N(u)uN(v)|={w['deg_union']} chi_g={w['chi_g']} chi_c={w['chi_c']} "
              f"tier2={w['both_reject']}  G: {w['graph']}")
    print(f"artifact: {a.findings}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
