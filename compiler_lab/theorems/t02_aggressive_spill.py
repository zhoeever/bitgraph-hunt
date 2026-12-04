#!/usr/bin/env python3
"""T02 -- aggressive coalescing can force a spill that the input never needed.

Predicate (re-derived inside the C oracle by cr_verdict):

    chordal(G),  u,v non-adjacent,  k := chi(G),   chi(G/uv) > k.

In words: the interference graph fits in k registers, the copy pair (u,v) is not
blocked by an interference edge, and yet identifying the two live ranges raises
the chromatic number above the register budget.  An allocator that coalesces
blindly ("aggressive coalescing") has therefore manufactured a spill out of a
spill-free program: min_spill(G/uv, k) >= 1 while min_spill(G, k) = 0.

Two audits ride along with every recorded witness, because they are the parts a
reader will want to check without rerunning anything:

  briggs_blessed  = Briggs ACCEPTS the merge (|N(u)+N(v)| < k) and chi still
                    rises.  Expected 0: on a chordal graph omega(G/uv) <=
                    max(omega(G), |N(u)+N(v)| + 1), so the conservative test is
                    SOUND here.  A nonzero count would refute that lemma, which
                    is exactly why it is computed rather than assumed.
  george_blessed  = George's weaker test accepts it.  Nonzero counts here say
                    that the cheaper criterion really does bless fatal merges.

Usage:
    python3 t02_aggressive_spill.py --max-n 8 --time-budget 10
    python3 t02_aggressive_spill.py --max-n 14 --time-budget 3600 --resume
"""

from __future__ import annotations

import argparse
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from lablib import (Budget, FINDINGS, Oracle, TASK_T02, attach_contraction,  # noqa: E402
                    fmt_edges, load_state, masks, minimal_witness, new_doc,
                    progress, reverify, save, to_list, witness_dict)

THEOREM = "T02"
TITLE = ("coalescing a non-adjacent pair inside a chordal interference graph can "
         "raise chi above the register budget, forcing a spill")
DEFAULT_OUT = os.path.join(FINDINGS, "T02_aggressive_spill.json")


def make_record(o, w, a):
    rec = witness_dict(o, to_list(w.adj, w.n), w.n, w.u, w.v, w, THEOREM)
    rec["briggs_blessed"] = int(rec["briggs_ok"] == 1)
    rec["george_blessed"] = int(rec["george_ok"] == 1)
    rec["delta_chi"] = rec["chi_c"] - rec["chi_g"]
    if a.min_spill and rec["contracted_edges"] is None:
        attach_contraction(o, rec)
    if a.min_spill and rec["contracted_edges"]:
        cadj = masks([tuple(e) for e in rec["contracted_edges"]], rec["n"] - 1)
        sp, spmask, _ = o.min_spill(cadj, rec["k"], a.spill_slice, rec["n"] - 1)
        rec["min_spill_after"] = sp
        rec["spill_set"] = [i for i in range(rec["n"] - 1)
                           if (spmask >> i) & 1]
        rec["spill_exact"] = 1
    else:
        rec["min_spill_after"] = None
        rec["spill_set"] = None
        rec["spill_exact"] = 0
    return rec


def sweep(o, a, doc, bud):
    done = {r["n"] for r in doc["sweep"] if r.get("complete")} if a.resume else set()
    seen = ({r["mark"] for r in doc["witnesses"] if r.get("mark") is not None}
            if a.resume else set())
    if a.resume and not doc["witnesses"]:
        done = set()
    for n in range(1, a.max_n + 1):
        if n in done:
            continue
        if bud.exhausted():
            doc["summary"]["stopped"] = f"time budget exhausted before n={n}"
            return False
        rc, st, hits = o.scan(a.mode_i, n, TASK_T02, a.kmin, a.kmax,
                              0, a.cap, bud.slice(a.slice, a.slice_cap))
        if rc < 0:
            doc["summary"]["stopped"] = f"oracle error {rc} at n={n}"
            return False
        rows, fresh = [], set()
        raw_marks = set()          # distinct patterns within the raw prefix
        for w in hits:
            if a.min_k and w.k < a.min_k:
                continue
            rec = make_record(o, w, a)
            mark = rec["mark"]
            if mark is not None:
                raw_marks.add(mark)
            if mark is not None:
                if mark in seen or mark in fresh:
                    continue
                fresh.add(mark)
            rows.append(rec)
        new_raw = raw_marks - seen
        seen |= fresh
        # Rows at n > 8 carry no canonical mark (cr_canon_pair64 is defined for
        # n <= 8), so they bypass the dedup above; without a per-size budget one
        # large size would dominate the recorded sample. Spread-sample instead.
        unmarked = sum(1 for r in rows if r["mark"] is None)
        sampled = False
        if a.per_n and len(rows) > a.per_n:
            step = len(rows) / a.per_n
            rows = [rows[int(i * step)] for i in range(a.per_n)]
            sampled = True
        doc["witnesses"].extend(rows)
        doc["audit"]["searched"] = doc["audit"].get("searched", 0) + st.pairs
        reverify(o, doc, rows, TASK_T02)
        doc["sweep"] = [r for r in doc["sweep"] if r["n"] != n] + [{
            "n": n,
            "graphs": st.graphs, "chordal": st.chordals, "pairs": st.pairs,
            "hits": st.witnesses,
            "briggs_blessed_hits": sum(r["briggs_blessed"] for r in rows),
            "retained": len(rows), "truncated": st.witnesses > a.cap,
            "unmarked": unmarked, "spread_sampled": sampled,
            "distinct_raw_marks": len(raw_marks) or None,
            "new_raw_marks": len(new_raw),
            "prefix_only": bool(st.witnesses > a.cap),
            "chi_backtrack_nodes": st.chi_calls,
            "complete": bool(st.complete), "secs": round(st.secs, 3),
        }]
        progress(n, st.graphs, st.chordals, st.pairs, st.witnesses, st.secs,
                 ("briggs-blessed=%d " %
                  sum(r["briggs_blessed"] for r in rows)) +
                 ("" if st.complete else "PARTIAL"))
        save(a.findings, doc)
        if rows and a.first_hit_stop:
            doc["summary"]["stopped"] = f"first hit at n={n} (--first-hit-stop)"
            return False
    return True


def summarise(o, doc, a):
    ws = doc["witnesses"]
    rows = doc["sweep"]
    doc["summary"].update({
        "witnesses_recorded": len(ws),
        'breaks_chordal_recorded': sum(1 for w in ws if w.get('breaks_chordal')),
        "minimal_n": min((w["n"] for w in ws), default=None),
        "minimal_witness": minimal_witness(ws),
        "briggs_blessed": sum(w["briggs_blessed"] for w in ws),
        "george_blessed": sum(w["george_blessed"] for w in ws),
        "max_delta_chi": max((w["delta_chi"] for w in ws), default=None),
        "spill_after_exact": sum(w["spill_exact"] for w in ws),
        "max_spill_after": max((w["min_spill_after"] or 0 for w in ws), default=None),
        "sweep_complete": all(r["complete"] and not r["truncated"] for r in rows),
        "predicate": "chordal(G), u,v non-adjacent, k = chi(G), chi(G/uv) > k",
    })
    if doc["summary"]["briggs_blessed"] == 0 and ws:
        doc["summary"]["soundness"] = (
            "Briggs never blessed a spill-forcing merge in this sweep: consistent "
            "with omega(G/uv) <= max(omega(G), |N(u) u N(v)| + 1) on chordal G")
    if doc["summary"]["minimal_n"] is not None:
        nmin = doc["summary"]["minimal_n"]
        doc["summary"]["minimality"] = (
            f"no spill-forcing merge exists for n < {nmin}"
            if all(x["complete"] and not x["truncated"] for x in rows
                   if x["n"] <= nmin) else f"search up to n={nmin} incomplete")
    top = sorted(ws, key=lambda w: (w["n"], w["edges"], -w["delta_chi"],
                                    w["mark"] or 0))
    doc["summary"]["smallest"] = [
        {"n": w["n"], "k": w["k"], "pair": [w["u"], w["v"]], "edges": w["edges"],
         "chi_g": w["chi_g"], "chi_c": w["chi_c"], "delta_chi": w["delta_chi"],
         "min_spill_after": w["min_spill_after"],
         "briggs_blessed": w["briggs_blessed"], "george_blessed": w["george_blessed"],
         "graph": fmt_edges([tuple(e) for e in w["edges"]])}
        for w in top[:a.top]]
    doc["status"] = ("complete" if doc["summary"]["sweep_complete"] and
                     "stopped" not in doc["summary"] else "partial")


def main():
    ap = argparse.ArgumentParser(description=TITLE)
    ap.add_argument("--max-n", type=int, default=8)
    ap.add_argument("--time-budget", type=float, default=0.0,
                    help="hard wall-clock cap in seconds (0 = unlimited)")
    ap.add_argument("--slice-cap", type=float, default=0.0,
                    help="hard ceiling on the seconds one size may consume; 0 = no "
                         "ceiling (a big size then eats the whole budget)")
    ap.add_argument("--slice", type=float, default=3.0,
                    help="per-n time slice handed to the C sweep")
    ap.add_argument("--spill-slice", type=float, default=1.0,
                    help="time slice for the exact min-spill computation per witness")
    ap.add_argument("--resume", action="store_true")
    ap.add_argument("--mode", choices=["constructive", "exhaustive"],
                    default="constructive")
    ap.add_argument("--kmin", type=int, default=0)
    ap.add_argument("--kmax", type=int, default=0)
    ap.add_argument("--min-k", type=int, default=0,
                    help="ignore witnesses with fewer than this many registers")
    ap.add_argument("--no-min-spill", dest="min_spill", action="store_false",
                    help="skip the exact spill count (faster, less informative)")
    ap.set_defaults(min_spill=True)
    ap.add_argument("--cap", type=int, default=20000)
    ap.add_argument("--top", type=int, default=8)
    ap.add_argument("--per-n", type=int, default=250,
                    help="max witness rows kept per size (0 = unlimited)")
    ap.add_argument("--first-hit-stop", action="store_true")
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
            "scan_task": "T02", "cr_task": 2,
            "kmin": a.kmin, "kmax": a.kmax, "min_k": a.min_k,
            "min_spill": a.min_spill, "cap": a.cap, "per_n": a.per_n,
            "slice": a.slice, "slice_cap": a.slice_cap,
            "spill_slice": a.spill_slice, "findings": a.findings,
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
    print(f"\nT02  {s['witnesses_recorded']} witnesses recorded, minimal n = "
          f"{s['minimal_n']}, Briggs-blessed = {s['briggs_blessed']}, "
          f"George-blessed = {s['george_blessed']}, status = {doc['status']}")
    if s.get("minimality"):
        print(f"     {s['minimality']}")
    if s.get("soundness"):
        print(f"     {s['soundness']}")
    for w in s["smallest"]:
        print(f"  n={w['n']:<2} k={w['k']} pair={w['pair']} chi {w['chi_g']}->"
              f"{w['chi_c']} spills={w['min_spill_after']} "
              f"briggs={w['briggs_blessed']} george={w['george_blessed']}  "
              f"G: {w['graph']}")
    print(f"artifact: {a.findings}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
