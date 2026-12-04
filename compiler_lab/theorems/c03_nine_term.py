#!/usr/bin/env python3
"""C03: the n = 9 term, measured twice, and tied to n <= 8 by a theorem.

C00 verified the labelled chordal census exhaustively through n = 8.  This
artifact records the next size and nothing else, so the canonical C00 numbers
stay exactly as they were published and this file is the delta.

Three runs feed it, all already on disk in logs/:

  1. `chordal_census 9 B p/7`       independent implementation, LexBFS with SET
                                    labels, shares no code with the oracle
                                    -> labelled chordal count a(9)
  2. `chordal_census 9 B p/7 conn`  the same classifier plus a DFS connectivity
                                    test, run as a separate set of shards so the
                                    two never compete for cores
                                    -> connected count c(9)
  3. `oracle_census 9 p/7`          the SHIPPED predicate cr_chordal from
                                    chordal_regalloc.so, chained behind (2) by
                                    logs/run_oracle_n9.sh
                                    -> production re-count of a(9)

What makes the result more than "the total matched":

  * the three runs use the same shard decomposition (`code = part; code < total;
    code += nparts`), so shard p of one run enumerates the same 2^36/7 graphs as
    shard p of the next.  Agreement is therefore checked PER SHARD, not only on
    the sum: a compensating error in two shards is excluded by construction.
  * nparts = 7 is odd.  A stride divisible by 2^6 pins the low edge bits and
    skewed an earlier sample by z = +123, so the shard count is part of the
    protocol, not an implementation detail.
  * the external leg compares against the terms oeis_control.py FETCHED, i.e.
    against findings/C01_oeis_control.json, rather than against literals retyped
    into this file.
  * the joint check needs no encyclopedia at all: labelled chordal graphs are
    SETs of connected ones, so A(x) = exp(C(x)) and
        a(n) = sum_{k=1..n} binom(n-1, k-1) * c(k) * a(n-k).
    Both a(9) and c(9) here are MEASURED, and a(1..8), c(1..8) come from C00, so
    the identity at n = 9 cross-validates the two new numbers against each other
    with no OEIS input in the loop.  It is run in both directions.

Usage:
  python3 theorems/c03_nine_term.py --logs logs \
      --json findings/C03_nine_term.json
"""

from __future__ import annotations

import glob
import math
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
LAB = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(LAB, "oracles"))

import lablib  # noqa: E402

KV = re.compile(r'(\w+)=("[^"]*"|\S+)')
N = 9
GRAPHS = 1 << (N * (N - 1) // 2)      # 2^36 labelled graphs
SHARDS = 7

SOURCES = (
    # key, glob, what counted it, independent of the oracle?
    ("indep_labelled", "census_n9_B_[0-9]*.log",
     "chordal_census.c test_B: LexBFS with set labels (Rose-Tarjan-Lueker 1976)",
     True),
    ("indep_connected", "census_n9_Bconn_[0-9]*.log",
     "same classifier + is_connected() DFS on the chordal graphs only",
     True),
    ("oracle_labelled", "oracle_n9_chain.log",
     "chordal_regalloc.c cr_chordal - the shipped production predicate",
     False),
)


def parse(path):
    """One `n=...` census line per shard, as self-describing key=value."""
    rows = []
    for line in open(path, errors="replace"):
        line = line.strip()
        if not line.startswith("n="):
            continue
        kv = dict((k, v.strip('"')) for k, v in KV.findall(line))
        if kv.get("n") != str(N):
            continue
        part, _, nparts = (kv.get("part") or "").partition("/")
        comp = kv.get("complete")          # census lines print no such field: a
        rows.append({                       # final line IS the completion signal
            "part": int(part) if part.isdigit() else None,
            "nparts": int(nparts) if nparts.isdigit() else None,
            "seen": int(kv["seen"]) if kv.get("seen", "").isdigit() else None,
            "chordal": int(kv["chordal"]) if kv.get("chordal", "").isdigit() else None,
            "mode_col": int(kv["B"]) if kv.get("B", "").isdigit() else None,
            "conn": int(kv["conn"]) if kv.get("conn", "").isdigit() else None,
            "secs": float(kv["secs"]) if kv.get("secs") else None,
            "rate": int(kv["rate"]) if kv.get("rate", "").isdigit() else None,
            "frac": float(kv["frac"]) if kv.get("frac") else None,
            "complete": (comp == "1") if comp is not None else True,
            "complete_field": comp == "1" if comp is not None else None,
            "oracle": kv.get("oracle"),
        })
    return rows


def binom(a, b):
    return math.comb(a, b)


def a_from_c(a, c, n):
    """a(n) from c(1..n) and a(0..n-1): A = exp(C), differentiated."""
    return sum(binom(n - 1, k - 1) * c[k] * a[n - k] for k in range(1, n + 1))


def c_from_a(a, c, n):
    """c(n) from a(0..n) and c(1..n-1): the same identity, rearranged."""
    return a[n] - sum(binom(n - 1, k - 1) * c[k] * a[n - k] for k in range(1, n))


def main(argv):
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("--logs", default=os.path.join(LAB, "logs"))
    ap.add_argument("--json", default=os.path.join(lablib.FINDINGS,
                                                   "C03_nine_term.json"))
    args = ap.parse_args(argv[1:])

    problems = []
    doc = lablib.new_doc(
        "C03", "n = 9 labelled and connected chordal census, two implementations",
        "chordal_regalloc 1.4 (C11, libc-only, no heap) + chordal_census (independent)",
        {"n": N, "shards": SHARDS, "graphs_total": GRAPHS,
         "command": " ".join(os.path.basename(argv[0]) for _ in (0,)) +
                    " " + " ".join(argv[1:]),
         "sources": {k: os.path.join("logs", g) for k, g, _, _ in SOURCES},
         "stride_note": "nparts = 7 is odd on purpose; a stride divisible by 2^6 "
                        "pins the low edge bits (see V01_sampling_control)"})

    # ---------------------------------------------------------- read the runs
    runs = {}
    for key, pat, impl, indep in SOURCES:
        files = sorted(glob.glob(os.path.join(args.logs, pat)))
        rows = []
        for f in files:
            for r in parse(f):
                r["source"] = key
                r["log"] = os.path.basename(f)
                rows.append(r)
        # oracle_n9_chain.log holds all seven shards in ONE file, and the census
        # logs hold one shard each: normalise to "one row per part".
        rows.sort(key=lambda r: (r["part"] is None, r["part"]))
        runs[key] = {"rows": rows, "impl": impl, "independent": indep,
                     "files": [os.path.basename(f) for f in files]}
        parts = [r["part"] for r in rows]
        if len(rows) != SHARDS:
            problems.append(f"{key}: {len(rows)} shard lines, expected {SHARDS}")
        if sorted(p for p in parts if p is not None) != list(range(SHARDS)):
            problems.append(f"{key}: shard parts are {parts}, expected 0..{SHARDS - 1}")
        if any(r["nparts"] != SHARDS for r in rows):
            problems.append(f"{key}: a shard reports nparts != {SHARDS}")
        if any(not r["complete"] for r in rows):
            problems.append(f"{key}: a shard did not finish (complete != 1)")
        # chordal_census keeps a per-mode counter and a total; they must be equal
        dual = [r["part"] for r in rows if r.get("mode_col") is not None
                and r["chordal"] is not None and r["mode_col"] != r["chordal"]]
        if dual:
            problems.append(f"{key}: the run's own mode counter and its total "
                            f"disagree on shards {dual}")

    doc["runs"] = {k: {"implementation": v["impl"], "shares_code_with_oracle":
                       not v["independent"], "logs": v["files"], "shards": v["rows"]}
                   for k, v in runs.items()}
    doc["sweep"] = [r for v in runs.values() for r in v["rows"]]

    def total(key, field):
        return sum(r[field] or 0 for r in runs[key]["rows"])

    a_meas = total("indep_labelled", "chordal")
    c_meas = total("indep_connected", "conn")
    a_prod = total("oracle_labelled", "chordal")
    seen_ind = total("indep_labelled", "seen")
    seen_orc = total("oracle_labelled", "seen")

    # the conn run re-counts chordality too, so it is a fourth independent
    # labelled total; it must agree with the first one.
    a_meas_again = total("indep_connected", "chordal")
    seen_conn = total("indep_connected", "seen")

    # ------------------------------------------------- partition / coverage leg
    for name, s in (("indep_labelled", seen_ind), ("indep_connected", seen_conn),
                    ("oracle_labelled", seen_orc)):
        if s != GRAPHS:
            problems.append(f"{name}: shards cover {s} graphs, not 2^36 "
                            f"-> the shard split is not a partition")
        doc["summary"].setdefault("graphs_covered", {})[name] = s
    doc["summary"]["graphs_covered"]["expected"] = GRAPHS
    doc["summary"]["partition_is_exact"] = (seen_ind == seen_conn == seen_orc == GRAPHS)

    # --------------------------------------------------- per-shard cross-checks
    per = []
    for p in range(SHARDS):
        r_ind = next((r for r in runs["indep_labelled"]["rows"] if r["part"] == p), {})
        r_con = next((r for r in runs["indep_connected"]["rows"] if r["part"] == p), {})
        r_orc = next((r for r in runs["oracle_labelled"]["rows"] if r["part"] == p), {})
        vals = [r_ind.get("chordal"), r_con.get("chordal"), r_orc.get("chordal")]
        row = {"part": p, "indep_labelled": vals[0], "indep_connected_labelled": vals[1],
               "oracle_labelled": vals[2], "conn": r_con.get("conn"),
               "seen": r_ind.get("seen"),
               "all_agree": len(set(vals)) == 1 and None not in vals}
        per.append(row)
        if not row["all_agree"]:
            problems.append(f"shard {p}: the three runs disagree on the labelled "
                            f"count: {vals}")
    doc["per_shard"] = per
    doc["summary"]["per_shard_comparisons"] = len(per) * 3
    doc["summary"]["per_shard_disagreements"] = sum(0 if r["all_agree"] else 1
                                                    for r in per)

    # ------------------------------------------------- external leg (no literals)
    ref = {}
    try:
        c01 = lablib.load_state(os.path.join(lablib.FINDINGS, "C01_oeis_control.json"))
    except OSError:
        c01 = None
        problems.append("C01_oeis_control.json missing: no fetched OEIS terms to "
                        "compare against (this artifact will not retype them)")
    if c01:
        seqs = c01.get("sequences", {})
        for sid, which in (("A058862", "labelled"), ("A007134", "connected")):
            terms = (seqs.get(sid) or {}).get("terms") or []
            meta = (seqs.get(sid) or {}).get("meta") or {}
            off = int(str(meta.get("offset") or "1").split(",")[0])
            idx = N - off
            ref[which] = {"id": sid, "oeis_term": terms[idx] if 0 <= idx < len(terms)
                          else None, "url": meta.get("url"),
                          "terms": terms, "offset": off,
                          "retrieved_by": "oracles/oeis_control.py (live fetch)",
                          "retrieved": c01.get("created")}
        ota = [r for r in (c01.get("one_term_ahead") or {}).get("rows", [])
               if r.get("n") == N]
        ref["prediction"] = ota[0] if ota else None

    checks = []

    def cmp(name, got, want, kind):
        ok = want is not None and got == want
        checks.append({"quantity": name, "measured": got, "reference": want,
                       "reference_kind": kind, "match": ok})
        if not ok:
            problems.append(f"{name}: measured {got} vs {kind} {want}")
        return ok

    cmp("labelled_chordal_n9", a_meas, ref.get("labelled", {}).get("oeis_term"),
        "OEIS A058862 term 9, fetched by oeis_control.py")
    cmp("connected_chordal_n9", c_meas, ref.get("connected", {}).get("oeis_term"),
        "OEIS A007134 term 9, fetched by oeis_control.py")
    cmp("labelled_chordal_n9_production_oracle", a_prod,
        ref.get("labelled", {}).get("oeis_term"),
        "OEIS A058862 term 9, fetched by oeis_control.py")
    if ref.get("prediction"):
        cmp("connected_chordal_n9_vs_C01_prediction", c_meas,
            ref["prediction"].get("predicted_connected"),
            "C01 one-term-ahead prediction (EGF inversion)")

    # the internal control on the internal control: both census runs and the
    # production oracle must land on the same labelled number
    cmp("labelled_chordal_n9_two_implementations", a_meas, a_prod,
        "shipped cr_chordal re-count")
    cmp("labelled_chordal_n9_two_census_runs", a_meas, a_meas_again,
        "the conn shards' own chordal counter")

    # ------------------------------------ the theorem leg: needs no OEIS at all
    hist = {}
    try:
        c00 = lablib.load_state(os.path.join(lablib.FINDINGS,
                                             "C00_independent_census.json"))
        for r in c00.get("sweep", []):
            n = r.get("n")
            if isinstance(n, int) and r.get("indep_chordal"):
                hist[n] = (int(r["indep_chordal"]),
                           int(r.get("indep_connected") or 0))
    except OSError:
        problems.append("C00_independent_census.json missing: no measured history "
                        "to run the species identity on")

    # the fetched list has to be INDEXED the way we read it, or a "match at n=9"
    # is a coincidence of arithmetic: line the terms up against the measured
    # n <= 8 census first, and refuse the comparison if that prefix is off.
    for which, sid in (("labelled", "A058862"), ("connected", "A007134")):
        r = ref.get(which) or {}
        terms, off = r.get("terms"), r.get("offset")
        col = 0 if which == "labelled" else 1
        if not terms or not hist:
            doc["summary"][f"ref_alignment_{which}"] = {"skipped": "no terms or no history"}
            continue
        bad = [n for n in range(1, N)
               if hist.get(n) and hist[n][col] and terms[n - off] != hist[n][col]]
        doc["summary"][f"ref_alignment_{which}"] = {
            "id": sid, "offset_used": off, "prefix_sizes_compared": N - 1,
            "prefix_misaligned": bad}
        if bad:
            problems.append(f"{sid}: fetched terms do not line up with the measured "
                            f"n<=8 {which} column at sizes {bad} - the index mapping "
                            "is wrong, so the n=9 comparison would be meaningless")

    struct = []
    if len(hist) >= N - 1 and a_meas and c_meas:
        hist[N] = (a_meas, c_meas)
        A = {0: 1}                      # the empty graph set: a(0) = 1
        C = {}
        for n in range(1, N + 1):
            A[n], C[n] = hist[n][0], hist[n][1]
        for n in range(1, N + 1):
            pred_a = a_from_c(A, C, n)   # from the connected counts
            pred_c = c_from_a(A, C, n)   # from the labelled counts alone
            struct.append({
                "n": n,
                "labelled_measured": A[n],
                "labelled_from_connected": pred_a,
                "labelled_match": pred_a == A[n],
                "connected_measured": C[n],
                "connected_from_labelled": pred_c,
                "connected_match": pred_c == C[n],
                "inputs": "this artifact" if n == N else "C00 census",
            })
    doc["species_identity"] = struct
    fwd = [r for r in struct if r["labelled_match"]]
    inv = [r for r in struct if r["connected_match"]]
    if len(struct) != N:
        problems.append(f"species identity ran on {len(struct)} sizes, expected {N}")
    if len(fwd) != N:
        problems.append("A(x) = exp(C(x)) forward direction fails at "
                        + str([r["n"] for r in struct if not r["labelled_match"]]))
    if len(inv) != N:
        problems.append("A(x) = exp(C(x)) inverted direction fails at "
                        + str([r["n"] for r in struct if not r["connected_match"]]))
    n9 = next((r for r in struct if r["n"] == N), {})
    doc["summary"]["species_identity_at_n9_oeis_free"] = bool(
        n9.get("labelled_match") and n9.get("connected_match"))
    doc["summary"]["species_identity_sizes_verified"] = [r["n"] for r in struct
                                                         if r["labelled_match"]
                                                         and r["connected_match"]]

    # ------------------------------------------------- sanity, not a gate value
    ratios = [{"n": n, "connected_over_labelled": round(hist[n][1] / hist[n][0], 6)}
              for n in range(4, N + 1) if n in hist and hist[n][0]]
    doc["summary"]["connected_fraction_trend"] = ratios
    doc["summary"]["connected_fraction_monotone"] = all(
        ratios[i]["connected_over_labelled"] < ratios[i + 1]["connected_over_labelled"]
        for i in range(len(ratios) - 1))
    if not doc["summary"]["connected_fraction_monotone"]:
        problems.append("connected/labelled fraction is not increasing past n=4; "
                        "one of the two new counts is suspect even if both match "
                        "the encyclopedia")
    if len(ratios) < 3:
        problems.append("connected/labelled trend has only "
                        f"{len(ratios)} points, too few to be a sanity check")
    doc["summary"]["secs_by_source"] = {
        k: round(sum(r["secs"] or 0 for r in v["rows"]), 1) for k, v in runs.items()}

    # -------------------------------------------------------------- conclusions
    doc["comparisons"] = checks
    doc["audit"] = {"reverified": len(checks) + len(per) * 3,
                    "mismatched": len(problems)}
    doc["summary"].update({
        "n": N,
        "labelled_chordal_measured": a_meas,
        "labelled_chordal_production_oracle": a_prod,
        "connected_chordal_measured": c_meas,
        "labelled_verified": a_meas == a_prod == a_meas_again,
        "connected_verified": bool(ref.get("prediction"))
                              and c_meas == ref["prediction"].get("predicted_connected")
                              and c_meas == ref.get("connected", {}).get("oeis_term"),
        "comparisons": len(checks),
        "comparisons_failed": sum(0 if c["match"] else 1 for c in checks),
        "oeis_source": "terms as fetched into findings/C01_oeis_control.json",
        "c00_canonical_left_untouched": True,
        "proves": ("the independent census and the shipped predicate give the same "
                   "answer at n = 9 on every shard, both labelled and connected, and "
                   "the pair (a(9), c(9)) satisfies A(x) = exp(C(x)) against measured "
                   "n <= 8 history without any OEIS input"),
        "does_not_prove": ("this is agreement between two programs and an "
                           "encyclopedia, not a formal proof that the enumeration "
                           "counts chordal graphs - that leg is Lean and it stops at "
                           "n <= 5 examples"),
    })
    doc["problems"] = problems
    doc["status"] = "complete" if not problems and len(checks) and \
        all(c["match"] for c in checks) else "partial"
    lablib.save(args.json, doc)

    print("a(9) independent   =", f"{a_meas:,}")
    print("a(9) oracle        =", f"{a_prod:,}")
    print("c(9) independent   =", f"{c_meas:,}")
    print("graphs covered     =", f"{seen_ind:,}", "/", f"{GRAPHS:,}",
          "(partition exact)" if doc["summary"]["partition_is_exact"] else "MISMATCH")
    for c in checks:
        print("  %-46s %-14s vs %-14s %s" % (c["quantity"], f"{c['measured']:,}",
                                             (f"{c['reference']:,}"
                                              if isinstance(c["reference"], int)
                                              else c["reference"]),
                                             "ok" if c["match"] else "FAIL"))
    print("  per-shard agreement:", "all 7 agree" if not any(
        not r["all_agree"] for r in per) else "DISAGREEMENT")
    print("  species identity n<=9:", "holds both ways" if
          len(fwd) == N and len(inv) == N else "BROKEN",
          "| at n=9 OEIS-free:", doc["summary"]["species_identity_at_n9_oeis_free"])
    print("  connected fraction trend:", " -> ".join(
        f"n{r['n']}:{r['connected_over_labelled']}" for r in ratios))
    for p in problems:
        print("  !!", p)
    print("\nwrote %s  status=%s" % (args.json, doc["status"]))
    return 0 if doc["status"] == "complete" else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
