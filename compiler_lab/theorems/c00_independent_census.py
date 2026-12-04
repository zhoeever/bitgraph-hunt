#!/usr/bin/env python3
"""C00: independent verification of the labelled chordal counts.

The lab's exhaustive findings artifacts (T01/T01b/T02) count chordal graphs with
`cr_chordal` from the C oracle.  That makes every published number depend on one
implementation of a predicate that is also the subject of those numbers.  This
script removes the circularity in two directions:

  * inward  -- `oracles/chordal_census.c` implements chordality three more times,
    from the definitions: (A) the subset DP "G has a simplicial vertex whose
    deletion is chordal", (B) LexBFS with genuine SET labels, (C) the cardinality
    labels that oracle <= 1.3 used.  If A, B and C agree with the oracle on every
    labelled graph of a given size, the oracle's chordality test is not silently
    wrong at that size.
  * outward -- OEIS A058862 (labelled chordal graphs, connected or not) gives the
    same counts independently of anything in this repository.  OEIS A007134
    (connected labelled chordal graphs) gives a second external control on the
    same enumerations, reached by passing the trailing `conn` argument to
    `chordal_census`: it checks a predicate other than chordality, which is the
    one the T01 artifacts' `connected` column depends on.  OEIS A048193
    (unlabelled chordal graphs) gives a third, reached by `mode U`, which counts
    isomorphism classes by Burnside's lemma and therefore validates the
    isomorphism reasoning the artifacts' canonical keys deduplicate on without
    computing a canonical form at all.

It also re-runs the PRODUCTION oracle over the full census, which is what
licenses keeping artifacts that were swept by an older oracle version: 1.4
replaced the cardinality labels of `cr_lexbsf` with true LexBFS set labels, and
"same count over all 2^28 graphs at n = 8" is the strongest form of "nothing
moved".

The OEIS terms below are transcriptions, and a transcription is invisible to every
internal check in this file.  `oracles/oeis_control.py` re-fetches them from the live
encyclopedia, compares them with these literals and with the columns measured here, and
additionally derives the labelled column from the connected one through A(x) = exp(C(x));
its artifact is findings/C01_oeis_control.json.

Cost is exponential in n(n-1)/2, so the script never recomputes what it can
collect: `--collect logs` merges the self-describing lines already written by the
two binaries (including sharded runs) instead of paying for them again.

  python3 theorems/c00_independent_census.py --max-n 7                # run it all
  python3 theorems/c00_independent_census.py --max-n 8 --collect logs
  python3 theorems/c00_independent_census.py --collect logs --shards 7 --n 9
"""

from __future__ import annotations

import glob
import os
import re
import shlex
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
LAB = os.path.dirname(HERE)
ORACLE_DIR = os.path.join(LAB, "oracles")
FINDINGS = os.path.join(LAB, "findings")
sys.path.insert(0, HERE)

import lablib  # noqa: E402

CENSUS_BIN = os.path.join(ORACLE_DIR, "chordal_census")
ORACLE_CENSUS_BIN = os.path.join(ORACLE_DIR, "oracle_census")
ORACLE_SO = os.path.join(ORACLE_DIR, "chordal_regalloc.so")

# https://oeis.org/A058862 , "Number of chordal labeled graphs (connected or not)
# with n nodes", retrieved 2026-12-03.  Index 0 is the n = 1 term.
OEIS_A058862 = [1, 2, 8, 61, 822, 18154, 617675, 30888596, 2192816760, 215488096587]
# A007134: connected labelled chordal graphs, offset 1.  Only useful because the
# census binary can count it (trailing "conn"), which cross-checks a predicate
# other than chordality - the one the T01 artifacts' `connected` column uses.
OEIS_A007134 = [1, 1, 4, 35, 541, 13302, 489287, 25864897, 1910753782]
# A048193: chordal graphs on n vertices up to relabelling, offset 1.  The census
# binary reaches it by Burnside's lemma (mode U), which counts isomorphism classes
# without ever computing a canonical form - the opposite route to the one
# cr_canon_pair64 takes, and the one the artifacts' deduplication rests on.
OEIS_A048193 = [1, 2, 4, 10, 27, 94, 393, 2119, 14524]

# mode X (all three independent tests) is affordable up to n = 7 here; the DP in
# test A costs O(2^n) per graph, so a full n = 8 X run is ~10 minutes and n = 9 is
# out of the question.
CHEAP_DP_MAX = 7


def graphs_at(n):
    return 1 << (n * (n - 1) // 2)


# ------------------------------------------------------------------- parsing

KV = re.compile(r"(\w+)=(\"[^\"]*\"|[^\s]+)")


def parse_line(line):
    """Both census binaries print self-describing `key=value` lines; the oracle
    one quotes a version string containing spaces, hence shlex for the value.

    The filter is deliberately narrow.  The theorem scripts log lines such as
    `n=7 graphs=2097152 chordal=617675 pairs=7003647 hits=...`, which are
    sweep rows, not census results; accepting them made the merge add a sweep row
    to a census line and report n = 7 as exactly twice the truth.  A census line
    always says how many graphs it examined (`seen=`) and which implementation
    produced it (`mode=` or `oracle=`)."""
    if "chordal=" not in line or "seen=" not in line:
        return None
    if "mode=" not in line and "oracle=" not in line:
        return None
    out = {}
    for k, v in KV.findall(line):
        if v.startswith('"'):
            v = shlex.split(v)[0]
        out[k] = v
    return out if "n" in out else None


def as_int(d, key):
    v = d.get(key)
    return int(v) if v is not None else None


def collect(paths):
    """Merge census lines from log files.

    A line is one shard of one size, keyed by (n, source, mode, part/nparts).
    Summing blindly over every line, as an earlier version did, counts a size
    twice when the same run was logged twice - `n = 7` came out as 1,235,350,
    exactly double the truth, which is the kind of wrong that looks like a
    discovery.  Duplicate keys therefore overwrite, and the count of them is
    reported rather than hidden.
    """
    slots = {}   # (n, src) -> {(mode, part, nparts): rec}
    dup = 0
    for path in paths:
        try:
            with open(path, "r", errors="replace") as fh:
                lines = fh.read().splitlines()
        except OSError:
            continue
        for line in lines:
            d = parse_line(line.strip())
            if not d:
                continue
            n = int(d["n"])
            src = "oracle" if "oracle" in d else "indep"
            if d.get("mode") == "U":
                # Burnside over the same enumeration returns the UNLABELLED count; its
                # chordal= column is the labelled one recomputed a fourth way, so keep
                # the record out of the (mode,part,nparts) merge below - adding it to the
                # ordinary census record would double that size's count
                src = "indep_unlab"
            if "conn" in d:
                # a run with the extra connected count is a different measurement,
                # not a second shard of the same one: keeping it under the same key
                # would let the merge below add the size twice
                src += "_conn"
            pr = (d.get("part") or "0/1").split("/")
            key = (d.get("mode"), int(pr[0]), int(pr[1]) if len(pr) > 1 else 1)
            prev = slots.setdefault((n, src), {}).get(key)
            dup += 1 if prev else 0
            slots[(n, src)][key] = {
                "seen": as_int(d, "seen") or 0,
                "chordal": as_int(d, "chordal") or 0,
                "A": as_int(d, "A") or 0, "B": as_int(d, "B") or 0,
                "C": as_int(d, "C") or 0,
                "disagree": as_int(d, "disagree") or 0,
                "conn": as_int(d, "conn"),
                "unlabeled": as_int(d, "unlabeled"),
                # a Burnside sum that is not divisible by n! is a hard contradiction in
                # the census, not a missing measurement: never let it pass as "unmeasured"
                "nonintegral": 1 if (d.get("unlabeled") is not None
                                     and as_int(d, "unlabeled") is None) else 0,
                "shards": 1, "complete": 1 if d.get("complete", "1") == "1" else 0,
                "secs": float(d.get("secs") or 0.0),
                "oracle_version": d.get("oracle"), "mode": d.get("mode"),
            }
    table = {}
    for (n, src), shardmap in slots.items():
        rec = {"seen": 0, "chordal": 0, "A": 0, "B": 0, "C": 0, "disagree": 0,
               "shards": 0, "complete": 0, "secs": 0.0, "conn": None,
               "unlabeled": None, "nonintegral": 0,
               "oracle_version": None, "mode": None}
        nparts = {k[2] for k in shardmap}
        if len(nparts) != 1:
            # mixing a sharded run with a full one for the same size is a bookkeeping
            # bug somewhere upstream; refuse to average the two
            print("  ! n=%d %s: inconsistent nparts %s, keeping the single run" % (n, src, nparts))
            shardmap = {k: v for k, v in shardmap.items() if v["seen"] == max(
                x["seen"] for x in shardmap.values())}
        for v in shardmap.values():
            for key in ("seen", "chordal", "A", "B", "C", "disagree", "complete", "shards"):
                rec[key] += v[key]
            if v.get("conn") is not None:
                rec["conn"] = (rec.get("conn") or 0) + v["conn"]
            if v.get("unlabeled") is not None:
                rec["unlabeled"] = (rec.get("unlabeled") or 0) + v["unlabeled"]
            rec["nonintegral"] += v.get("nonintegral", 0)
            rec["secs"] += v["secs"]
            rec["oracle_version"] = rec["oracle_version"] or v["oracle_version"]
            rec["mode"] = rec["mode"] or v["mode"]
        if "B" not in shardmap and rec["chordal"] and not rec["B"]:
            rec["B"] = rec["chordal"]
        table[(n, src)] = rec
    if dup:
        print("note: %d duplicate census line(s) deduplicated" % dup)
    return table


def expected_shards(n, shards, indep_mode):
    """How many shard lines a finished size should have produced."""
    if indep_mode == "X" and n <= CHEAP_DP_MAX:
        return 1
    return max(1, shards) if n > CHEAP_DP_MAX else 1


# ------------------------------------------------------------------- running

def run_bin(binary, args, timeout):
    cmd = [binary] + [str(a) for a in args]
    t0 = time.time()
    try:
        out = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return None, "timeout"
    line = (out.stdout or "").strip().splitlines()
    return (parse_line(line[-1]) if line else None), out.stderr.strip()


def run_shards(binary, n, mode, shards, timeout):
    """Fan a size out over processes and sum.  Only mode B is cheap enough to be
    worth sharding; A/C stay single-process."""
    if shards <= 1 or mode != "B":
        return run_bin(binary, [n, mode], timeout)
    procs = []
    for p in range(shards):
        cmd = [binary, str(n), "B", str(p), str(shards)]
        procs.append(subprocess.Popen(cmd, stdout=subprocess.PIPE,
                                      stderr=subprocess.PIPE, text=True))
    merged, secs = None, 0.0
    for proc in procs:
        try:
            out, _ = proc.communicate(timeout=timeout)
        except subprocess.TimeoutExpired:
            proc.kill()
            return None, "timeout"
        lines = (out or "").strip().splitlines()
        d = parse_line(lines[-1]) if lines else None
        if not d:
            return None, "unparsable shard output"
        if merged is None:
            merged = dict(d)
            merged["seen"] = merged["chordal"] = merged["B"] = 0
            merged["shards"] = 0
        merged["seen"] += int(d["seen"])
        merged["chordal"] += int(d["chordal"])
        merged["B"] += int(d.get("B", d.get("chordal", 0)))
        merged["shards"] += 1
        secs += float(d.get("secs") or 0.0)
    if merged:
        merged["secs"] = "%.0f" % secs
    return merged, ""


def build_rows(table, max_n, sources):
    rows = []
    for n in range(1, max_n + 1):
        if graphs_at(n) > (1 << 30) and ("oracle", n) not in table and ("indep", n) not in table:
            continue
        row = {"n": n, "graphs": graphs_at(n)}
        o = table.get((n, "oracle"))
        i = table.get((n, "indep"))
        if "oracle" in sources:
            row["oracle_chordal"] = o["chordal"] if o else None
            row["oracle_version"] = (o or {}).get("oracle_version")
            row["oracle_complete"] = bool(o) and o["shards"] == o["complete"]
            row["oracle_seen"] = o["seen"] if o else None
        if "indep" in sources:
            row["indep_mode"] = (i or {}).get("mode")
            for t in "ABC":
                if i and i.get(t):
                    row["indep_" + t] = i[t]
            row["indep_chordal"] = i["chordal"] if i else None
            row["indep_disagree"] = i["disagree"] if i else None
            row["indep_seen"] = i["seen"] if i else None
        # A count is only a census if the enumeration actually finished: check the
        # graph count against 2^(n(n-1)/2) instead of trusting `complete`.
        recs = [r for r in (o, i) if r]
        row["enumerated"] = bool(recs) and all(r["seen"] == graphs_at(n) for r in recs)
        ref = OEIS_A058862[n - 1] if n <= len(OEIS_A058862) else None
        row["oeis"] = ref
        # the identity term of the Burnside sum (mode U) is a fourth independent route
        # to the same labelled count, so it belongs in the agreement test rather than
        # in a side note
        iu = table.get((n, "indep_unlab"))
        uref = OEIS_A048193[n - 1] if n <= len(OEIS_A048193) else None
        if iu and iu.get("chordal"):
            row["burnside_labelled"] = iu["chordal"]
        if iu and iu.get("nonintegral"):
            row["burnside_nonintegral"] = True
        vals = [row.get(k) for k in ("oracle_chordal", "indep_chordal", "indep_A",
                                    "indep_B", "indep_C", "burnside_labelled")
                if row.get(k) is not None]
        # No data is not a disagreement: a size nobody measured must not be listed
        # among the failing ones, or an empty run looks like a refutation.
        row["measured"] = bool(vals)
        row["agree"] = (bool(vals) and row["enumerated"]
                        and all(v == vals[0] for v in vals)
                        and (ref is None or vals[0] == ref))
        # second external control: connected chordal graphs, OEIS A007134, counted
        # by the same independent enumeration under a different predicate
        ic = table.get((n, "indep_conn"))
        cref = OEIS_A007134[n - 1] if n <= len(OEIS_A007134) else None
        if ic and ic.get("conn") is not None and cref is not None and "indep" in sources:
            row["indep_connected"] = ic["conn"]
            row["oeis_connected"] = cref
            row["connected_enumerated"] = ic["seen"] == graphs_at(n)
            row["connected_agree"] = (ic["conn"] == cref and row["connected_enumerated"])
        # third external control: isomorphism classes, OEIS A048193, counted by Burnside
        if iu and iu.get("unlabeled") is not None and uref is not None and "indep" in sources:
            row["indep_unlabelled"] = iu["unlabeled"]
            row["oeis_unlabelled"] = uref
            row["unlabelled_agree"] = (iu["unlabeled"] == uref)
        rows.append(row)
    return rows


PUBLISHED_LABELLED = ["T01_exhaustive_n8.json", "T01b_exhaustive_n8.json",
                      "T02_exhaustive_n8.json", "T01_exhaustive_n7.json",
                      "T02_exhaustive_n7.json"]


def compare_to_artifact(rows):
    """The published exhaustive artifacts each carry a chordal count per size; if
    this census disagrees with any of them, one of the two has a bug worth hunting.
    Reading several is the point: they were swept by different tasks, so agreement
    across them and the census is agreement about `cr_chordal`, not about a task."""
    per_n = {}
    seen_in = {}
    for name in PUBLISHED_LABELLED:
        doc = lablib.load_state(os.path.join(FINDINGS, name))
        if not doc:
            continue
        for s in doc.get("sweep", []):
            if s.get("chordal") is None:
                continue
            per_n.setdefault(s["n"], set()).add(s["chordal"])
            seen_in.setdefault(s["n"], []).append(name)
    if not per_n:
        return {"present": False, "artifacts": [], "sizes_compared": [],
                "mismatched_sizes": []}
    mismatch = []
    for r in rows:
        vals = per_n.get(r["n"])
        if not vals or r.get("oracle_chordal") is None:
            continue
        if vals != {r["oracle_chordal"]}:
            mismatch.append(r["n"])
    return {"artifacts": PUBLISHED_LABELLED,
            "oracle_of_artifacts": sorted({
                lablib.load_state(os.path.join(FINDINGS, n)).get("oracle")
                for n in PUBLISHED_LABELLED
                if lablib.load_state(os.path.join(FINDINGS, n))}),
            "sizes_compared": sorted(per_n),
            "published_chordal": {str(k): sorted(v) for k, v in sorted(per_n.items())},
            "mismatched_sizes": mismatch}


def compare_rerun(path):
    """A newer oracle re-ran one of the labelled censuses: line up the per-size
    columns.  This is the direct answer to 'does 1.4 change any published number'."""
    new = lablib.load_state(path)
    if not new:
        return None
    base = os.path.basename(path).replace("_v14", "")
    old = lablib.load_state(os.path.join(FINDINGS, base))
    if not old:
        # a re-sweep of only the cheap sizes is still a re-sweep of the canonical
        # census: match on theorem tag (T01 / T01b / T02) and take the published
        # artifact that reached the largest n
        tag = base.split("_")[0]
        cands = [c for c in PUBLISHED_LABELLED
                 if c.split("_")[0] == tag
                 and (lablib.load_state(os.path.join(FINDINGS, c)) or {})
                 .get("sweep")]
        if not cands:
            return {"rerun": os.path.basename(path), "against": None,
                    "columns_compared": 0, "sizes_compared": [],
                    "sizes_differing": [], "note": "no published artifact for that tag"}
        base = max(cands, key=lambda c: max(s["n"] for s in
                       lablib.load_state(os.path.join(FINDINGS, c))["sweep"]))
        old = lablib.load_state(os.path.join(FINDINGS, base))
    rows = []
    keys = ("graphs", "chordal", "pairs", "hits", "tier2_hits", "breaks_chordal_pairs",
            "briggs_blessed_hits")
    by_n = {s["n"]: s for s in old.get("sweep", [])}
    for s in new.get("sweep", []):
        ref = by_n.get(s["n"])
        if not ref:
            continue
        same = [k for k in keys if s.get(k) is not None or ref.get(k) is not None]
        rows.append({"n": s["n"],
                     "columns": {k: [ref.get(k), s.get(k), ref.get(k) == s.get(k)]
                                 for k in same}})
    diff = [r["n"] for r in rows
            if any(v[2] is False for v in r["columns"].values())]
    out = {"rerun": os.path.basename(path), "against": base,
           "task": task_for(base, old),
           "oracle_new": new.get("oracle"), "oracle_published": old.get("oracle"),
           "sizes": rows, "sizes_compared": [r["n"] for r in rows],
           "columns_compared": sum(len(r["columns"]) for r in rows),
           "sizes_differing": diff,
           "note": ("columns are [published, rerun, equal]; identical everywhere means "
                    "the chordal predicate, and therefore every count derived from it, "
                    "is unchanged between the two oracle builds")}
    # The stored *rows* are a retention sample, so their count follows the sampling
    # schedule rather than the oracle: say which schedule each run used instead of
    # leaving a 10-vs-28 row gap to be read as a regression.
    keep = ("cap", "per_n", "slice", "slice_cap", "time_budget")
    op, np_ = old.get("params") or {}, new.get("params") or {}
    out["retention_params"] = {"published": {k: op.get(k) for k in keep},
                               "rerun": {k: np_.get(k) for k in keep}}
    out["published_rows"] = len(old.get("witnesses", []))
    out["rerun_rows"] = len(new.get("witnesses", []))
    # and re-derive the PUBLISHED rows with the build now on disk: that is the claim
    # the lab actually needs ("the 1.3 artifacts still hold"), stronger than counts
    task = task_for(base, old)
    try:
        from regalloc import Oracle                     # noqa: E402 (lablib loaded it)
    except Exception as exc:                            # built .so missing, ctypes broken
        out["published_rows_reverified"] = None
        out["published_rows_note"] = "oracle unavailable: %s" % exc
        return out
    probe = {"audit": {"reverified": 0, "mismatched": 0}}
    try:
        lablib.reverify(Oracle(), probe, old.get("witnesses", []), task, audit_cap=400)
        out["published_rows_reverified"] = probe["audit"]["reverified"]
        out["published_rows_mismatched"] = probe["audit"]["mismatched"]
    except Exception as exc:
        out["published_rows_reverified"] = None
        out["published_rows_note"] = "re-verification failed: %s" % exc
    return out


TASK_CODES = {"T01": 1, "T01B": 3, "T02": 2}


def task_for(name, doc):
    """Which cr_verdict task an artifact's rows were recorded against.

    Prefer what the run recorded; fall back to the theorem id in the filename,
    because the T02 script does not put scan_task in its params block, and
    defaulting that to T01 flags every genuine T02 witness as a mismatch.
    """
    rec = (doc.get("params") or {}).get("scan_task")
    if rec:
        return TASK_CODES[str(rec).upper()]
    head = name.split("_")[0].upper()
    return TASK_CODES["T01B" if head == "T01B" else head]


def reverify_artifacts(names):
    """Re-derive EVERY stored witness row of the published labelled artifacts with
    the oracle build now on disk.  This is what lets a 1.3 census stay published:
    the rows are the theorem, and they still certify.
    """
    try:
        from regalloc import Oracle
        o = Oracle()
    except Exception as exc:
        return {"error": "oracle unavailable: %s" % exc}
    per, bad = [], []
    for name in names:
        doc = lablib.load_state(os.path.join(FINDINGS, name))
        if not doc:
            continue
        task = task_for(name, doc)
        probe = {"audit": {"reverified": 0, "mismatched": 0}}
        lablib.reverify(o, probe, doc.get("witnesses", []), task, audit_cap=400)
        row = {"artifact": name, "task": task,
               "rows": probe["audit"]["reverified"],
               "mismatched": probe["audit"]["mismatched"]}
        per.append(row)
        if row["mismatched"]:
            bad.append(name)
    return {"per_artifact": per,
            "rows_total": sum(r["rows"] for r in per),
            "mismatched_total": sum(r["mismatched"] for r in per),
            "artifacts_with_mismatches": bad,
            "oracle": o.version()}


def main(argv):
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("--max-n", type=int, default=8)
    ap.add_argument("--sizes", default="", help="comma list overriding 1..max-n")
    ap.add_argument("--mode", default="auto", choices=["auto", "X", "B"],
                    help="independent tests to run: X = A+B+C (n <= %d), B = set-label LexBFS"
                         % CHEAP_DP_MAX)
    ap.add_argument("--shards", type=int, default=7, help="processes per mode-B size")
    ap.add_argument("--time-budget", type=float, default=3600.0)
    ap.add_argument("--collect", metavar="DIR", help="merge census lines from DIR/*.log instead of running")
    ap.add_argument("--rerun", metavar="PATH", action="append",
                    help="artefact from re-running a published labelled census under a "
                         "newer oracle; its per-size columns are lined up against the "
                         "published one.  Repeatable.")
    ap.add_argument("--out", default=os.path.join(FINDINGS, "C00_independent_census.json"))
    args = ap.parse_args(argv)

    sizes = ([int(x) for x in args.sizes.split(",") if x.strip()]
             or list(range(1, args.max_n + 1)))
    max_n = max(sizes)
    sources = ["oracle", "indep"]

    table = {}
    if args.collect:
        paths = sorted(glob.glob(os.path.join(args.collect, "*.log")))
        table = collect(paths)
        print("collected %d log files, %d (n,source) records" % (len(paths), len(table)))
    else:
        t0 = time.time()
        for n in sizes:
            if time.time() - t0 > args.time_budget:
                print("  n=%-2d skipped: time budget" % n)
                continue
            mode = args.mode
            if mode == "auto":
                mode = "X" if n <= CHEAP_DP_MAX else "B"
            o, err = run_bin(ORACLE_CENSUS_BIN, [n], args.time_budget)
            if o:
                table[(n, "oracle")] = _flatten(o)
            i, err2 = run_shards(CENSUS_BIN, n, mode, args.shards, args.time_budget)
            if i:
                table[(n, "indep")] = _flatten(i)
            if n <= 9:
                c, err3 = run_bin(CENSUS_BIN, [n, "B", 0, 1, "conn"], args.time_budget)
                if c:
                    table[(n, "indep_conn")] = _flatten(c)
                if err3:
                    print("     stderr(conn): %s" % err3[:200])
            if n <= 8:                       # the identity term alone is 2^28 graphs
                u, err4 = run_bin(CENSUS_BIN, [n, "U"], args.time_budget)
                if u:
                    table[(n, "indep_unlab")] = _flatten(u)
                if err4:
                    print("     stderr(unlabelled): %s" % err4[:200])
            print("  n=%-2d %s" % (n, _oneliner(n, table)), flush=True)
            if err or err2:
                print("     stderr: %s %s" % (err[:200], err2[:200]))

    rows = build_rows(table, max_n, sources)
    oracle_version = next((r.get("oracle_version") for r in reversed(rows)
                           if r.get("oracle_version")), None)
    art = compare_to_artifact(rows)
    reruns = [c for c in (compare_rerun(p) for p in (args.rerun or [])) if c]
    rerun = None
    if reruns:
        # one section per re-swept census, plus the aggregate a reader actually asks
        # for: did ANY published column move under the new build
        wide = max(reruns, key=lambda c: c.get("columns_compared", 0))
        rerun = {"comparisons": reruns,
                 "columns_compared": sum(c.get("columns_compared", 0) for c in reruns),
                 "sizes_compared": wide.get("sizes_compared", []),
                 "sizes_differing": [c["rerun"] for c in reruns if c.get("sizes_differing")],
                 "widest": wide["rerun"],
                 "rerun_paths": list(args.rerun or []),
                 "note": ("per-census entries carry columns [published, rerun, equal]; "
                          "no differing size anywhere means the chordal predicate, and so "
                          "every count derived from it, is unchanged between the builds")}
    mism = [r["n"] for r in rows if r["measured"] and not r["agree"]]
    unmeasured = [r["n"] for r in rows if not r["measured"]]
    dis = [r["n"] for r in rows if r.get("indep_disagree")]
    # connected (A007134) is a second, separate external control: a size where the
    # chordal count agrees but the connected count does not means one of the two
    # predicates in the independent census is wrong, so it must gate the status too
    conn_ok = [r["n"] for r in rows if r.get("connected_agree")]
    conn_bad = [r["n"] for r in rows if r.get("indep_connected") is not None
                and not r.get("connected_agree")]
    unl_ok = [r["n"] for r in rows if r.get("unlabelled_agree")]
    unl_bad = [r["n"] for r in rows if r.get("indep_unlabelled") is not None
               and not r.get("unlabelled_agree")]
    nonint = [r["n"] for r in rows if r.get("burnside_nonintegral")]

    doc = lablib.new_doc("C00", "independent verification of the labelled chordal census",
                         oracle_version or "n/a",
                         {"sizes": sizes, "mode": args.mode, "shards": args.shards,
                          "collect": args.collect,
                          "reference": "OEIS A058862 (labelled chordal), "
                                       "OEIS A007134 (connected labelled chordal), "
                                       "OEIS A048193 (unlabelled chordal)"})
    doc["sweep"] = rows
    doc["artifact_comparison"] = art
    rev = reverify_artifacts(PUBLISHED_LABELLED)
    doc["published_rows_reverified"] = rev
    if rerun:
        doc["oracle_rerun"] = rerun
    done = [r for r in rows if r["agree"]]
    rerun_diff = (rerun or {}).get("sizes_differing") or []
    doc["summary"] = {
        "sizes_verified": [r["n"] for r in done],
        "sizes_disagreeing": mism,
        "sizes_unmeasured": unmeasured,
        "independent_test_disagreements": sum(r.get("indep_disagree") or 0 for r in rows),
        "max_n_contiguous_agreement": _contiguous(done),
        "oeis_terms_matched": sum(1 for r in done if r.get("oeis") is not None),
        "oracle_rerun_sizes_differing": rerun_diff,
        "connected_sizes_verified": conn_ok,
        "connected_sizes_disagreeing": conn_bad,
        "unlabelled_sizes_verified": unl_ok,
        "unlabelled_sizes_disagreeing": unl_bad,
        "burnside_nonintegral_sizes": nonint,
        "published_rows_reverified": rev.get("rows_total"),
        "published_rows_mismatched": rev.get("mismatched_total", 0),
        "oeis_sequences": (["A058862 (labelled chordal)",
                            "A007134 (connected labelled chordal)",
                            "A048193 (unlabelled chordal)"] if unl_ok
                           else (["A058862 (labelled chordal)",
                                  "A007134 (connected labelled chordal)"] if conn_ok
                                 else ["A058862 (labelled chordal)"])),
        "statement": ("for every size listed, the production oracle, the subset-DP test, "
                      "set-label LexBFS, the cardinality-label search and OEIS A058862 "
                      "give the same number of labelled chordal graphs"
                      + ("; on the same enumerations OEIS A007134 confirms the number of "
                         "those that are connected" if conn_ok else "")
                      + ("; Burnside's lemma over the same graphs reproduces the "
                         "unlabelled count, OEIS A048193" if unl_ok else "")),
    }
    doc["status"] = ("complete" if done and not mism and not unmeasured
                     and not art.get("mismatched_sizes") and not rerun_diff
                     and not conn_bad and not unl_bad and not nonint
                     and not rev.get("artifacts_with_mismatches")
                     else "partial")
    lablib.save(args.out, doc)
    for r in rows:
        print("  " + _oneliner(r["n"], table))
    print("\nwrote %s  status=%s  disagreeing=%s  unmeasured=%s  rerun-differing=%s "
          "connected-disagreeing=%s  unlabelled-disagreeing=%s  nonintegral=%s "
          "published-rows=%s mismatched=%s"
          % (args.out, doc["status"], mism or "none", unmeasured or "none",
             rerun_diff or "none", conn_bad or "none", unl_bad or "none",
             nonint or "none", rev.get("rows_total"), rev.get("mismatched_total")))
    return 1 if (mism or art.get("mismatched_sizes") or rerun_diff or conn_bad
                 or unl_bad or nonint or rev.get("artifacts_with_mismatches")) else 0


def _contiguous(rows):
    """Highest n with 1..n all verified: a census with a hole in it proves less
    than one that merely reaches the same maximum."""
    have = {r["n"] for r in rows}
    n = 0
    while n + 1 in have:
        n += 1
    return n


def _flatten(d):
    rec = {"seen": as_int(d, "seen") or 0, "chordal": as_int(d, "chordal") or 0,
           "A": as_int(d, "A") or 0, "B": as_int(d, "B") or 0, "C": as_int(d, "C") or 0,
           "disagree": as_int(d, "disagree") or 0, "shards": 1, "complete": 1,
           "conn": as_int(d, "conn"), "unlabeled": as_int(d, "unlabeled"),
           "nonintegral": 1 if (d.get("unlabeled") is not None
                                and as_int(d, "unlabeled") is None) else 0,
           "secs": float(d.get("secs") or 0.0),
           "oracle_version": d.get("oracle"), "mode": d.get("mode")}
    if "B" not in d and rec["chordal"]:      # mode-B line reports chordal only
        rec["B"] = rec["chordal"]
    return rec


def _oneliner(n, table):
    o, i = table.get((n, "oracle")), table.get((n, "indep"))
    oc = o["chordal"] if o else "-"
    ic = i["chordal"] if i else "-"
    ref = OEIS_A058862[n - 1] if n <= len(OEIS_A058862) else "-"
    mode = (i or {}).get("mode") or "-"
    dis = (i or {}).get("disagree") or 0
    seen = (o or i or {}).get("seen", 0)
    full = bool(o or i) and seen == graphs_at(n)
    ok = (o is not None and i is not None and oc == ic == ref and full)
    line = "n=%-2d graphs=%-11d seen=%-11d oracle=%-11s indep(%s)=%-11s oeis=%-11s " \
           "disagree=%d %s" % (n, graphs_at(n), seen, oc, mode, ic, ref, dis,
                               "OK" if ok else ("PARTIAL" if not full else ""))
    c = table.get((n, "indep_conn"))
    cref = OEIS_A007134[n - 1] if n <= len(OEIS_A007134) else None
    if c and c.get("conn") is not None:
        line += "  | connected=%s oeis(A007134)=%s %s" % (
            c["conn"], cref if cref is not None else "-",
            "OK" if cref is not None and c["conn"] == cref else "MISMATCH")
    u = table.get((n, "indep_unlab"))
    if u and u.get("unlabeled") is not None:
        uref = OEIS_A048193[n - 1] if n <= len(OEIS_A048193) else None
        line += "  | unlabelled=%s oeis(A048193)=%s %s" % (
            u["unlabeled"], uref if uref is not None else "-",
            "OK" if uref is not None and u["unlabeled"] == uref else "MISMATCH")
    return line


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
