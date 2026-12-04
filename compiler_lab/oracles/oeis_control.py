#!/usr/bin/env python3
"""C01: turn the encyclopedia citation into something that can be re-run.

The census (`theorems/c00_independent_census.py`) checks its counts against three
OEIS sequences, but the terms themselves are transcribed into that script as literal
lists.  A transcription error in a literal is exactly the kind of mistake that
survives every internal cross-check, because every internal check reads the same
literal.  This script closes that loop: it fetches the sequences from the live
encyclopedia, re-derives the relationship between two of them, and fails loudly
if anything the census asserts about the outside world is wrong.

Three things get compared:

  1. fetched terms vs. the literals pinned in `theorems/c00_independent_census.py`
     (read with `ast`, never imported, so a bug in the census script cannot hide
     here).  This is a transcription check.
  2. fetched terms vs. the measured columns of `findings/C00_independent_census.json`
     -- labelled (A058862), connected (A007134), unlabelled (A048193).  This is the
     external control proper.
  3. a structural check that uses no enumeration at all: labelled structures are
     sets of connected ones, so A(x) = exp(C(x)) and

         a(n) = (1/n) * sum_{k=1..n} k * binom(n,k) * c(k) * a(n-k),  a(0) = 1.

     Feeding the census' own connected column through that recurrence must
     reproduce the census' own labelled column.  The two were measured by
     different code paths (the chordality test plus a connectivity DFS versus a
     subset-DP/LexBFS enumeration), so agreement is not free.

Network access is optional by design: without it the artifact says `unreachable`
and changes nothing, so the lab stays reproducible on a machine with no route.

  python3 oracles/oeis_control.py
  python3 oracles/oeis_control.py --json findings/C01_oeis_control.json
  python3 oracles/oeis_control.py --offline          # structural check only
"""
import argparse
import ast
import json
import math
import os
import re
import sys
import time
import urllib.error
import urllib.request

HERE = os.path.dirname(os.path.abspath(__file__))
LAB = os.path.dirname(HERE)

CENSUS_PY = os.path.join(LAB, "theorems", "c00_independent_census.py")
CENSUS_JSON = os.path.join(LAB, "findings", "C00_independent_census.json")

# A-number -> (literal name in the census script, what the census column measures)
SEQS = {
    "A058862": ("OEIS_A058862", "labelled chordal graphs (connected or not)"),
    "A007134": ("OEIS_A007134", "connected labelled chordal graphs"),
    "A048193": ("OEIS_A048193", "unlabelled chordal graphs"),
}
OFFSET = {  # OEIS offset field: the n that the first listed term belongs to
    "A058862": 1,
    "A007134": 1,
    "A048193": 1,
}
UA = "compiler_lab/1.0 (independent verification; contact: local build lab)"


def pinned_literals():
    """The literals the census script trusts, lifted with `ast` (no import)."""
    if not os.path.exists(CENSUS_PY):
        return {}
    tree = ast.parse(open(CENSUS_PY).read(), filename=CENSUS_PY)
    out = {}
    for node in tree.body:
        if not isinstance(node, ast.Assign):
            continue
        for tgt in node.targets:
            if isinstance(tgt, ast.Name) and tgt.id in [v[0] for v in SEQS.values()]:
                try:
                    out[tgt.id] = [int(x) for x in ast.literal_eval(node.value)]
                except Exception:
                    out[tgt.id] = None
    return out


def measured_columns():
    """What the census actually counted, per size, from its own artifact."""
    if not os.path.exists(CENSUS_JSON):
        return {}
    doc = json.load(open(CENSUS_JSON))
    rows = {}
    for r in doc.get("sweep", []):
        n = r.get("n")
        if n is None:
            continue
        rows[n] = {
            "labelled": r.get("oracle_chordal"),
            "labelled_indep": r.get("indep_chordal"),
            "connected": r.get("indep_connected"),
            "unlabelled": r.get("indep_unlabelled"),
            "graphs": r.get("graphs"),
        }
    return rows


def fetch(seq, offline=False):
    """Return (terms, meta, error).  terms are ints, 1-indexed against OFFSET."""
    if offline:
        return None, None, "offline"
    url = "https://oeis.org/search?q=id:%s&fmt=json" % seq
    try:
        req = urllib.request.Request(url, headers={"User-Agent": UA})
        with urllib.request.urlopen(req, timeout=25) as fh:
            blob = json.load(fh)
    except (urllib.error.URLError, urllib.error.HTTPError, TimeoutError,
            OSError, ValueError) as exc:
        return None, None, "%s: %s" % (type(exc).__name__, exc)
    if not isinstance(blob, list) or not blob:
        return None, None, "no result for id:%s" % seq
    rec = blob[0]
    terms = [int(t) for t in re.split(r"[,\s]+", rec["data"].strip()) if t]
    meta = {
        "name": rec.get("name"),
        "offset": rec.get("offset"),
        "keyword": rec.get("keyword"),
        "reference": (rec.get("reference") or [""])[0],
        "revision": rec.get("revision"),
        "modified": rec.get("time"),
        "created": rec.get("created"),
        "terms_available": len(terms),
        "url": url,
    }
    off = OFFSET.get(seq)
    if not off:
        m = re.match(r"\s*(\d+)", str(rec.get("offset") or ""))
        off = int(m.group(1)) if m else 1
        OFFSET[seq] = off
    return terms, meta, None


def term_at(terms, off, n):
    i = n - off
    if 0 <= i < len(terms):
        return terms[i]
    return None


def labelled_from_connected(conn, upto):
    """A(x) = exp(C(x)): the EGF set-construction recurrence, exact integers."""
    a = [1]
    for n in range(1, upto + 1):
        s = 0
        for k in range(1, n + 1):
            s += k * math.comb(n, k) * conn[k] * a[n - k]
        if s % n:
            return a + [None] * (upto - n + 1), "sum not divisible by n at n=%d" % n
        a.append(s // n)
    return a, None


def connected_from_labelled(a, c, n):
    """Invert A(x) = exp(C(x)) for c(n); needs a(1..n) and c(1..n-1).

        c(n) = a(n) - (1/n) * sum_{k<n} k * binom(n,k) * c(k) * a(n-k)

    Same identity as `labelled_from_connected`, solved the other way round: it
    turns a labelled count into a prediction of the connected count, which is how
    one more term of a sequence gets checked without enumerating anything.
    """
    tot = 0
    for k in range(1, n):
        tot += k * math.comb(n, k) * c[k] * a[n - k]
    if tot % n:
        return None
    return a[n] - tot // n


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--offline", action="store_true",
                    help="skip the network; run only the structural check")
    ap.add_argument("--json", metavar="PATH", default="findings/C01_oeis_control.json",
                    help="artifact path ('' to suppress)")
    ap.add_argument("--max-term", type=int, default=0,
                    help="also record external terms up to this n (0 = all fetched)")
    a = ap.parse_args(argv)

    pins = pinned_literals()
    meas = measured_columns()
    sizes = sorted(meas)
    t0 = time.time()

    print("external control: OEIS, live fetch%s" % (" (skipped: --offline)" if a.offline else ""))
    print("  census artifact sizes: %s" % (sizes or "none"))

    sequences = {}
    problems = []
    for seq, (pinname, what) in SEQS.items():
        terms, meta, err = fetch(seq, a.offline)
        entry = {"meaning": what, "offset": OFFSET.get(seq), "fetch_error": err}
        if err:
            entry["status"] = "unreachable"
            print("  %-9s UNREACHABLE (%s)" % (seq, err))
            sequences[seq] = entry
            continue
        entry["status"] = "ok"
        entry["meta"] = meta
        entry["name"] = meta["name"]
        entry["terms_fetched"] = len(terms)
        entry["terms"] = terms
        entry["first_terms"] = terms[:12]

        # (1) transcription: fetched vs the literal the census script trusts
        pin = pins.get(pinname)
        pin_cmp = []
        if pin is None:
            problems.append("%s: literal %s not found in the census script" % (seq, pinname))
        else:
            for i, want in enumerate(pin, start=OFFSET[seq]):
                got = term_at(terms, OFFSET[seq], i)
                pin_cmp.append({"n": i, "pinned": want, "oeis": got,
                                "match": got == want})
                if got != want:
                    problems.append("%s a(%d): literal says %s, encyclopedia says %s"
                                    % (seq, i, want, got))
        entry["pinned_literal"] = pin
        entry["pinned_comparisons"] = pin_cmp
        entry["pinned_match"] = all(r["match"] for r in pin_cmp) if pin_cmp else None

        # (2) external control: fetched vs measured
        cmp_rows = []
        for n in sizes:
            key = {"A058862": "labelled", "A007134": "connected",
                   "A048193": "unlabelled"}[seq]
            got = term_at(terms, OFFSET[seq], n)
            mine = meas[n].get(key)
            if mine is None or got is None:
                continue
            cmp_rows.append({"n": n, "measured": mine, "oeis": got, "match": mine == got})
            if mine != got:
                problems.append("%s n=%d: census measured %s, encyclopedia says %s"
                                % (seq, n, mine, got))
        entry["measured_comparisons"] = cmp_rows
        entry["measured_match"] = bool(cmp_rows) and all(r["match"] for r in cmp_rows)

        if a.max_term:
            entry["forward"] = {str(n): term_at(terms, OFFSET[seq], n)
                                for n in range(max(sizes) + 1 if sizes else 1,
                                              a.max_term + 1)}
        sequences[seq] = entry
        print("  %-9s %-10s pinned=%s measured=%s (%d terms, revised %s)"
              % (seq, what,
                 "-" if entry["pinned_match"] is None else ("OK" if entry["pinned_match"] else "FAIL"),
                 "-" if not cmp_rows else ("OK" if entry["measured_match"] else "FAIL"),
                 len(terms), (meta.get("modified") or "")[:10]))

    # (3) structural: labelled = SET(connected), no enumeration involved
    conn = {n: meas[n]["connected"] for n in sizes if meas[n].get("connected")}
    lab = {n: meas[n]["labelled"] for n in sizes if meas[n].get("labelled")}
    struct = {"rows": [], "error": None}
    if conn and lab and min(conn) == 1:
        derived, why = labelled_from_connected(conn, max(conn))
        struct["error"] = why
        for n in sorted(lab):
            struct["rows"].append({"n": n, "connected_in": conn.get(n),
                                   "labelled_derived": derived[n] if n < len(derived) else None,
                                   "labelled_measured": lab[n],
                                   "match": derived[n] == lab[n] if n < len(derived) else None})
            if n < len(derived) and derived[n] != lab[n]:
                problems.append("set-construction at n=%d: connected column implies %s, "
                                "labelled column says %s" % (n, derived[n], lab[n]))
        struct["match"] = all(r["match"] for r in struct["rows"] if r["match"] is not None)
        struct["verdict"] = ("complete" if struct["rows"] and struct["match"]
                             else ("failed" if struct["rows"] else "uncontrolled"))
    else:
        struct["match"] = None
        struct["verdict"] = "uncontrolled"
    print("  set-construction A=exp(C): %s over %d sizes%s"
          % (struct["verdict"], len(struct["rows"]),
             "  (%s)" % struct["error"] if struct["error"] else ""))

    # (4) one term ahead: the census' own columns, plus the single published term
    # beyond them, must predict the next published connected count.  Nothing here
    # enumerates n+1, so a hit is a prediction rather than a restatement.
    pred = {"rows": [], "error": None}
    lab_t = sequences["A058862"].get("terms")
    con_t = sequences["A007134"].get("terms")
    if lab_t and con_t and sizes:
        nmax = max(sizes)
        lab_by_n = {0: 1}
        con_by_n = {}
        for n in range(1, nmax + 2):
            lab_by_n[n] = meas[n]["labelled"] if n in meas and meas[n].get("labelled") \
                else term_at(lab_t, OFFSET["A058862"], n)
            con_by_n[n] = meas[n]["connected"] if n in meas and meas[n].get("connected") \
                else term_at(con_t, OFFSET["A007134"], n)
        for n in range(1, nmax + 1):          # identity on measured ground
            got = connected_from_labelled(lab_by_n, con_by_n, n)
            pred["rows"].append({"n": n, "kind": "measured", "predicted_connected": got,
                                 "measured_connected": con_by_n[n], "match": got == con_by_n[n]})
            if got != con_by_n[n]:
                problems.append("inversion at n=%d: labelled column implies c(n)=%s, "
                                "connected column says %s" % (n, got, con_by_n[n]))
        nxt = nmax + 1                        # the term the census has not counted
        got = connected_from_labelled(lab_by_n, con_by_n, nxt)
        pred["rows"].append({"n": nxt, "kind": "prediction",
                             "assumes": "a(%d) from OEIS only; a(1..%d), c(1..%d) as measured"
                                        % (nxt, nmax, nmax),
                             "predicted_connected": got,
                             "oeis_connected": term_at(con_t, OFFSET["A007134"], nxt),
                             "match": got == term_at(con_t, OFFSET["A007134"], nxt)})
        if got != term_at(con_t, OFFSET["A007134"], nxt):
            problems.append("prediction at n=%d: identity says %s, OEIS says %s"
                            % (nxt, got, term_at(con_t, OFFSET["A007134"], nxt)))
        pred["match"] = all(r["match"] for r in pred["rows"])
        print("  inversion c(n) from a(n): %s through n = %d, %s at n = %d (%s)"
              % ("OK" if all(r["match"] for r in pred["rows"] if r["kind"] == "measured")
                 else "FAIL", nmax,
                 "predicted" if pred["rows"][-1]["match"] else "WRONG", nxt,
                 pred["rows"][-1]["predicted_connected"]))
    else:
        pred["match"] = None
        pred["error"] = "needs both labelled and connected terms fetched"

    unreachable = [s for s, e in sequences.items() if e.get("status") == "unreachable"]
    if problems:
        status = "failed"
    elif unreachable and len(unreachable) == len(SEQS):
        status = "unreachable" if not struct["rows"] else "partial"
    elif unreachable:
        status = "partial"
    elif struct["verdict"] == "complete" and pred["match"] is not False:
        status = "complete"
    else:
        status = "partial"

    doc = {
        "schema": 1,
        "theorem": "C01",
        "title": "external control against the live encyclopedia",
        "created": time.strftime("%Y-%m-%dT%H:%M:%S%z"),
        "params": {
            "sequences": {k: v[1] for k, v in SEQS.items()},
            "offline": bool(a.offline),
            "command": "python3 compiler_lab/oracles/oeis_control.py --json "
                       "findings/C01_oeis_control.json",
            "census_artifact": os.path.relpath(CENSUS_JSON, LAB),
            "pinned_literals_read_with": "ast (the census script is not imported)",
        },
        "status": status,
        "summary": {
            "sizes_in_census": sizes,
            "sequences_reachable": len(SEQS) - len(unreachable),
            "sequences_unreachable": unreachable,
            "pinned_literals_match": (None if a.offline else all(
                bool(e.get("pinned_match")) for s, e in sequences.items()
                if e.get("pinned_match") is not None)),
            "measured_match": {s: e.get("measured_match") for s, e in sequences.items()},
            "structural_check": struct["verdict"],
            "inversion_match": pred["match"],
            "one_term_ahead": (pred["rows"][-1] if pred["rows"] else None),
            "problems": problems,
            "secs": round(time.time() - t0, 1),
        },
        "sequences": sequences,
        "set_construction": struct,
        "one_term_ahead": pred,
    }
    print("RESULT: %s" % status)
    for p in problems[:12]:
        print("  !! %s" % p)

    out = a.json if os.path.isabs(a.json or "") else (
        os.path.join(LAB, a.json) if a.json else None)
    if out:
        os.makedirs(os.path.dirname(out), exist_ok=True)
        with open(out, "w") as fh:
            json.dump(doc, fh, indent=1)
            fh.write("\n")
        print("artifact: %s" % out)
    return 0 if status != "failed" else 1


if __name__ == "__main__":
    sys.exit(main())
