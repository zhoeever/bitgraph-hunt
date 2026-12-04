#!/usr/bin/env python3
"""V01: a sampling control that reads the exact census, not itself.

This exists because a throwaway version of it once "refuted" the exhaustive
n = 8 census: it reported 23.8% of random 8-vertex graphs chordal where the
census, four independent implementations and OEIS A058862 all say 11.5%.
z = +129. The census was right. The generator filled only the upper triangle of
its adjacency matrix, so `cr_chordal` and the searches saw roughly half the
edges, the graphs were sparser, and the fraction measured a different class of
graph than the one it claimed. Nothing about the predicate was wrong; the
drawing was.

So this script is the drawing, pinned. It builds each graph three ways from the
same bit code -- mirrored (correct), upper-triangle-only (the historical bug),
and it asks three predicates -- the production oracle, cardinality search, and
set-label LexBFS -- so that a future disagreement can be localised to one of
six cells instead of being argued about. It then compares the mirrored numbers
against the exact fraction from `findings/C00_independent_census.json` and fails
if they part company beyond a few standard errors.

  python3 oracles/sampling_control.py --samples 200000
  python3 oracles/sampling_control.py --samples 200000 --json findings/V01_sampling_control.json

Only the naive Python searches share no code with the oracle; `build_upper_only`
is deliberately the wrong construction and is reported separately, never merged
into the agreement test.
"""
import argparse
import json
import math
import os
import random
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
LAB = os.path.dirname(HERE)
sys.path.insert(0, HERE)
from regalloc import Oracle                                        # noqa: E402


def build_symmetric(code, edges, n):
    """the census' semantics: bit b of the code is the undirected edge (u,v)"""
    a = [0] * n
    for b, (u, v) in enumerate(edges):
        if code >> b & 1:
            a[u] |= 1 << v
            a[v] |= 1 << u
    return a


def build_upper_only(code, edges, n):
    """the historical bug: the edge exists in one direction only"""
    a = [0] * n
    for b, (u, v) in enumerate(edges):
        if code >> b & 1:
            a[u] |= 1 << v
    return a


def _peo(a, n, set_labels, symmetric=True):
    """number vertices right-to-left, then check the perfect-elimination
    property: each vertex's later neighbours must form a clique.

    set_labels=False makes the label the COUNT of already-numbered neighbours
    (maximum cardinality search); True makes it the SET of them (LexBFS).
    """
    lab = [0] * n
    used = [False] * n
    order = [0] * n
    for pos in range(n - 1, -1, -1):
        best = -1
        for v in range(n):
            if used[v]:
                continue
            if best < 0 or lab[v] > lab[best]:
                best = v
        order[pos] = best
        used[best] = True
        for w in range(n):
            if used[w]:
                continue
            if not (a[best] >> w & 1):
                continue
            if symmetric and not (a[w] >> best & 1):
                continue
            if set_labels:
                lab[w] |= 1 << pos
            else:
                lab[w] += 1
    for i, v in enumerate(order):
        later = [order[j] for j in range(i + 1, n) if a[v] >> order[j] & 1]
        for x in later:
            for y in later:
                if x != y and not (a[x] >> y & 1):
                    return False
    return True


def exact_fraction(n):
    """the census' own number, read from the artifact rather than retyped here"""
    p = os.path.join(LAB, "findings", "C00_independent_census.json")
    if not os.path.exists(p):
        return None, None, "findings/C00_independent_census.json missing"
    for r in json.load(open(p)).get("sweep", []):
        if r.get("n") == n and r.get("oeis") and r.get("graphs"):
            return r["oeis"] / r["graphs"], r["graphs"], None
    return None, None, "artifact has no exact count at n = %d" % n


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--n", type=int, default=8)
    ap.add_argument("--samples", type=int, default=200000)
    ap.add_argument("--seed", type=int, default=20261203)
    ap.add_argument("--z-limit", type=float, default=6.0,
                    help="fail if a mirrored predicate lands this many standard "
                         "errors from the exact census fraction")
    ap.add_argument("--json", metavar="PATH", help="write a machine-readable record")
    a = ap.parse_args(argv)

    n, T = a.n, a.samples
    edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
    m = len(edges)
    o = Oracle()
    rng = random.Random(a.seed)
    t0 = time.time()

    keys = ("oracle", "cardinality", "lexbfs", "upper_only")
    hits = {k: 0 for k in keys}
    dis = {"oracle_vs_lexbfs": 0, "oracle_vs_cardinality": 0}
    for _ in range(T):
        code = rng.getrandbits(m)
        g = o.chordal(build_symmetric(code, edges, n), n) == 1
        c = _peo(build_symmetric(code, edges, n), n, set_labels=False)
        l = _peo(build_symmetric(code, edges, n), n, set_labels=True)
        u = _peo(build_upper_only(code, edges, n), n, set_labels=False, symmetric=False)
        hits["oracle"] += g
        hits["cardinality"] += c
        hits["lexbfs"] += l
        hits["upper_only"] += u
        dis["oracle_vs_lexbfs"] += (g != l)
        dis["oracle_vs_cardinality"] += (g != c)

    ex, graphs, why = exact_fraction(n)
    secs = time.time() - t0
    rows = []
    print("n=%d  samples=%d  seed=%d  exact census fraction = %s"
          % (n, T, a.seed, "%.6f" % ex if ex else "unavailable (%s)" % why))
    for k in keys:
        f = hits[k] / T
        sd = math.sqrt(f * (1 - f) / T) or 1e-12
        z = (f - ex) / sd if ex else None
        mirrored = k != "upper_only"
        rows.append({"predicate": k, "chordal": hits[k], "frac": f, "stderr": sd,
                     "z_vs_census": z, "mirrored": mirrored})
        flag = ""
        if mirrored and z is not None:
            flag = "  OK" if abs(z) <= a.z_limit else "  FAIL"
        print("  %-12s frac=%.6f +/- %.6f   z_vs_census=%s%s"
              % (k, f, sd, "%+.1f" % z if z is not None else "n/a", flag))
        if k == "upper_only":
            print("               ^ the broken drawing (edges not mirrored); reported "
                  "to show the disagreement lives here, not in the predicate")
    print("  disagreements on mirrored graphs: oracle-vs-LexBFS %d, oracle-vs-cardinality %d"
          % (dis["oracle_vs_lexbfs"], dis["oracle_vs_cardinality"]))

    bad = [r for r in rows if r["mirrored"] and r["z_vs_census"] is not None
           and abs(r["z_vs_census"]) > a.z_limit]
    disagree = dis["oracle_vs_lexbfs"] + dis["oracle_vs_cardinality"]
    status = ("complete" if ex and not bad and disagree == 0
              else ("uncontrolled" if not ex else "failed"))
    print("RESULT: %s" % status)

    if a.json:
        doc = {
            "schema": 1, "theorem": "V01", "oracle": o.version(),
            "title": "sampling control against the exact chordal census",
            "created": time.strftime("%Y-%m-%dT%H:%M:%S%z"),
            "params": {"n": n, "samples": T, "seed": a.seed, "z_limit": a.z_limit},
            "status": status,
            "summary": {
                "exact_fraction": ex, "exact_graphs": graphs,
                "mirrored_predicates_agree_with_census": bool(ex and not bad),
                "worst_abs_z": max((abs(r["z_vs_census"]) for r in rows
                                    if r["mirrored"] and r["z_vs_census"] is not None),
                                   default=None),
                "oracle_vs_lexbfs_disagreements": dis["oracle_vs_lexbfs"],
                "oracle_vs_cardinality_disagreements": dis["oracle_vs_cardinality"],
                "secs": round(secs, 1),
                "reference": ("the fraction of labelled graphs on n vertices that are "
                              "chordal, taken from the exact census in "
                              "findings/C00_independent_census.json (OEIS A058862)"),
            },
            "results": rows,
        }
        out = a.json if os.path.isabs(a.json) else os.path.join(LAB, a.json)
        d = os.path.dirname(out)
        if d:
            os.makedirs(d, exist_ok=True)
        with open(out, "w") as fh:
            json.dump(doc, fh, indent=1)
            fh.write("\n")
        print("artifact: %s" % out)
    return 0 if status != "failed" else 1


if __name__ == "__main__":
    sys.exit(main())
