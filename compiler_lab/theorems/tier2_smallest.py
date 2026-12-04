#!/usr/bin/env python3
"""Where does the shipped pair of criteria actually start disagreeing with the
published one?

The README called the P4 merge "the smallest merge that the entire conservative
family loses".  That sentence is only true of the two criteria this lab ships
(the size rule and George); the audit's tier2_blessed_* columns say that at
n = 4, 5 every tier2 merge is blessed by the published Briggs rule.  This script
walks labelled graphs in the same order the audit uses and reports, for each
size, the FIRST witness of each of the two families the README conflates:

  A  tier2          : size refuses AND George refuses         (published census
                     definition, matches T01_exhaustive tier2_hits)
  B  tier2_all4     : A AND simplified refuses AND full refuses
                     -> the merge really is lost to the whole conservative family

so the README can name the smallest member of each instead of describing A as
though it were B.

For A it also prints whether the published rule blesses it, which is the
refutation of the sentence in question.
"""

from __future__ import annotations

import itertools
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "oracles"))

import lablib          # noqa: E402
from regalloc import Oracle  # noqa: E402


def sig(adj, n, u, v, k, after):
    """Briggs et al. 1994 as published: fewer than K neighbours of significant
    degree (degree >= K).  `after` scores those degrees in G/uv."""
    nb = adj[u] | adj[v]
    com = adj[u] & adj[v]
    cnt = 0
    for w in range(n):
        if w in (u, v) or not (nb >> w) & 1:
            continue
        d = bin(adj[w]).count("1")
        if after and (com >> w) & 1:
            d -= 1
        if d >= k:
            cnt += 1
    return cnt < k


def describe(o, adj, n, u, v, k):
    r, G = o.contract(adj, u, v, n)
    nb = adj[u] | adj[v]
    com = [w for w in range(n) if (adj[u] & adj[v]) >> w & 1]
    return {
        "n": n, "u": u, "v": v, "k": k,
        "edges": lablib.fmt_edges([(i, j) for i in range(n)
                                   for j in range(i + 1, n) if (adj[i] >> j) & 1]),
        "deg_union": bin(nb).count("1"),
        "common": com,
        "max_common_deg": max([bin(adj[w]).count("1") for w in com] or [0]),
        "chi_g": o.chi(adj, n)[0],
        "chi_guv": o.chi(G, r)[0],
        "size_accepts": bool(o.briggs(adj, u, v, k, n)),
        "george_accepts": bool(o.george(adj, u, v, k, n)),
        "simplified_accepts": sig(adj, n, u, v, k, after=False),
        "full_accepts": sig(adj, n, u, v, k, after=True),
    }


def main(argv):
    o = Oracle()
    max_n = int(argv[1]) if len(argv) > 1 else 6
    first_a = first_b = None
    counts = {}
    for n in range(2, max_n + 1):
        a = b = tier2 = 0
        for code in range(1 << (n * (n - 1) // 2)):
            adj = [0] * n
            bit = 0
            for i in range(n):
                for j in range(i + 1, n):
                    if (code >> bit) & 1:
                        adj[i] |= 1 << j
                        adj[j] |= 1 << i
                    bit += 1
            if o.chordal(adj, n) != 1:
                continue
            kg = o.chi(adj, n)[0]
            for u, v in itertools.combinations(range(n), 2):
                if (adj[u] >> v) & 1:
                    continue
                r, G = o.contract(adj, u, v, n)
                k = max(kg, o.chi(G, r)[0])
                du = bin(adj[u] | adj[v]).count("1")
                if du < k:
                    continue                      # not a T01 hit: size blesses it
                tier2 += 1
                rec = describe(o, adj, n, u, v, k)
                assert rec["chi_guv"] <= k and rec["chi_g"] <= k
                if not rec["george_accepts"]:
                    a += 1
                    if first_a is None:
                        first_a = rec
                if (not rec["george_accepts"] and not rec["simplified_accepts"]
                        and not rec["full_accepts"]):
                    b += 1
                    if first_b is None:
                        first_b = rec
        counts[n] = {"t01_hits_at_k": tier2, "tier2_size_and_george": a,
                     "tier2_all_four_refuse": b}
        print("n=%d  T01 hits %7d  tier2(size+george refuse) %7d  "
              "of which ALL FOUR refuse %7d" % (n, tier2, a, b))

    def show(tag, rec):
        print("\n%s:\n  G = %s (n=%d), u=%d, v=%d, k=%d"
              % (tag, rec["edges"], rec["n"], rec["u"], rec["v"], rec["k"]))
        print("  |N(u) u N(v)| = %d >= k -> shipped size rule REFUSES"
              % rec["deg_union"])
        print("  common neighbours %s, max degree %d -> George %s"
              % (rec["common"] or "none", rec["max_common_deg"],
                 "ACCEPTS" if rec["george_accepts"] else "REFUSES"))
        print("  published Briggs (degrees in G)   -> %s"
              % ("ACCEPTS" if rec["simplified_accepts"] else "refuses"))
        print("  published Briggs (degrees in G/uv)-> %s"
              % ("ACCEPTS" if rec["full_accepts"] else "refuses"))
        print("  chi(G) = %d, chi(G/uv) = %d -> the merge is free"
              % (rec["chi_g"], rec["chi_guv"]))

    if first_a:
        show("smallest TIER 2 (shipped size + George both refuse)", first_a)
    if first_b:
        show("smallest merge the ENTIRE conservative family refuses", first_b)

    # complete means both minima were actually observed, so the sizes quoted from
    # this artifact are found witnesses and not extrapolations
    out = {"schema": 1, "theorem": "TIER2", "oracle": o.version(), "max_n": max_n,
           "status": "complete" if (first_a and first_b) else "partial",
           "per_size": counts,
           "smallest_tier2_shipped_pair": first_a,
           "smallest_tier2_all_four": first_b,
           "method": "ctypes over the shipped .so, enumerating every labelled graph "
                     "in the same order as oracles/criteria_audit.c; the published "
                     "Briggs forms are re-implemented here from George & Appel's "
                     "statement rather than called, so agreement is a cross-check",
           "claim_under_test": ("tier2 == 'the entire conservative family loses "
                                "the merge' is FALSE until the size where "
                                "tier2_all_four_refuse first becomes nonzero"),
           }
    path = os.path.join(lablib.FINDINGS, "TIER2_smallest.json")
    lablib.save(path, out)
    print("\nwrote %s" % path)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
