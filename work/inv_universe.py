#!/usr/bin/env python3
"""work/inv_universe.py — все открытые (sorry) графовые утверждения свежего HEAD,
в сигнатуре которых встречается хотя бы один *точный* инвариант из нашего списка.

Дополняет scan_fresh.py: здесь матчинг по Mathlib-именам, а не по словам.
"""
import json
import os
import re

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.join(HERE, "research", "formal-conjectures-HEAD")
CAND = json.load(open(os.path.join(HERE, "tmp", "fresh_candidates.json")))["candidates"]

TOKS = [
    "dominationNumber", "indepDominationNumber", "totalDominationNumber", "zeroForcingNumber",
    "saturationNumber", "edgeCoverNumber", "matchingNumber", "annihilationNumber", "residue",
    "indepNum", "cliqueNum", "cliqueTransversalNumber", "chromaticNumber", "totalChromaticNumber",
    "chromaticIndex", "radius", "diameter", "circumference", "pathCoverNumber",
    "largestInducedForestSize", "largestInducedBipartiteSubgraphSize", "largestInducedTreeSize",
    "vertexConnectivity", "edgeConnectivity", "burningNumber", "linearArboricity", "arboricity",
    "copNumber", "PebblingNumber", "IsTough", "toughness", "harmonicIndex", "IsNIndepSet",
    "SimpleGraph.path", "Walk.IsHamiltonian", "cycleLengths", "maxDegree", "minDegree",
]

for c in CAND:
    sig = c["signature"]
    hits = [t for t in TOKS if t in sig]
    if not hits:
        continue
    print("%-11s %-52s %s" % (c["added"], c["name"][:52], c["file"].replace("FormalConjectures/", "")))
    print("            inv=%s  conn=%d fin=%d ineq=%d" % (",".join(hits)[:88], c["connected"],
                                                          c["fintype"], c["ineq"]))
    print("            " + re.sub(r"\s+", " ", sig)[:260])
