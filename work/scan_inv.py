#!/usr/bin/env python3
"""work/scan_inv.py — второй проход по свежему HEAD: только утверждения-неравенства
на *точных* инвариантах, которые мы умеем (или собираемся уметь) считать в C.

Выход: work/tmp/inv_candidates.json + таблица в stdout.
"""

import json
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.join(HERE, "research", "formal-conjectures-HEAD")
OUT = os.path.join(HERE, "tmp", "inv_candidates.json")

# токен Mathlib -> короткое имя инварианта в нашей схеме
TOKENS = {
    "dominationNumber": "gamma",
    "indepDominationNumber": "i_dom",
    "totalDomination": "gamma_t",
    "zeroForcingNumber": "zf",
    "indepNum": "alpha",
    "independenceNumber": "alpha",
    "cliqueNum": "omega",
    "cliqueTransversalNumber": "tau_clq",
    "matchingNumber": "mu",
    "saturationNumber": "sat",
    "edgeCoverNumber": "rho",
    "radius": "rad",
    "diameter": "diam",
    "circumference": "circ",
    "chromaticNumber": "chi",
    "totalChromaticNumber": "chi_tot",
    "chromaticIndex": "chi_prime",
    "burningNumber": "burn",
    "linearArboricity": "la",
    "arboricity": "arb",
    "pathCoverNumber": "p",
    "largestInducedForestSize": "f",
    "largestInducedBipartiteSubgraphSize": "b",
    "largestInducedTreeSize": "tree",
    "path": "ipath",
    "vertexConnectivity": "kappa",
    "edgeConnectivity": "lambda",
    "minDegree": "dmin",
    "maxDegree": "dmax",
    "averageDegree": "davg",
    "annihilationNumber": "ann",
    "residue": "res",
    "toughness": "tough",
    "IsTough": "tough",
    "domaticNumber": "domatic",
    "restrainedDomination": "dom_r",
    "totalDominat": "gamma_t",
}

CAT = re.compile(r"@\[category research open([^\]]*)\]")
DECL = re.compile(r"^\s*(?:theorem|lemma|example|def)\s+(?P<name>[\w.']+)", re.M)
SORRY = re.compile(r"(?m)^\s*(?:<\s*)?sorry\b")


def git_dates():
    p = subprocess.run(
        ["git", "log", "--name-status", "--date=short",
         "--pretty=format:@%ad|%h|%s", "--", "FormalConjectures"],
        cwd=REPO, capture_output=True, text=True, check=True)
    added, modified = {}, {}
    for line in p.stdout.splitlines():
        if line.startswith("@"):
            date = line[1:].split("|")[0]
        elif line.startswith("A\t"):
            added.setdefault(line[2:].strip(), date)
        elif line[:1] in ("M", "R"):
            modified.setdefault(line[2:].strip(), date)
    return added, modified


def blocks(text):
    """список (kind, body) для всех @[category research open...]"""
    out = []
    for m in CAT.finditer(text):
        rest = text[m.end():]
        nxt = CAT.search(rest)
        # тело — до следующего category-атрибута или до конца
        end = nxt.end() - len(rest) if nxt else len(rest)
        body = text[m.end():m.end() + end]
        out.append((m.group(1).strip(), body))
    return out


def main():
    added, modified = git_dates()
    rows = []
    for dirpath, _dirs, files in os.walk(os.path.join(REPO, "FormalConjectures")):
        for fn in files:
            if not fn.endswith(".lean"):
                continue
            full = os.path.join(dirpath, fn)
            rel = os.path.relpath(full, REPO)
            try:
                text = open(full, encoding="utf-8", errors="replace").read()
            except OSError:
                continue
            if "SimpleGraph" not in text:
                continue
            if "sorry" not in text:
                continue
            for kind, body in blocks(text):
                if "test" in kind:
                    continue
                if not SORRY.search(body):
                    continue
                dm = DECL.search(body)
                name = dm.group("name") if dm else "?"
                sig = re.sub(r"\s+", " ", body[:2200])
                invs = []
                for tok, short in TOKENS.items():
                    if tok in sig and short not in invs:
                        invs.append(short)
                if not invs:
                    continue
                conn = bool(re.search(r"\w+\.Connected|IsKConnected|hConn", sig))
                fin = bool(re.search(r"Fintype|Fin \d|Fin n|Fin\b", sig))
                ineq = bool(re.search(r"[≤≥<>]", sig))
                univ = bool(re.search(r"^\s*theorem", body)) and "∃ c" not in sig[:200]
                rows.append({
                    "file": rel,
                    "name": name,
                    "kind": kind.strip(),
                    "invariants": sorted(invs),
                    "connected": conn,
                    "fintype": fin,
                    "ineq": ineq,
                    "added": added.get(rel, "?"),
                    "modified": modified.get(rel, "?"),
                    "sig": sig[:700],
                })
    # скоринг: свежесть + число инвариантов + связность + универсальность
    def score(r):
        s = 0
        a = r["added"]
        if a >= "2026-10":
            s += 6
        elif a >= "2026-06":
            s += 4
        elif a >= "2026-01":
            s += 2
        s += min(len(r["invariants"]), 5)
        if r["connected"]:
            s += 2
        if r["fintype"]:
            s += 1
        if r["ineq"]:
            s += 2
        if not r["ineq"]:
            s -= 2
        return s

    rows.sort(key=lambda r: (r["added"], score(r)), reverse=True)
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    json.dump({"head": subprocess.run(["git", "rev-parse", "HEAD"], cwd=REPO,
                                       capture_output=True, text=True).stdout.strip(),
               "count": len(rows), "rows": rows},
              open(OUT, "w"), ensure_ascii=False, indent=1)
    print("кандидатов с точными инвариантами: %d  ->  %s" % (len(rows), OUT))
    for r in rows[:80]:
        print("%-11s %-2s %-3s conn=%d %-30s %s" % (
            r["added"], score(r), "n%d" % len(r["invariants"]), int(r["connected"]),
            ",".join(r["invariants"])[:30], r["name"][:30]))
    return 0


if __name__ == "__main__":
    sys.exit(main())
