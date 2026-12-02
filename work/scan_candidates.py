#!/usr/bin/env python3
"""Scan the local formal-conjectures archive for OPEN graph hypotheses on finite
simple graphs whose statement depends on combinatorial invariants we can compute
fast (n, m, f, b, p, alpha, mu, rad, diam, ...).

Output: JSON list of candidate statements with the invariant set of each, so the
multi-hunt can be assembled from machine-readable data instead of eyeballing.
"""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ARCHIVE = ROOT / "research" / "formal-conjectures-HEAD" / "FormalConjectures"

# Directories in scope for this campaign.
SCAN_DIRS = ["WrittenOnTheWallII", "TxGraffiti", "Arxiv", "Paper", "Wikipedia",
             "Other", "Books", "Mathoverflow", "GreensOpenProblems", "Kourovka"]

# Invariants our pipeline can already serve or is planned to serve.
# key -> regex matching either the Lean identifier or a docstring mention.
INVARIANTS = {
    "n":      [r"Fintype\.card", r"\bn G\b"],
    "m":      [r"card.*EdgeSet", r"EdgeSet\.card", r"\bm G\b", r"\bG\.card\b"],
    "f":      [r"largestInducedForestSize"],
    "b":      [r"\bb G\b", r"largestInducedBipartite"],
    "p":      [r"pathCoverNumber", r"spanningLinearForest"],
    "alpha":  [r"indepNum", r" independence number"],
    "mu":     [r"matchingNumber", r"\bmu G\b"],
    "rad":    [r"G\.radius"],
    "diam":   [r"G\.diam", r"diameter"],
    "tree":   [r"largestInducedTreeSize"],
    "girth":  [r"G\.girth"],
    "kappa":  [r"vertexConnectivity"],
    "tau":    [r"vertexCoverNumber"],
    "delta":  [r"minimumVertexDegree", r"\bG\.minDegree\b"],
    "Lambda": [r"maxDegree"],
    "Ls":     [r"\bLs G\b", r"maximumLeafSpanningTree"],
    "Hp":     [r"IsHamiltonian", r"hamiltonian"],
    "residue": [r"residue"],
    "chi":    [r"chromaticNumber", r"Clr\.numColors"],
    "dom":    [r"dominationNumber", r"IsDominating"],
    "avgEcc": [r"averageEccentricity", r"avgEcc"],
    "eccset": [r"eccSet", r"maxEccentricityVertices"],
    "indepN": [r"indepNeighborsCard", r"averageIndepNeighbors"],
    "degL2":  [r"degreeL2Norm"],
    "alphaCore": [r"alphaCore"],
    "triameter": [r"triameter"],
    "wiener": [r"[Ww]iener"],
    "dom":    [r"dominationNumber", r"IsDominating"],
    "linarb": [r"linearArboricity"],
    "arb":    [r"[Aa]rboricity"],
    "tau3":   [r"triangleCoverNumber"],
    "nu3":    [r"trianglePackingNumber"],
    "burn":   [r"burningNumber"],
    "omega":  [r"cliqueNumber", r"Clique", r"G\.omega"],
    "chiP":   [r"edgeChromaticNumber", r"chromaticIndex", r"\bChi\b"],
    "distEven": [r"distEven", r"secondSmallestDegree"],
    "path":   [r"\bpath G\b", r"longestInducedPath", r"inducedPath"],
    "degs":   [r"degreeL2Norm", r"maxDegree", r"minDegree", r"averageDegree"],
}

DOC_RE = re.compile(r"^-/\*\n(.*?)\n-/^", re.S | re.M)
# Attribute may span lines: @[category research open, AMS 5, formal_proof using ...]
ATTR_RE = re.compile(r"@?\[[^\]]*category[^\]]*\]", re.S)
THM_RE = re.compile(r"^\s*(?:theorem|example|lemma)\s+([A-Za-z0-9_.`]+)", re.M)


def strip_comments(src: str) -> str:
    """Drop block comments (incl. nested docstrings) and line comments."""
    out, i, depth = [], 0, 0
    n = len(src)
    while i < n:
        if src.startswith("/-", i):
            depth += 1
            i += 2
            if i < n and src[i] == "-":
                i += 1
            continue
        if src.startswith("-/", i):
            if depth:
                depth -= 1
            i += 2
            continue
        if depth == 0 and src.startswith("--", i):
            j = src.find("\n", i)
            i = n if j < 0 else j
            continue
        out.append(src[i])
        i += 1
    return "".join(out)


def theorem_blocks(src: str):
    """Yield (attrs, name, statement, has_sorry) per top-level declaration.

    Blocks run from the attribute list down to the next top-level declaration, so
    the `:= by sorry` body is attributed to the theorem it belongs to.
    """
    lines = src.split("\n")
    starts = []
    for idx, ln in enumerate(lines):
        if re.match(r"^(theorem|lemma|example)\b", ln) or re.match(r"^@\[", ln):
            starts.append(idx)
    # merge attribute lines into the following declaration
    blocks = []
    k = 0
    while k < len(lines):
        ln = lines[k]
        if ln.startswith("@[") or re.match(r"^(theorem|lemma|example)\b", ln):
            j = k
            attr_text = []
            # gather attributes (possibly multiline)
            while j < len(lines) and lines[j].startswith("@["):
                buf, depth = "", 0
                while j < len(lines):
                    buf += lines[j] + "\n"
                    depth += lines[j].count("[") - lines[j].count("]")
                    j += 1
                    if depth <= 0:
                        break
                attr_text.append(buf)
            if j >= len(lines) or not re.match(r"^(theorem|lemma|example)\b", lines[j]):
                k = j if j > k else k + 1
                continue
            start = j
            j += 1
            while j < len(lines) and not re.match(r"^(theorem|lemma|example)\b|@\[", lines[j]):
                j += 1
            body = "\n".join(lines[start:j])
            blocks.append(("\n".join(attr_text), body, start + 1, j))
            k = j
        else:
            k += 1
    return blocks


def docstring_before(src: str, line_no: int) -> str:
    seg = "\n".join(src.split("\n")[:line_no])
    m = None
    for m in re.finditer(r"/-!\s*\n(.*?)\n\s*-/", seg, re.S):
        pass
    if not m:
        # fall back to the last plain doc block
        mm = None
        for mm in re.finditer(r"/-\n(.*?)\n-/", seg, re.S):
            pass
        m = mm
    return m.group(1) if m else ""


def analyze(path: Path):
    src = path.read_text(encoding="utf-8", errors="replace")
    code = strip_comments(src)
    results = []
    for attrs, body, lo, hi in theorem_blocks(code):
        if "sorry" not in body:
            continue
        cat = ""
        m = re.search(r"category\s+([a-z]+[a-z ]*?)[,\]]", attrs.replace("\n", " ") + ",")
        if m:
            cat = m.group(1).strip()
        has_fp = "formal_proof" in attrs
        nm = THM_RE.search(body)
        name = nm.group(1) if nm else "?"
        doc = docstring_before(src, lo)
        invs = [k for k, pats in INVARIANTS.items()
                if any(re.search(p, body) or re.search(p, doc) for p in pats)]
        graphish = "SimpleGraph" in body or re.search(r"\bG\b", body) is not None
        if not graphish or not invs:
            continue
        vars_block = "\n".join(re.findall(r"^variable .*$", code, re.M))
        results.append({
            "file": str(path.relative_to(ARCHIVE.parent)),
            "theorem": name,
            "category": cat or "UNTAGGED",
            "external_proof_claim": has_fp,
            "invariants": sorted(invs),
            "line": lo,
            "statement_head": " ".join(body.split("\n")[0:3])[:220],
            "full_statement": " ".join(body.split())[:1400],
            "vars": vars_block,
            "doc_head": " ".join(doc.split())[:300],
        })
    return results


def main() -> int:
    out = []
    for d in SCAN_DIRS:
        base = ARCHIVE / d
        if not base.is_dir():
            continue
        for path in sorted(base.rglob("*.lean")):
            out.extend(analyze(path))

    def clean(s):
        """Keep only the proposition: cut at the proof body so trailing
        sanity-check examples in the same block cannot leak in."""
        s = " ".join(s.split())
        m = re.search(r":=\s*by\s+sorry|:=\s*sorry", s)
        return s[: m.start()] if m else s[:1400]

    for r in out:
        r["prop"] = clean(r["full_statement"])
    # Truly open for a counterexample hunt: open category, no external proof claim.
    open_clean = [r for r in out if r["category"] == "research open"
                  and not r["external_proof_claim"]]
    solved_claim = [r for r in out if r["external_proof_claim"]]
    untagged = [r for r in out if r["category"] == "UNTAGGED"]

    print(f"scanned decls with sorry + graph invariants: {len(out)}")
    print(f"  research open, no external proof  : {len(open_clean)}")
    print(f"  has formal_proof claim (excluded) : {len(solved_claim)}")
    print(f"  untagged (needs manual read)      : {len(untagged)}")
    print()
    CORE = {"n", "m", "f", "b", "p", "alpha", "mu", "rad", "diam"}
    # Asymptotic / infinite statements cannot be falsified by one small finite graph.
    ASYM = re.compile(r"atTop|∃ᶠ|∀ᶠ|Cardinal|ℵ|∃ N : ℕ|\bFilter|∃ c : ℝ, 0 < c ∧ ∃")

    def falsifiable(r):
        txt = r["prop"]
        if ASYM.search(txt):
            return False
        # G may be bound by `variable` rather than in the signature.
        txt2 = txt + " " + r.get("vars", "")
        has_G = bool(re.search(r"G : SimpleGraph", txt2)) or bool(re.search(r"\bG\b", txt))
        return has_G and bool(re.search(r"Connected|Fintype|Fin ", txt2))

    def core_hits(r):
        return sorted(CORE & set(r["invariants"]))

    open_clean = [r for r in open_clean if falsifiable(r)]
    open_clean.sort(key=lambda r: (-len(core_hits(r)), r["file"]))

    print(f"  falsifiable-by-one-finite-connected-graph: {len(open_clean)}")
    print()
    print("=== OPEN CANDIDATES (ranked by core-invariant coverage) ===")
    for r in open_clean:
        print(f"{r['file']}:{r['line']}  {r['theorem']}  inv={','.join(r['invariants'])}"
              f"  CORE={','.join(core_hits(r))}")
        print(f"    {r['prop'][:200]}")
    ROOT.joinpath("tmp", "candidates_raw.json").write_text(json.dumps(out, indent=1))
    ROOT.joinpath("tmp", "candidates_open.json").write_text(
        json.dumps(open_clean, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main())
