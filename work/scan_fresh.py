#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""work/scan_fresh.py — свежий отбор открытых графовых гипотез.

Читает живой клон work/research/formal-conjectures-HEAD (git log даёт даты
добавления/изменения файла без обращения к API) и вытаскивает все заголовки

    @[category research open, ...]
    theorem <name> ... := by sorry

из файлов, говорящих про конечные графы (SimpleGraph).

Для каждого кандидата: added / modified (iso-дата коммита), ссылка из docblock,
имя, сигнатура, распознанные инварианты, признак «неравенство», признак
Fintype/Connected.

Выход: work/tmp/fresh_candidates.json + таблица на stdout. Только чтение.
"""
from __future__ import annotations

import json
import os
import re
import subprocess
import sys
from datetime import datetime, timezone

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.join(HERE, "research", "formal-conjectures-HEAD")
OUT = os.path.join(HERE, "tmp", "fresh_candidates.json")

PRIO = ("gamma gamma_t gamma_r gamma_c gamma_i zf prop alpha mu beta rad diam f_forest b_bip "
        "p_path chi omega ham cyc conn tree deg dom_sat indep_p pack residue energy").split()

# ------------------------------------------------------------------ даты
def git_dates():
    """path -> (added_date, modified_date, last_subject)."""
    p = subprocess.run(
        ["git", "log", "--name-status", "--date=short",
         "--pretty=format:@%ad|%h|%s", "--", "FormalConjectures"],
        cwd=REPO, capture_output=True, text=True, check=True).stdout
    added, modified, subj = {}, {}, {}
    date, cur_subj = "", ""
    for line in p.splitlines():
        if line.startswith("@"):
            f = line[1:].split("|")
            date, cur_subj = f[0], f[2] if len(f) > 2 else ""
            continue
        parts = line.split("\t")
        if len(parts) < 2:
            continue
        st = parts[0]
        paths = parts[2:] if st[0] in "RC" else parts[1:]
        for f in paths:
            f = f.strip()
            if not f.endswith(".lean"):
                continue
            if f not in modified:
                modified[f] = date
                subj[f] = cur_subj
            if st.startswith("A") and f not in added:
                added[f] = date
    return {f: (added.get(f, modified[f]), modified[f], subj[f]) for f in modified}


# ------------------------------------------------------------- инварианты
INV = {
    "gamma":      r"dominationNumber|domination number",
    "gamma_t":    r"totalDominationNumber|total domination",
    "gamma_r":    r"[Rr]oman[Dd]omination|romanDomination",
    "gamma_c":    r"connectedDomination",
    "gamma_i":    r"independentDomination",
    "zf":         r"zeroForcing|zero forcing",
    "prop":       r"propagation|dynamic monopol|targetSetNumber",
    "alpha":      r"indepNum|independence number|independenceNumber",
    "mu":         r"matchingNumber|matching number",
    "beta":       r"vertexCover|coveringNumber",
    "rad":        r"\bradius\b",
    "diam":       r"\bdiameter\b|\bdiam\b",
    "f_forest":   r"largestInducedForestSize|inducedForest|decycling|feedbackVertex|arboricity",
    "b_bip":      r"largestInduced.{0,20}[Bb]ipartite|bipartiteNumber|oddCycleTransversal",
    "p_path":     r"pathCoverNumber|spanningLinearForest|linearForest|pathCover",
    "chi":        r"chromatic|\bchi\b",
    "omega":      r"cliqueNum|clique number",
    "ham":        r"[Hh]amilton",
    "cyc":        r"girth|circumference|cycleLength|oddGirth|Cycles?",
    "conn":       r"[Vv]ertexConnectivity|[Ee]dgeConnectivity|connectivity",
    "tree":       r"[Ii]nducedTree|treeSize|treewidth",
    "deg":        r"maxDegree|minDegree|averageDegree|maximum degree|minimum degree",
    "dom_sat":    r"saturationNumber|minorSaturation",
    "indep_p":    r"independentPath|dissociation",
    "pack":       r"[Pp]acking|kTuple",
    "residue":    r"residue|annihilation",
    "energy":     r"[Ee]nergy|spectral|largestEigenvalue|adjacencyMatrix|Randic|Wiener|Harary",
}

STMT = re.compile(r"@\[category research(?P<kind>[^\]]*)\]\s*\n(?P<body>.*?)(?=\n@\[category |\Z)",
                  re.A | re.S)


def docblock_before(text, pos, maxlen=900):
    head = text[:pos]
    m = re.search(r"/-\n(?P<d>.*?)-/\s*\Z", head, re.A | re.S)
    return m.group("d").strip()[:maxlen] if m else ""


def scan_file(path, rel):
    with open(path, "r", encoding="utf-8", errors="replace") as fh:
        text = fh.read()
    if "SimpleGraph" not in text:
        return []
    out = []
    for m in STMT.finditer(text):
        if "open" not in m.group("kind"):
            continue
        body = m.group("body")
        if not re.search(r"(?m)^\s*(<\s*)?sorry\b", body):
            continue
        hm = re.match(r"(?P<kw>theorem|lemma|example|def)\s+(?P<name>[^\s(:{]+)", body.strip())
        if not hm:
            continue
        sig = re.split(r":=\s*by|:=\s*$|\bwhere\b", body.strip(), maxsplit=1, flags=re.A)[0]
        head = sig + " " + body[:400]
        invs = [k for k, rx in INV.items() if re.search(rx, head, re.A | re.I)]
        doc = docblock_before(text, m.start())
        rm = re.search(r"\[([^\]]{0,120})\]\((https?://[^)]+)\)", doc)
        ref = ("%s %s" % (rm.group(1), rm.group(2))) if rm else ""
        out.append({
            "file": rel,
            "name": hm.group("name"),
            "kw": hm.group("kw"),
            "ineq": bool(re.search(r"[≤≥<>]", sig)),
            "fintype": bool(re.search(r"Fintype|Finite|finset|List\.", head)),
            "connected": bool(re.search(r"[Cc]onnected", sig + " " + doc, re.A)),
            "invariants": invs,
            "signature": " ".join(sig.split())[:700],
            "doc": doc[:600],
            "ref": ref[:200],
        })
    return out


def main():
    if not os.path.isdir(REPO):
        print("нет клона " + REPO, file=sys.stderr)
        return 2
    dates = git_dates()
    cands = []
    for root, _dirs, files in os.walk(os.path.join(REPO, "FormalConjectures")):
        for fn in files:
            if not fn.endswith(".lean"):
                continue
            p = os.path.join(root, fn)
            rel = os.path.relpath(p, REPO)
            try:
                got = scan_file(p, rel)
            except OSError:
                continue
            for c in got:
                a, md, subj = dates.get(rel, ("???", "???", ""))
                c["added"] = a
                c["modified"] = md
                c["last_commit"] = subj[:110]
                cands.append(c)
    for c in cands:
        c["prio"] = len(set(c["invariants"]) & set(PRIO))
        try:
            dt = datetime.strptime(c["modified"], "%Y-%m-%d").replace(tzinfo=timezone.utc)
            c["age_days"] = (datetime.now(timezone.utc) - dt).days
        except ValueError:
            c["age_days"] = 9999
        c["score"] = (c["prio"] * 3 + (0 if c["ineq"] else -6)
                      + max(0, 12 - c["age_days"] // 15))
    cands.sort(key=lambda c: (-c["score"], c["age_days"], c["file"]))
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    head = subprocess.run(["git", "rev-parse", "--short", "HEAD"], cwd=REPO,
                          capture_output=True, text=True).stdout.strip()
    with open(OUT, "w", encoding="utf-8") as fh:
        json.dump({"generated": datetime.now(timezone.utc).isoformat(timespec="seconds"),
                   "head": head, "count": len(cands), "candidates": cands},
                  fh, ensure_ascii=False, indent=1)
    print("открытых графовых утверждений с sorry: %d  (HEAD %s)" % (len(cands), head))
    print("%5s %10s %4s  %-26s %-38s %s" % ("score", "added", "age", "inv", "name", "file"))
    for c in cands[:80]:
        inv = ",".join(c["invariants"][:5])
        print("%5d %10s %4d  %-26s %-38s %s"
              % (c["score"], c["added"], c["age_days"], inv[:26], c["name"][:38], c["file"][22:]))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
