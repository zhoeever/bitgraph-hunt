#!/usr/bin/env python3
"""work/claims_all.py — заявки (открытые PR + Palomar) по ВСЕМ свежим кандидатам.

Ключ для поиска в PR: точный идентификатор утверждения (erdos_151,
GraphConjecture133, tx_graffiti_conjecture_3), номер задачи, имя файла.
Для Palomar — те же ключи по вытянутым заголовкам/theorem.

Выход: work/tmp/claims_all.json + таблица (по дате добавления).
"""
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
RES = os.path.join(HERE, "research")
CAND = os.path.join(HERE, "tmp", "fresh_candidates.json")
PRS = os.path.join(RES, "prs_open_all.json")
PAL = os.path.join(RES, "palomar_salvaged.json")
PAL2 = os.path.join(RES, "palomar_recent.json")
OUT = os.path.join(HERE, "tmp", "claims_all.json")


def load_prs():
    blobs = []
    p = PRS
    if os.path.exists(p):
        d = json.load(open(p))
        items = d if isinstance(d, list) else d.get("items", [])
        for it in items:
            blobs.append(((it.get("title") or "") + " " + (it.get("body") or "")).lower())
    return blobs


def load_palomar():
    out = []
    if os.path.exists(PAL):
        for e in json.load(open(PAL)):
            out.append(" ".join(str(e.get(k, "")) for k in ("id", "title", "url", "theorem")).lower())
    if os.path.exists(PAL2):
        d = json.load(open(PAL2))
        for e in d.get("entries", []):
            blob = json.dumps(e, ensure_ascii=False).lower()
            out.append(blob)
    return out


def keys_for(cand):
    ks = set()
    nm = cand["name"]
    base = nm.split(".")[0]
    ks.add(base.lower())
    f = cand["file"]
    m = re.search(r"GraphConjecture(\d+)", f)
    if m:
        ks.add("conjecture %s" % m.group(1))
        ks.add("wowii %s" % m.group(1))
        ks.add("written on the wall ii %s" % m.group(1))
        ks.add(("graphconjecture%s" % m.group(1)).lower())
    m = re.search(r"ErdosProblems/(\d+)", f)
    if m:
        ks.add("erdos %s" % m.group(1))
        ks.add("erdős %s" % m.group(1))
        ks.add("problem %s" % m.group(1))
    m = re.search(r"Arxiv/([\d.]+)/", f)
    if m:
        ks.add(m.group(1))
    m = re.search(r"Mathoverflow/(\d+)", f)
    if m:
        ks.add(m.group(1))
    return [k for k in ks if len(k) >= 4]


def main():
    prs = load_prs()
    pals = load_palomar()
    print("PR blob: %d, Palomar blob: %d" % (len(prs), len(pals)))
    cands = json.load(open(CAND))["candidates"]
    rows = []
    for c in cands:
        ks = keys_for(c)
        if not ks:
            continue
        pr = sum(1 for b in prs if any(k in b for k in ks))
        pa = sum(1 for b in pals if any(k in b for k in ks))
        rows.append({
            "name": c["name"], "file": c["file"], "added": c["added"], "modified": c["modified"],
            "invariants": c["invariants"], "connected": c["connected"], "ineq": c["ineq"],
            "fintype": c["fintype"], "keys": ks, "pr": pr, "pal": pa,
        })
    rows.sort(key=lambda r: (r["added"], -(r["ineq"] + r["connected"])), reverse=True)
    json.dump(rows, open(OUT, "w"), ensure_ascii=False, indent=1)
    print("%-11s %-4s %-4s %-3s %-3s %-32s %s" % ("added", "PR", "Pal", "Cn", "In", "name", "file"))
    for r in rows:
        if r["pr"] + r["pal"] == 0 and not r["ineq"]:
            continue
        print("%-11s %-4d %-4d %-3s %-3s %-32s %s" % (
            r["added"], r["pr"], r["pal"], int(r["connected"]), int(r["ineq"]),
            r["name"][:32], r["file"].replace("FormalConjectures/", "")))
    print("\n -> %s (%d строк)" % (OUT, len(rows)))
    return 0


if __name__ == "__main__":
    sys.exit(main())
