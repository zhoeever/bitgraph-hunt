#!/usr/bin/env python3
"""Novelty filter for the multi-hunt: for each candidate hypothesis, check
   - the local Palomar dump (work/research/palomar_recent.json), and
   - the live Palomar JSON API, and
   - GitHub open PRs/issues on google-deepmind/formal-conjectures,
and record whether the hypothesis is already solved / disproved / claimed.

Writes work/tmp/novelty.json. Network failures degrade to the local dump only
and are recorded per-candidate so a night run never trusts a stale "clean".
"""

from __future__ import annotations

import json
import re
import sys
import urllib.parse
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent
RESEARCH = ROOT / "research"
OUT = ROOT / "tmp" / "novelty.json"

# (key, lean theorem name, source file, extra search terms)
CANDIDATES = [
    ("WOWII-40",  "conjecture40",  "WrittenOnTheWallII/GraphConjecture40.lean",
     ["conjecture 40", "induced forest", "path cover"]),
    ("WOWII-133", "conjecture133", "WrittenOnTheWallII/GraphConjecture133.lean",
     ["conjecture 133", "induced path", "radius"]),
    ("WOWII-189", "conjecture189", "WrittenOnTheWallII/GraphConjecture189.lean",
     ["conjecture 189", "hamiltonian path", "dist_even"]),
    ("WOWII-199", "conjecture199", "WrittenOnTheWallII/GraphConjecture199.lean",
     ["conjecture 199", "vertex connectivity", "hamiltonian"]),
    ("WOWII-72",  "conjecture72",  "WrittenOnTheWallII/GraphConjecture72.lean",
     ["conjecture 72", "induced tree", "eccentricity"]),
    ("WOWII-84",  "conjecture84",  "WrittenOnTheWallII/GraphConjecture84.lean",
     ["conjecture 84", "induced tree", "radius"]),
    ("BURNING",   "burning_number_conjecture", "Paper/BurningNumberConjecture.lean",
     ["burning number", "sqrt"]),
    ("REED",      "reed_omega_delta_chi_conjecture_for_finite_graphs",
     "Paper/ReedOmegaDeltaChi.lean", ["reed", "chromatic", "clique"]),
    ("LINEARARB", "linear_arboricity_conjecture",
     "Wikipedia/LinearArboricityConjecture.lean", ["linear arboricity"]),
    ("TOTALCOLOR", "total_coloring_conjecture",
     "Wikipedia/TotalColoringConjecture.lean", ["total coloring", "behzad"]),
    ("TUZA",      "tuza_conjecture", "Wikipedia/TuzaConjecture.lean",
     ["tuza", "triangle", "cover"]),
    ("VIZING",    "vizing_conjecture", "Wikipedia/VizingConjecture.lean",
     ["vizing", "domination"]),
    ("BONDY",     "bondy_conjecture", "Arxiv/2606.03696/BondyLongestCycles.lean",
     ["bondy", "longest cycle", "connected"]),
    ("DEAN",      "dean_conjecture", "Arxiv/2605.02731/DeanCycles.lean",
     ["dean", "cycle", "divisible"]),
    ("SHEEHAN",   "sheehan_conjecture", "Wikipedia/LovaszPlummerConjecture.lean",
     ["sheehan", "hamiltonian", "4-regular"]),
    ("RECON",     "reconstruction_conjecture", "Wikipedia/ReconstructionConjecture.lean",
     ["reconstruction", "ulam"]),
    ("GYARFAS",   "gyarfas_sumner_conjecture", "Wikipedia/GyarfasSumnerConjecture.lean",
     ["gyarfas", "sumner", "claw"]),
    ("MEYNIEL",   "meyniel_conjecture", "Wikipedia/MeynielConjecture.lean",
     ["meyniel", "cop"]),
    ("ALSPACH",   "alspach_conjecture", "Wikipedia/AlspachConjecture.lean",
     ["alspach", "decomposition"]),
    ("BERGEFUL",  "berge_fulkerson_conjecture", "Wikipedia/BergeFulkersonConjecture.lean",
     ["berge", "fulkerson", "matching"]),
    ("KOTZIG",    "kotzig_conjecture", "Paper/KotzigConjecture.lean",
     ["kotzig", "edge-antimagic"]),
    ("RINGEL",    "ringel_conjecture", "Paper/RingelConjecture.lean",
     ["ringel", "graceful", "tree"]),
    ("HAJOS",     "hajos_conjecture", "Wikipedia/HajosConjecture.lean",
     ["hajos", "subdivision", "chromatic"]),
    ("TXG3",      "tx_graffiti_conjecture_3", "Arxiv/2507.17780/3.lean",
     ["tx graffiti", "independence", "matching", "regular"]),
]

PALOMAR_API = "https://data.palomar-registry.org/api/v1/results"
GH_REPO = "google-deepmind/formal-conjectures"


def fetch(url: str, timeout: int = 25):
    req = urllib.request.Request(url, headers={
        "User-Agent": "lean-lab-multi-hunt/1.0",
        "Accept": "application/json",
    })
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return json.loads(r.read().decode("utf-8", "replace"))


def local_palomar(terms: list[str]):
    path = RESEARCH / "palomar_recent.json"
    if not path.exists():
        return None
    blob = json.loads(path.read_text(encoding="utf-8", errors="replace"))
    entries = blob.get("entries", blob if isinstance(blob, list) else [])
    hits = []
    low = [t.lower() for t in terms]
    for e in entries:
        text = json.dumps(e).lower()
        if any(t in text for t in low):
            hits.append({"id": e.get("id"), "title": e.get("title"),
                         "status": e.get("status") or e.get("result_type")})
    return {"source": "local_dump", "n_total": len(entries), "hits": hits}


def api_palomar(q: str):
    url = PALOMAR_API + "?" + urllib.parse.urlencode({"q": q, "trust": "all"})
    data = fetch(url)
    items = data.get("results") or data.get("entries") or data.get("items") or []
    return [{"id": i.get("id"), "title": i.get("title"),
             "status": i.get("status") or i.get("result_type")}
            for i in items][:12]


def github(q: str, per_page: int = 15):
    issues = fetch(
        "https://api.github.com/search/issues?" + urllib.parse.urlencode(
            {"q": f"repo:{GH_REPO} {q}", "per_page": per_page, "sort": "updated"}),
        timeout=30)
    out = []
    for it in issues.get("items", []):
        out.append({
            "number": it.get("number"),
            "title": (it.get("title") or "")[:110],
            "state": it.get("state"),
            "is_pr": "pull_request" in it,
            "updated": (it.get("updated_at") or "")[:10],
        })
    return out


def main() -> int:
    online = "--offline" not in sys.argv
    report = {}
    for key, thm, src, extra in CANDIDATES:
        rec = {"theorem": thm, "file": src, "network": online}
        rec["palomar_local"] = local_palomar([thm] + extra)
        # words that pin the exact conjecture id
        q = thm if not thm.startswith("conjecture") else thm
        nums = re.findall(r"\d+", thm)
        queries = [q]
        if nums:
            queries.append(f"GraphConjecture{nums[0]}")
        if online:
            try:
                merged, seen = [], set()
                for qq in queries[:2]:
                    for h in api_palomar(qq):
                        if h["id"] not in seen:
                            seen.add(h["id"])
                            merged.append(h)
                rec["palomar_api"] = merged
            except Exception as e:            # noqa: BLE001
                rec["palomar_api"] = f"ERROR {type(e).__name__}: {e}"
            try:
                terms = [nums[0]] if nums else extra[:1] + extra[1:2]
                gh = github(" ".join(str(t) for t in terms))
                if not gh and extra:
                    gh = github(extra[0])
                rec["github"] = gh
            except Exception as e:            # noqa: BLE001
                rec["github"] = f"ERROR {type(e).__name__}: {e}"
        report[key] = rec
        print(f"--- {key} ({thm})")
        pl = rec.get("palomar_api", rec["palomar_local"])
        if isinstance(pl, list):
            for h in pl:
                print(f"    palomar: {h['id']} :: {str(h['title'])[:80]} :: {h['status']}")
        else:
            for h in (pl or {}).get("hits", [])[:6]:
                print(f"    palomar(local): {h['id']} :: {str(h['title'])[:80]}")
        gh = rec.get("github")
        if isinstance(gh, list):
            for g in gh[:8]:
                tag = "PR" if g["is_pr"] else "ISS"
                print(f"    gh {tag}#{g['number']} [{g['state']}] {g['title']} @{g['updated']}")
        elif gh:
            print(f"    gh: {gh}")
    OUT.parent.mkdir(exist_ok=True)
    OUT.write_text(json.dumps(report, indent=1))
    print(f"\nwrote {OUT}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
