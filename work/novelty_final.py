#!/usr/bin/env python3
"""Final novelty screening for the multi-hunt target set.

Combines three sources, in order of reliability:
  1. local Palomar dump (work/research/palomar_recent.json, 200 newest entries)
     with targeted regex patterns per candidate,
  2. live Palomar API search per candidate,
  3. GitHub search on google-deepmind/formal-conjectures (open issues + open PRs),
     plus a scan of the newest PR titles.

Respects the unauthenticated limits (search: 10/min, core: 60/h) by spacing
requests and caching everything to work/tmp/novelty_final.json.
"""

from __future__ import annotations

import json
import re
import time
import urllib.parse
import urllib.request
from pathlib import Path

HERE = Path(__file__).resolve().parent
CACHE = HERE / "tmp" / "novty_final.json"
CACHE = HERE / "tmp" / "novelty_final.json"
DUMP = HERE / "research" / "palomar_recent.json"
PALOMAR_API = "https://data.palomar-registry.org/api/v1/results"
GH_REPO = "google-deepmind/formal-conjectures"
UA = {"User-Agent": "lean-lab-novelty/1.0"}

# candidate -> regexes (case-insensitive) looking for a claim on this conjecture
CAND = {
    "wowii-133": [r"conjecture\s*#?\s*133", r"independent\s+length", r"wowii?\s*133"],
    "wowii-189": [r"conjecture\s*#?\s*189", r"even\s+distance", r"wowii?\s*189"],
    "wowii-199": [r"conjecture\s*#?\s*199", r"induced\s+tree.{0,60}connectivity", r"wowii?\s*199"],
    "wowii-40": [r"conjecture\s*#?\s*40\b", r"wowii?\s*40"],
    "reed": [r"reed.{0,40}(chromatic|omega|delta)", r"(chromatic|omega).{0,40}reed", r"2\s*\\chi"],
    "sheehan": [r"sheehan", r"second\s+hamiltonian", r"4-regular.{0,60}hamiltonian"],
    "totalcolor": [r"total\s+colou?ring", r"total\s+chromatic", r"chi''"],
    "tuza": [r"tuza", r"triangle\s+(cover|pack)"],
    "burning": [r"burning\s+number", r"bonato"],
    "dean": [r"\bdean\b", r"divisible\s+by\s+(3|k)", r"thomassen.{0,60}cycle"],
    "linearb": [r"linear\s+arboricity"],
}


def get(url: str, tries: int = 3) -> dict | None:
    for i in range(tries):
        try:
            req = urllib.request.Request(url, headers=UA)
            with urllib.request.urlopen(req, timeout=45) as r:
                return json.loads(r.read().decode("utf-8", "replace"))
        except urllib.error.HTTPError as e:
            if e.code == 403:
                time.sleep(25 + 15 * i)
                continue
            return {"error": str(e)}
        except Exception as e:  # noqa: BLE001
            return {"error": str(e)}
    return {"error": "rate limited"}


def gh_search(q: str, per_page: int = 15) -> list[dict]:
    url = (
        "https://api.github.com/search/issues?q="
        + urllib.parse.quote(f"repo:{GH_REPO} {q}")
        + f"&per_page={per_page}&sort=created&order=desc"
    )
    d = get(url)
    if not d or "items" not in d:
        return [{"error": (d or {}).get("error", "no items")}]
    return [
        {
            "number": it["number"],
            "state": it["state"] + ("/merged" if it.get("pull_request") and it.get("closed_at") else ""),
            "title": it["title"][:110],
            "kind": "PR" if "pull_request" in it else "issue",
        }
        for it in d["items"]
    ]


def dump_scan(patterns: list[str]) -> list[dict]:
    if not DUMP.exists():
        return []
    blob = json.loads(DUMP.read_text(encoding="utf-8", errors="replace"))
    out = []
    rx = [re.compile(p, re.I) for p in patterns]
    for e in blob.get("entries", []):
        parts = [e.get("title") or "", e.get("abstract") or "", e.get("path") or ""]
        for k in ("formalization", "classification", "authors"):
            v = e.get(k)
            parts.append(json.dumps(v, ensure_ascii=False) if not isinstance(v, str) else v)
        hay = " ".join(parts)
        if any(r.search(hay) for r in rx):
            out.append(
                {
                    "id": e.get("id"),
                    "status": e.get("status"),
                    "confidence": (e.get("trust") or {}).get("confidence")
                    if isinstance(e.get("trust"), dict)
                    else None,
                    "title": (e.get("title") or "")[:90],
                    "abs": (e.get("abstract") or "")[:220],
                }
            )
    return out


def api_search(q: str) -> list[dict]:
    url = PALOMAR_API + "?limit=10&q=" + urllib.parse.quote(q)
    d = get(url)
    if not d:
        return []
    entries = d.get("results") or d.get("entries") or d.get("items") or []
    return [
        {
            "id": e.get("id"),
            "status": e.get("status"),
            "kind": e.get("result_type") or e.get("kind"),
            "claim": e.get("claim_type") or e.get("claim"),
            "confidence": (e.get("trust") or {}).get("confidence") if isinstance(e.get("trust"), dict) else None,
            "title": (e.get("title") or "")[:90],
            "abs": (e.get("abstract") or "")[:220],
        }
        for e in entries
    ]


def main() -> None:
    CACHE.parent.mkdir(exist_ok=True)
    out: dict[str, object] = {}
    for name, pats in CAND.items():
        rec: dict[str, object] = {"patterns": pats}
        rec["dump"] = dump_scan(pats)
        q = name.replace("wowii-", "written on the wall conjecture ").replace(" ", " ")
        if name.startswith("wowii"):
            q = "written on the wall " + name.split("-")[1]
        rec["api"] = api_search(q if name.startswith("wowii") else name)
        out[name] = rec
        print(f"[palomar] {name}: dump={len(rec['dump'])} api={len(rec['api'])}")
        for h in rec["dump"][:3]:
            print("   dump:", h["id"], h["status"], h["title"][:70])
        for h in rec["api"][:3]:
            print("   api :", h["id"], h["status"], h["title"][:70])
        time.sleep(1.0)

    gh_queries = [
        ("reed", "Reed in:title"),
        ("sheehan", "Sheehan in:title"),
        ("totalcolor", "total coloring in:title"),
        ("totalcolor2", "total colouring"),
        ("tuza", "Tuza in:title"),
        ("burning", "burning in:title"),
        ("dean", "2605.02731"),
        ("dean2", "Dean in:title"),
        ("wowii_new", "Written on the Wall in:title"),
        ("graph_ce", "counterexample graph in:title"),
    ]
    for name, q in gh_queries:
        res = gh_search(q)
        out.setdefault("github", {})[q] = res
        print(f"[github] {q!r}: " + ("; ".join(f"{r.get('kind')}#{r.get('number')}[{r.get('state')}] {r.get('title','')[:56]}" for r in res[:6]) or "none"))
        time.sleep(6.5)

    recent = get(f"https://api.github.com/repos/{GH_REPO}/pulls?state=open&per_page=100&sort=created&direction=desc")
    if isinstance(recent, list):
        titles = [f"#{p['number']} {p['title'][:100]}" for p in recent]
        out["recent_open_prs"] = titles
        g = [t for t in titles if re.search(r"graph|wall|color|colour|hamilton|tree|match|burn|tuza|reed|cycle|induced", t, re.I)]
        print(f"[github] open PRs mentioning graph topics: {len(g)} of {len(titles)}")
        for t in g[:30]:
            print("   ", t)

    CACHE.write_text(json.dumps(out, indent=2, ensure_ascii=False))
    print("wrote", CACHE)


if __name__ == "__main__":
    main()
