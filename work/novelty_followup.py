#!/usr/bin/env python3
"""Targeted, throttled follow-up for the novelty filter.

GitHub's unauthenticated search API allows ~10 requests/minute, so this helper
paces requests and only asks the questions left open by novelty_check.py.
"""

from __future__ import annotations

import json
import sys
import time
import urllib.parse
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "tmp" / "novelty_followup.json"
GH = "google-deepmind/formal-conjectures"


def get(url, timeout=30):
    req = urllib.request.Request(url, headers={
        "User-Agent": "lean-lab-multi-hunt/1.0", "Accept": "application/json"})
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return json.loads(r.read().decode("utf-8", "replace"))


def gh_search(q, per=20):
    url = "https://api.github.com/search/issues?" + urllib.parse.urlencode(
        {"q": f"repo:{GH} {q}", "per_page": per, "sort": "updated"})
    for attempt in range(4):
        try:
            return get(url)
        except urllib.error.HTTPError as e:
            if e.code == 403 and attempt < 3:
                time.sleep(25)
                continue
            raise
    return {"items": []}


def show(tag, q):
    d = gh_search(q)
    print(f"### {tag} :: q='{q}'  total={d.get('total_count')}")
    rows = []
    for it in d.get("items", []):
        title = (it.get("title") or "")[:100]
        state = it.get("state")
        kind = "PR" if "pull_request" in it else "ISS"
        merged = bool(it.get("pull_request", {}).get("merged_at")) if kind == "PR" else False
        up = (it.get("updated_at") or "")[:10]
        # only care about ones touching the conjecture
        flag = "  <<<" if any(k in title.lower() for k in
                              ["133", "conjecture 40", "#40", "4702", "wowii 40"]) else ""
        print(f"  {kind}#{it['number']} [{state}{'/merged' if merged else ''}] {title} @{up}{flag}")
        rows.append({"number": it["number"], "title": title, "state": state,
                     "merged": merged, "updated": up, "kind": kind})
    time.sleep(8)
    return rows


def main() -> int:
    res = {}
    for tag, q in [
        ("WOWII-40", "Conjecture 40 in:title"),
        ("WOWII-40b", "GraphConjecture40"),
        ("WOWII-133", "Conjecture 133 in:title"),
        ("WOWII-133b", "GraphConjecture133"),
        ("WOWII-189", "Conjecture 189 in:title"),
        ("BURNING", "burning in:title"),
        ("LINEARARB", "arboricity in:title"),
        ("TOTALCOLOR", "total colouring in:title"),
        ("TUZA", "tuza in:title"),
    ]:
        try:
            res[tag] = show(tag, q)
        except Exception as e:   # noqa: BLE001
            print(f"  ERROR {type(e).__name__}: {e}")
            res[tag] = f"ERROR {e}"

    # Palomar: read the abstracts that matter for the go/no-go decision
    print("\n### Palomar abstracts")
    pal = {}
    for pid in ["PALOMAR-2026-11-30-000021",   # TxGraffiti conjectures on graph invariants
                "PALOMAR-2026-11-03-000005",   # WOWII 84
                "PALOMAR-2026-11-30-000020",   # WOWII 72 false
                "PALOMAR-2026-11-28-000060"]:  # WOWII 199 kappa<=1
        try:
            d = get("https://data.palomar-registry.org/api/v1/results?" +
                    urllib.parse.urlencode({"id": pid}))
            for e in d.get("entries", []):
                print(f"\n-- {pid}: {e.get('title')}")
                print("   status:", e.get("status") or e.get("result_type"))
                ab = (e.get("abstract") or "").replace("\n", " ")
                print("   ", ab[:900])
                th = e.get("theorems") or e.get("statements") or []
                if th:
                    print("    theorems:", json.dumps(th)[:500])
            pal[pid] = d
        except Exception as e:   # noqa: BLE001
            print(f"-- {pid} ERROR {e}")
        time.sleep(2)
    res["palomar"] = {k: "see stdout" for k in pal}
    OUT.write_text(json.dumps(res, indent=1, default=str))
    print(f"\nwrote {OUT}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
