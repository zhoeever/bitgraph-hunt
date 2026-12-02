#!/usr/bin/env python3
"""Second follow-up: pin down TxGraffiti conjecture 3 (alpha/matching), and list
WOWII declarations that are `research solved` only because an external
formal_proof is *claimed* (so we do not re-hunt them), plus any remaining
`research open` WOWII items my first pass put in the reserve."""

from __future__ import annotations

import json
import time
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent
GH = "google-deepmind/formal-conjectures"


def get(url, timeout=30):
    req = urllib.request.Request(url, headers={
        "User-Agent": "lean-lab-multi-hunt/1.0", "Accept": "application/json"})
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return json.loads(r.read().decode("utf-8", "replace"))


def gh_search(q, per=25):
    url = "https://api.github.com/search/issues?" + urllib.parse.urlencode(
        {"q": f"repo:{GH} {q}", "per_page": per, "sort": "updated"})
    for attempt in range(5):
        try:
            return get(url)
        except urllib.error.HTTPError as e:
            if e.code in (403, 422) and attempt < 4:
                time.sleep(30)
                continue
            return {"items": [], "total_count": -1, "error": str(e)}
    return {"items": [], "total_count": -1}


def show(tag, q):
    d = gh_search(q)
    print(f"### {tag} :: '{q}' total={d.get('total_count')}")
    for it in d.get("items", [])[:12]:
        kind = "PR" if "pull_request" in it else "ISS"
        merged = bool(it.get("pull_request", {}).get("merged_at")) if kind == "PR" else False
        print(f"  {kind}#{it['number']} [{it['state']}{'/merged' if merged else ''}] "
              f"{(it.get('title') or '')[:95]} @{(it.get('updated_at') or '')[:10]}")
    time.sleep(9)


def main() -> int:
    for tag, q in [
        ("TXG3", "tx_graffiti in:title"),
        ("TXG3b", "2507.17780"),
        ("WOWII-160", "GraphConjecture160"),
        ("WOWII-189b", "189"),
        ("BONDY", "2606.03696"),
        ("SHEEHAN", "sheehan in:title"),
        ("BOGARTY", "independence matching in:title"),
    ]:
        show(tag, q)
    # PR list touching the Arxiv TxGraffiti file, to see if #3 is contested
    try:
        d = get("https://api.github.com/repos/%s/pulls?" % GH + urllib.parse.urlencode(
            {"state": "all", "per_page": 40, "sort": "updated", "direction": "desc"}))
        print("\n### recent PRs mentioning tx_graffiti / WrittenOnTheWallII")
        for p in d:
            t = (p.get("title") or "")
            if any(k in t.lower() for k in ["tx_graffiti", "writtenonthewall", "wowii", "17780"]):
                print(f"  PR#{p['number']} [{p['state']}] {t[:95]}")
    except Exception as e:   # noqa: BLE001
        print("PR list error:", e)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
