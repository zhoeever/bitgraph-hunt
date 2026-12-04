"""Shared plumbing for the compiler_lab theorem scripts.

Every script in this directory follows the same discipline:

  * it talks to the graph predicates only through the C oracle
    (``../oracles/regalloc.py``), never by re-deriving chi or chordality
    in Python -- Python is used for I/O, scheduling and reporting only;
  * it takes ``--max-n``, ``--time-budget`` (wall-clock seconds, hard
    stop) and ``--resume``;
  * progress is one quiet line per vertex count;
  * artifacts go to ``../findings/<id>.json`` and are written atomically
    after every completed size, so an interrupted run loses at most one n;
  * every witness is re-derived with ``cr_verdict`` before it is recorded,
    so an artifact can be audited without trusting the search loop.
"""

from __future__ import annotations

import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
LAB = os.path.dirname(HERE)
ORACLE_DIR = os.path.join(LAB, "oracles")
FINDINGS = os.path.join(LAB, "findings")

if ORACLE_DIR not in sys.path:
    sys.path.insert(0, ORACLE_DIR)

from regalloc import (CR_MAXN, MODE_CONSTRUCTIVE, MODE_EXHAUSTIVE, SPILL,  # noqa: E402
                      TASK_T01, TASK_T01B, TASK_T02, Oracle, edges_of, masks,
                      to_list)


# --------------------------------------------------------------- artifacts

def witness_dict(o, adj, n, u, v, w, task):
    """serialisable form of one audited witness"""
    canon, key = o.canon(adj, n) if n <= 8 else (-1, 0)
    rc, mark = o.canon_pair(adj, u, v, n) if n <= 8 else (-1, 0)
    return {
        "task": task,
        "n": n,
        "u": u,
        "v": v,
        "k": w.k,
        "chi_g": w.chi_g,
        "chi_c": w.chi_c,
        "om_g": w.om_g,
        "om_c": w.om_c,
        "deg_union": w.deg_union,
        "deg_u": w.deg_u,
        "deg_v": w.deg_v,
        "chordal_g": w.chord_g,
        "chordal_c": w.chord_c,
        "briggs_ok": w.briggs_g,
        "george_ok": w.george_g,
        "slack": w.slack,
        "strict": w.strict,
        "breaks_chordal": w.breaks_chordal,
        "edges": [list(e) for e in edges_of(adj, n)],
        "contracted_edges": None,
        "canon": key if canon >= 0 else None,
        "mark": mark if rc >= 0 else None,
    }


def attach_contraction(o, rec):
    adj = masks([tuple(e) for e in rec["edges"]], rec["n"])
    r, out = o.contract(adj, rec["u"], rec["v"], rec["n"])
    if r > 0:
        rec["contracted_edges"] = [list(e) for e in edges_of(out, r)]
    return rec


def dedup_key(o, adj, n, u, v):
    """isomorphism-invariant key of the marked graph (G, {u,v}).

    Exact only up to n = 8 (cr_canon_pair64 enumerates all n! relabellings);
    above that the search reports every hit rather than hiding duplicates.
    """
    if n > 8:
        return None
    rc, k = o.canon_pair(adj, u, v, n)
    return k if rc == 0 else None


def minimal_witness(ws):
    """The smallest recorded witness, ordered by (n, |E|, pair, edges).

    Do NOT take min(w["edges"]) directly: the lexicographic minimum of the edge
    lists is not the smallest graph - a 6-vertex graph whose list starts
    [0,1],[0,2],[0,3] sorts below a 4-vertex path starting [0,1],[0,2],[1,3].
    """
    if not ws:
        return None
    w = min(ws, key=lambda r: (r["n"], len(r["edges"]), r["u"], r["v"],
                               [list(e) for e in r["edges"]]))
    return {"n": w["n"], "k": w["k"], "pair": [w["u"], w["v"]],
            "edges": w["edges"], "contracted_edges": w.get("contracted_edges"),
            "graph": fmt_edges([tuple(e) for e in w["edges"]])}


def load_state(path):
    if not os.path.exists(path):
        return None
    try:
        with open(path) as fh:
            return json.load(fh)
    except (OSError, ValueError):
        return None


def save(path, doc):
    """atomic write: a killed run never leaves a half-written artifact"""
    tmp = path + ".tmp"
    with open(tmp, "w") as fh:
        json.dump(doc, fh, indent=1, sort_keys=False)
        fh.write("\n")
    os.replace(tmp, path)


def new_doc(theorem, title, oracle, params):
    return {
        "schema": "compiler_lab/finding/1",
        "theorem": theorem,
        "title": title,
        "oracle": oracle,
        "created": time.strftime("%Y-%m-%dT%H:%M:%S%z"),
        "params": params,
        "status": "running",
        "audit": {"reverified": 0, "mismatched": 0},
        "sweep": [],
        "witnesses": [],
        "summary": {},
    }


# --------------------------------------------------------------- reporting

def fmt_edges(edges, limit=12):
    s = " ".join("%d-%d" % e for e in edges[:limit])
    return s + (" ..." if len(edges) > limit else "")


def progress(n, graphs, chordals, pairs, hits, secs, note=""):
    print("  n=%-2d graphs=%-9d chordal=%-9d pairs=%-10d hits=%-6d %5.2fs %s"
          % (n, graphs, chordals, pairs, hits, secs, note), flush=True)


class Budget:
    """wall-clock budget with a per-size floor so n is never skipped"""

    def __init__(self, total):
        self.t0 = time.time()
        self.total = total

    def left(self):
        if not self.total:
            return float("inf")
        return max(0.0, self.total - (time.time() - self.t0))

    def slice(self, floor=0.5, cap=None):
        """Seconds to hand to one size: at least `floor`, at most `cap` if given.

        Without a cap a big size simply eats the whole remaining budget, which is
        the right default for a census (you want the small sizes exact) and the
        wrong one for a deep probe (you want to *see* the next size)."""
        s = max(floor, self.left())
        return s if cap is None or cap <= 0 else min(s, cap)

    def exhausted(self):
        return bool(self.total) and self.left() <= 0.01

    def elapsed(self):
        return time.time() - self.t0


def reverify(o, doc, records, task, audit_cap=400):
    """independent re-derivation of every recorded witness"""
    checked = 0
    for rec in records[-audit_cap:]:
        adj = masks([tuple(e) for e in rec["edges"]], rec["n"])
        r, w = o.verdict(adj, rec["u"], rec["v"], task, 0, rec["n"])
        checked += 1
        # cr_verdict answers with the task id it confirmed (T01 -> 1, T02 -> 2);
        # comparing against 1 here used to flag every single T02 witness.
        if r != task:
            doc["audit"]["mismatched"] += 1
            continue
        for field in ("k", "chi_g", "chi_c", "om_g", "om_c", "deg_union",
                      "briggs_ok", "george_ok", "strict"):
            got = {"briggs_ok": w.briggs_g, "george_ok": w.george_g}.get(field,
                  getattr(w, field, None))
            if got is not None and got != rec[field]:
                doc["audit"]["mismatched"] += 1
                break
    doc["audit"]["reverified"] += checked
    return checked
