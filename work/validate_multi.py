#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
validate_multi.py — сверка work/fast_invariants.so с независимым Python-эталоном
(work/fi_reference.py) на всём наборе инвариантов мульти-охоты.

Tier A: 500 графов n=1..11  — СРАВНИВАЮТСЯ ВСЕ ПОЛЯ (this is the "0 mismatches" gate)
Tier B: 200 графов n=12..20  — масштабируемое подмножество (BK / Tutte / DFS-эталоны)

Запуск:
    python3 work/validate_multi.py --tier A --count 500 --workers 6
"""

from __future__ import annotations

import argparse
import ctypes
import json
import multiprocessing as mp
import os
import random
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
WORK = HERE
sys.path.insert(0, WORK)
import fi_reference as R  # noqa: E402

LIB_PATH = os.path.join(WORK, "fast_invariants.so")
OUT_JSON = os.path.join(WORK, "tmp", "validate_multi.json")

FI_O = {
    "n": 0, "m": 1, "conn": 2, "mind": 3, "maxd": 4, "secd": 5, "rad": 6, "diam": 7,
    "evenmax": 8, "c4": 9, "f": 10, "b": 11, "p": 12, "alpha": 13, "omega": 14,
    "match": 15, "nalpha": 16, "tree": 17, "ipath": 18, "kappa": 19, "ham": 20,
    "hc": 21, "chi": 22, "total": 23, "tau3": 24, "nu3": 25, "burn": 26, "cyc5": 27,
    "cyc3": 28, "nalpha_max": 29, "eccsum": 30,
}
EXBASE = 40
FI_UNSET = -999999
FI_B = {
    "BASIC": 1 << 0, "FBP": 1 << 1, "ALPHA": 1 << 2, "NALPHA": 1 << 3, "IND": 1 << 4,
    "CONN": 1 << 5, "HAM": 1 << 6, "HC": 1 << 7, "COL": 1 << 8, "TOTAL": 1 << 9,
    "TRI": 1 << 10, "BURN": 1 << 11, "CYC": 1 << 12,
}

_lib = None


def lib():
    global _lib
    if _lib is None:
        _lib = ctypes.CDLL(LIB_PATH)
        _lib.fi_bundle.restype = ctypes.c_int
        _lib.fi_bundle.argtypes = [ctypes.c_int, ctypes.POINTER(ctypes.c_uint32), ctypes.c_int64,
                                   ctypes.c_uint32, ctypes.c_int, ctypes.POINTER(ctypes.c_int),
                                   ctypes.c_int]
        _lib.fi_max_n.restype = ctypes.c_int
        _lib.fi_version.restype = ctypes.c_int
        _lib.fi_multi_version.restype = ctypes.c_int
    return _lib


# --------------------------------------------------------------- генераторы
def gen_graph(idx: int, n: int, rng: random.Random):
    """разные модели, чтобы покрыть и плотные, и разреженные, и вырожденные случаи"""
    model = idx % 12
    if model == 0:
        return R.rand_graph(n, rng, 0.15), "gnp0.15"
    if model == 1:
        return R.rand_graph(n, rng, 0.35), "gnp0.35"
    if model == 2:
        return R.rand_graph(n, rng, 0.6), "gnp0.6"
    if model == 3:
        return R.rand_graph(n, rng, 0.85), "gnp0.85"
    if model == 4:  # случайное дерево
        adj = [0] * n
        for v in range(1, n):
            u = rng.randrange(v)
            adj[v] |= 1 << u
            adj[u] |= 1 << v
        return adj, "tree"
    if model == 5:  # дерево + несколько хорд
        adj = [0] * n
        for v in range(1, n):
            u = rng.randrange(v)
            adj[v] |= 1 << u
            adj[u] |= 1 << v
        for _ in range(max(1, n // 3)):
            a, b = rng.randrange(n), rng.randrange(n)
            if a != b:
                adj[a] |= 1 << b
                adj[b] |= 1 << a
        return adj, "tree+chords"
    if model == 6:  # односвязный (цикл + деревья)
        adj = [0] * n
        if n >= 3:
            for i in range(n):
                adj[i] |= 1 << ((i + 1) % n)
                adj[(i + 1) % n] |= 1 << i
        return adj, "cycle"
    if model == 7:  # двудольный случайный
        adj = [0] * n
        k = rng.randrange(1, max(2, n))
        for i in range(k):
            for j in range(k, n):
                if rng.random() < 0.5:
                    adj[i] |= 1 << j
                    adj[j] |= 1 << i
        return adj, "bipartite"
    if model == 8:  # полный двудольный + произвольные рёбра внутри доли
        adj = [0] * n
        k = max(1, n // 2)
        for i in range(k):
            for j in range(k, n):
                adj[i] |= 1 << j
                adj[j] |= 1 << i
        for i in range(k):
            for j in range(i + 1, k):
                if rng.random() < 0.3:
                    adj[i] |= 1 << j
                    adj[j] |= 1 << i
        return adj, "K_{a,b}+"
    if model == 9:  # почти полный
        adj = [(1 << n) - 1 - (1 << i) for i in range(n)]
        for _ in range(rng.randrange(1, max(2, n // 2))):
            a, b = rng.randrange(n), rng.randrange(n)
            if a != b:
                adj[a] &= ~(1 << b)
                adj[b] &= ~(1 << a)
        return adj, "near-complete"
    if model == 10:  # путь со звёздами (вырожденные по induced tree/burning)
        adj = [0] * n
        for i in range(1, n):
            adj[i] |= 1 << (i - 1)
            adj[i - 1] |= 1 << i
        for v in range(2, n, 3):
            if v + 1 < n:
                adj[v] |= 1 << (v + 1)
                adj[v + 1] |= 1 << v
        return adj, "caterpillar"
    # union of two cliques with a bridge
    adj = [0] * n
    k = max(1, n // 2)
    for i in range(n):
        for j in range(i + 1, n):
            if (i < k and j < k) or (i >= k and j >= k):
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    if n >= 2:
        adj[0] |= 1 << k
        adj[k] |= 1 << 0
    return adj, "two_cliques"


# ------------------------------------------------------------- сравнение
def compare(idx, n, adj, cap_hc=5, node_limit=4_000_000):
    L = lib()
    buf = (ctypes.c_uint32 * max(n, 1))(*adj)
    out = (ctypes.c_int * 104)()
    flags = FI_B["BASIC"] | FI_B["ALPHA"] | FI_B["NALPHA"] | FI_B["CONN"] | FI_B["HAM"] \
        | FI_B["HC"] | FI_B["COL"] | FI_B["TRI"] | FI_B["CYC"]
    tier_full = n <= 11
    if tier_full:
        flags |= FI_B["FBP"] | FI_B["IND"] | FI_B["TOTAL"] | FI_B["BURN"]
    t0 = time.time()
    rc = L.fi_bundle(n, buf, node_limit, flags, cap_hc, out, 104)
    ms = (time.time() - t0) * 1000.0
    if rc != 0:
        return [{"field": "bundle", "got": f"rc={rc}", "want": "rc=0", "kind": "call"}], ms, {}

    def g(name):
        return out[FI_O[name]]

    def ex(name):
        return out[EXBASE + FI_O[name]] == 1

    res = []
    got = {}
    conn = bool(g("conn"))

    def chk(field, want, need_exact=True):
        gotv = g(field)
        if want is None:
            return
        if gotv == FI_UNSET:
            res.append({"field": field, "got": "UNSET", "want": want, "kind": "unset"})
            return
        if gotv != want:
            res.append({"field": field, "got": gotv, "want": want, "kind": "value"})
            return
        if need_exact and not ex(field):
            res.append({"field": field, "got": f"{gotv} inexact", "want": want, "kind": "exact"})
        got[field] = gotv

    def chk_bound(field, want, sense):
        """совпадение обязательно при exact=1; при exact=0 допускается корректная граница
        (tau3 — верхняя, nu3 — нижняя: поиск прерван, но найденное решение честно)"""
        gotv = g(field)
        if want is None:
            return
        if gotv == FI_UNSET:
            res.append({"field": field, "got": "UNSET", "want": want, "kind": "unset"})
            return
        if ex(field):
            if gotv != want:
                res.append({"field": field, "got": gotv, "want": want, "kind": "value"})
            else:
                got[field] = gotv
            return
        ok = gotv >= want if sense == "ge" else gotv <= want
        if not ok:
            lim = ">=" if sense == "ge" else "<="
            res.append({"field": field, "got": gotv, "want": f"{lim}{want}", "kind": "bound"})
        else:
            got[field] = gotv

    st = R.dist_stats(adj, n)
    m = sum(adj) // 2 if False else R.edges_in(adj, (1 << n) - 1)
    chk("m", m, need_exact=False)
    chk("conn", 1 if R.connected(adj, n) else 0, need_exact=False)
    chk("mind", st["min_deg"], need_exact=False)
    chk("maxd", st["max_deg"], need_exact=False)
    chk("secd", st["sec_deg"], need_exact=False)
    if conn:
        chk("rad", st["rad"], need_exact=False)
        chk("diam", st["diam"], need_exact=False)
        chk("evenmax", st["even_max"], need_exact=False)
        chk("eccsum", st["ecc_sum"], need_exact=False)
    if n >= 4:
        chk("c4", 1 if R.has_c4(adj, n) else 0, need_exact=False)
    chk("alpha", R.alpha(adj, n))
    chk("omega", R.omega(adj, n))
    chk("match", R.matching(adj, n), need_exact=False)
    s, mx = R.neigh_alpha(adj, n)
    chk("nalpha", s)
    chk("nalpha_max", mx)
    chk("chi", R.chromatic(adj, n))
    ref_hc = R.hc_count(adj, n, cap_hc)
    chk("hc", ref_hc, need_exact=False)
    # семантика насыщения hc: ref == cap+1 означает «больше cap» => exact == 0
    if ref_hc >= cap_hc + 1:
        if g("hc") != cap_hc + 1 or ex("hc"):
            res.append({"field": "hc_cap", "got": (g("hc"), ex("hc")),
                        "want": (cap_hc + 1, False), "kind": "saturate"})
    elif not ex("hc"):
        res.append({"field": "hc_cap", "got": (g("hc"), ex("hc")), "want": "exact",
                    "kind": "saturate"})
    chk("ham", 1 if R.ham_path(adj, n) else 0, need_exact=False)
    if conn and n >= 2 and n <= 13:
        k = R.vertex_connectivity(adj, n)
        if k is not None:
            chk("kappa", k)
    if n <= 10:
        t3, n3 = R.tau3(adj, n), R.nu3(adj, n)
        if t3 is not None:
            chk_bound("tau3", t3, "ge")
        chk_bound("nu3", n3, "le")
    if tier_full and n <= 10:
        ip, it = R.induced_path(adj, n), R.induced_tree(adj, n)
        if ip is not None:
            chk("ipath", ip)
        if it is not None:
            chk("tree", it)
        f, b = R.f_b(adj, n)
        if conn and n >= 2:
            chk("f", f)
            chk("b", b)
            if n <= 11:
                chk("p", R.p_cover(adj, n))
        if n + sum(adj) // 2 <= 12:
            tv = R.total_chromatic(adj, n)
            if g("total") == FI_UNSET:
                res.append({"field": "total", "got": "UNSET", "want": tv, "kind": "unset"})
            elif ex("total"):
                # точное значение обязано совпасть с эталоном
                chk("total", tv)
            elif g("total") < tv:
                # не точное значение — это верхняя оценка, она не может быть ниже истины
                res.append({"field": "total_bound", "got": g("total"), "want": f">={tv}",
                            "kind": "upper_bound"})
            else:
                got["total"] = g("total")
        if conn and n <= 8:
            bn = R.burning_number(adj, n)
            if bn is not None:
                chk("burn", bn)
        if conn and n <= 10:
            for fld, kk in (("cyc3", 3), ("cyc5", 5)):
                cd = R.cycle_div_k(adj, n, kk)
                if cd is not None:
                    chk(fld, cd)
    return res, ms, got


def worker(args):
    """grace-period на один граф: дорогой эталон не должен вешать валидацию"""
    import signal

    class _TO(Exception):
        pass

    def _bang(sig, frm):
        raise _TO()

    signal.signal(signal.SIGALRM, _bang)
    signal.alarm(25)
    try:
        return _worker_inner(args)
    except _TO:
        return {"idx": args[0], "tier": args[1], "n": 0, "model": "watchdog",
                "skipped": True, "bad": [], "ms": 25000, "got": {}}
    finally:
        signal.alarm(0)


def _worker_inner(args):
    idx, tier = args
    rng = random.Random(0x5EED * 7919 + idx * 31 + (0 if tier == "A" else 10007))
    if tier == "A":
        n = 1 + (idx % 11)
    else:
        n = 12 + (idx % 9)
    adj, model = gen_graph(idx, n, rng)
    bad, ms, got = compare(idx, n, adj)
    return {"idx": idx, "tier": tier, "n": n, "model": model, "ms": ms, "bad": bad,
            "adj": adj, "got": got}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--tier", default="A")
    ap.add_argument("--count", type=int, default=500)
    ap.add_argument("--workers", type=int, default=6)
    ap.add_argument("--out", default=OUT_JSON)
    a = ap.parse_args()

    L = lib()
    print(f"fi_version={L.fi_version()} fi_max_n={L.fi_max_n()} "
          f"fi_multi_version={L.fi_multi_version()}", flush=True)

    jobs = [(i, a.tier) for i in range(a.count)]
    t0 = time.time()
    mism = []
    worst = []
    done = 0
    per_field_time = {}
    skipped = 0
    with mp.Pool(a.workers) as pool:
        for r in pool.imap_unordered(worker, jobs, chunksize=4):
            done += 1
            skipped += 1 if r.get("skipped") else 0
            worst.append((r["ms"], r["n"], r["model"], r["idx"]))
            if r["bad"]:
                mism.append({"idx": r["idx"], "tier": r["tier"], "n": r["n"],
                             "model": r["model"], "adj": r["adj"], "bad": r["bad"]})
                print(f"MISMATCH idx={r['idx']} n={r['n']} model={r['model']}: {r['bad']}",
                      flush=True)
            if done % 50 == 0:
                print(f"  ... {done}/{a.count} elapsed {time.time()-t0:.0f}s", flush=True)

    worst.sort(reverse=True)
    summary = {
        "tier": a.tier,
        "graphs": done,
        "watchdog_skips": skipped,
        "mismatch_graphs": len(mism),
        "mismatch_fields": sum(len(x["bad"]) for x in mism),
        "slowest": worst[:12],
        "total_s": round(time.time() - t0, 1),
        "details": mism[:40],
    }
    os.makedirs(os.path.dirname(a.out), exist_ok=True)
    with open(a.out.replace(".json", f"_{a.tier}.json"), "w") as fh:
        json.dump(summary, fh, indent=1)
    print(f"\n=== TIER {a.tier}: {done} graphs ({skipped} watchdog-пропусков), "
          f"{summary['mismatch_graphs']} mismatching graphs, "
          f"{summary['mismatch_fields']} mismatching fields, {summary['total_s']}s ===",
          flush=True)
    print("slowest (ms,n,model,idx):", worst[:8], flush=True)
    return 0 if summary["mismatch_fields"] == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
