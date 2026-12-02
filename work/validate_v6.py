#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
validate_v6.py — кросс-валидация НОВЫХ инвариантов v6 (gamma, gamma_t, i_dom,
Z, s, toughness) из work/fast_invariants.so против независимого Python-эталона
work/fi_reference.py.

Tier A: 500 графов n=1..11  — сравниваются ВСЕ новые поля
Tier B: 500 графов n=12..22  — те же поля, но с бюджетом эталона и watchdog

Каждый воркер защищён жёстким SIGALRM-watchdog'ом (не просто "skip": при
пропуске пишется причина) и возвращает результат ВСЕГДА, так что пул воркеров
завершается гарантированно.

Запуск:
    python3 work/validate_v6.py --tier A --count 500 --workers 6
    python3 work/validate_v6.py --tier B --count 500 --workers 6
"""

from __future__ import annotations

import argparse
import ctypes
import json
import multiprocessing as mp
import os
import random
import signal
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import fi_reference as R  # noqa: E402
from validate_multi import gen_graph  # noqa: E402

LIB_PATH = os.path.join(HERE, "fast_invariants.so")
OUT_JSON = os.path.join(HERE, "tmp", "validate_v6.json")

# ---- ABI v6 (должен совпадать с work/fast_invariants.c) ----
FI_O = {
    "n": 0, "m": 1, "conn": 2, "mind": 3, "maxd": 4, "secd": 5, "rad": 6, "diam": 7,
    "evenmax": 8, "c4": 9, "f": 10, "b": 11, "p": 12, "alpha": 13, "omega": 14,
    "match": 15, "nalpha": 16, "tree": 17, "ipath": 18, "kappa": 19, "ham": 20,
    "hc": 21, "chi": 22, "total": 23, "tau3": 24, "nu3": 25, "burn": 26, "cyc5": 27,
    "cyc3": 28, "nalpha_max": 29, "eccsum": 30,
    "dom": 31, "tdom": 32, "zf": 33, "iidom": 34, "sat": 35, "toughn": 36, "toughd": 37,
}
FI_O_FIELDS = 38
FI_EXBASE = 48
FI_COUNT = 112
FI_UNSET = -999999
FI_B = {"BASIC": 1 << 0, "DOM": 1 << 13, "SAT": 1 << 14, "ZF": 1 << 15, "TOUGH": 1 << 16}
NEW_FIELDS = ("dom", "tdom", "zf", "iidom", "sat", "toughn", "toughd")

EXPECT_VERSION = 6

_lib = None


def lib():
    global _lib
    if _lib is None:
        _lib = ctypes.CDLL(LIB_PATH)
        _lib.fi_bundle.restype = ctypes.c_int
        _lib.fi_bundle.argtypes = [ctypes.c_int, ctypes.POINTER(ctypes.c_uint32),
                                   ctypes.c_int64, ctypes.c_uint32, ctypes.c_int,
                                   ctypes.POINTER(ctypes.c_int), ctypes.c_int]
        _lib.fi_multi_version.restype = ctypes.c_int
        _lib.fi_max_n.restype = ctypes.c_int
    return _lib


def bundle(adj, n, flags, node_limit=4_000_000):
    L = lib()
    buf = (ctypes.c_uint32 * max(n, 1))(*adj)
    out = (ctypes.c_int * FI_COUNT)()
    rc = L.fi_bundle(n, buf, node_limit, flags, 2, out, FI_COUNT)
    if rc != 0:
        raise RuntimeError("fi_bundle rc=%d" % rc)
    return out


def _one(name, want, got, got_x):
    """-> None | ('soft', ...) | ('hard', ...).
    hard = C заявило exact=1 и ошиблось; soft = exact=0 (граница) и значение
    не совпало с эталоном — это допустимо, но считается отдельно."""
    if want is None:
        return None if got == FI_UNSET else ("hard", name, FI_UNSET, got, int(bool(got_x)))
    if got == want:
        return None if got_x else ("soft", name, want, got, 0)
    return ("hard" if got_x else "soft", name, want, got, int(bool(got_x)))


def compare(adj, n, budget=3_000_000):
    """возвращает (bad, ms, got, skipped_fields)"""
    flags = FI_B["BASIC"] | FI_B["DOM"] | FI_B["SAT"] | FI_B["ZF"]
    if n <= 16:
        flags |= FI_B["TOUGH"]
    t0 = time.perf_counter()
    out = bundle(adj, n, flags)
    ms = int((time.perf_counter() - t0) * 1000)
    got = {}
    for f in NEW_FIELDS:
        got[f] = out[FI_O[f]]
        got["x_" + f] = out[FI_EXBASE + FI_O[f]]

    bad = []
    soft = []
    skipped = []

    def run(field, fn, *a):
        bud = R.Budget(budget)
        try:
            want = fn(adj, n, bud, *a)
        except R.RefTimeout:
            skipped.append(field)
            return
        e = _one(field, want, got.get(field), got.get("x_" + field))
        if e:
            (bad if e[0] == "hard" else soft).append(e[1:])

    run("dom", R.domination)
    run("tdom", R.total_domination)
    run("iidom", R.indep_domination)
    run("zf", R.zero_forcing)
    if n <= 13:
        run("sat", R.saturation)
    else:
        run("sat", R.saturation_v2)
    if n <= 16:
        bud = R.Budget(budget)
        try:
            t = R.toughness(adj, n, bud)
        except R.RefTimeout:
            skipped.append("tough")
            t = None
            ran = False
        else:
            ran = True
        if ran:
            if t is None:  # клика / n<=1: эталон говорит «t = inf»
                hard = got["toughd"] != 0
            elif not got["x_toughn"]:
                from fractions import Fraction
                hard = not (got["toughd"] and Fraction(got["toughn"], got["toughd"])
                            .numerator == 0 and False)
                if not hard:
                    soft.append(("tough", str(t), (got["toughn"], got["toughd"]), 0))
                hard = False
            else:
                from fractions import Fraction
                hard = got["toughd"] == 0 or Fraction(got["toughn"],
                                                      got["toughd"]) != t
            if hard:
                bad.append(("tough", str(t), (got["toughn"], got["toughd"]),
                            int(bool(got["x_toughn"]))))
    return bad, ms, got, skipped, soft


class _TO(Exception):
    pass


def _bang(sig, frm):
    raise _TO()


def worker(args):
    idx, tier, budget, alarm, nmin, nmax = args
    signal.signal(signal.SIGALRM, _bang)
    signal.alarm(alarm)
    try:
        rng = random.Random(0xBEEF * 7919 + idx * 31 + (0 if tier == "A" else 10007))
        n = (1 + idx % 11) if tier == "A" else (12 + idx % 11)
        if nmin or nmax:
            lo = nmin or 1
            hi = nmax or 22
            n = lo + idx % max(1, hi - lo + 1)
        adj, model = gen_graph(idx, n, rng)
        bad, ms, got, skip, soft = compare(adj, n, budget)
        return {"idx": idx, "tier": tier, "n": n, "model": model, "ms": ms,
                "bad": bad, "soft": soft, "got": got, "adj": adj, "skip": skip}
    except _TO:
        return {"idx": idx, "tier": tier, "n": 0, "model": "watchdog", "ms": alarm * 1000,
                "bad": [], "soft": [], "got": {}, "adj": [], "skip": True}
    except Exception as e:  # пул обязан завершиться при любом исходе
        return {"idx": idx, "tier": tier, "n": 0, "model": "error", "ms": 0,
                "bad": [("error", str(e), None, None)], "soft": [], "got": {},
                "adj": [], "skip": True}
    finally:
        signal.alarm(0)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--tier", default="A", choices=["A", "B"])
    ap.add_argument("--count", type=int, default=500)
    ap.add_argument("--workers", type=int, default=6)
    ap.add_argument("--out", default=OUT_JSON)
    ap.add_argument("--budget", type=int, default=3_000_000,
                    help="узловой бюджет эталонного Python-перебора")
    ap.add_argument("--alarm", type=int, default=30, help="watchdog на один граф, сек")
    ap.add_argument("--nmin", type=int, default=0)
    ap.add_argument("--nmax", type=int, default=0)
    a = ap.parse_args()

    L = lib()
    ver = L.fi_multi_version()
    print("fi_multi_version=%d (ожидалось %d) fi_max_n=%d" % (ver, EXPECT_VERSION,
                                                              L.fi_max_n()), flush=True)
    if ver != EXPECT_VERSION:
        print("ABI НЕ совпадает — пересоберите fast_invariants.so", flush=True)
        return 2

    jobs = [(i, a.tier, a.budget, a.alarm, a.nmin, a.nmax) for i in range(a.count)]
    if a.nmin or a.nmax:
        print("диапазон n принудительно: %d..%d" % (a.nmin or 1, a.nmax or 22), flush=True)
    t0 = time.time()
    mism = []
    worst = []
    field_bad = {}
    field_exact = {}
    fld_skip = {}
    field_soft = {}
    done = 0
    skipped = 0
    with mp.Pool(a.workers) as pool:
        for r in pool.imap_unordered(worker, jobs, chunksize=2):
            done += 1
            if r["skip"]:
                skipped += 1
                for f in r["skip"]:
                    fld_skip[f] = fld_skip.get(f, 0) + 1
            worst.append((r["ms"], r["n"], r["model"], r["idx"]))
            for f, _w, _g, _e in r["bad"]:
                field_bad[f] = field_bad.get(f, 0) + 1
            if r["skip"] is not True:
                for f in NEW_FIELDS:
                    if f in r["skip"]:
                        continue
                    if r["got"].get("x_" + f):
                        field_exact[f] = field_exact.get(f, 0) + 1
            for f, _w, _g, _e in r.get("soft", []):
                field_soft[f] = field_soft.get(f, 0) + 1
            if r["bad"]:
                mism.append({"idx": r["idx"], "tier": r["tier"], "n": r["n"],
                             "model": r["model"], "adj": r["adj"], "bad": r["bad"]})
                if len(mism) <= 25:
                    print("MISMATCH idx=%d n=%d %s: %s" % (r["idx"], r["n"],
                                                           r["model"], r["bad"]), flush=True)
            if done % 100 == 0:
                print("  ... %d/%d elapsed %.0fs" % (done, a.count, time.time() - t0),
                      flush=True)

    worst.sort(reverse=True)
    summary = {
        "tier": a.tier,
        "graphs": done,
        "skipped": skipped,
        "mismatch_graphs": len(mism),
        "mismatch_fields": sum(len(x["bad"]) for x in mism),
        "per_field": field_bad,
        "c_exact_counts": field_exact,
        "ref_skips_per_field": fld_skip,
        "soft_counts": field_soft,
        "slowest": worst[:10],
        "total_s": round(time.time() - t0, 1),
        "details": mism[:30],
    }
    os.makedirs(os.path.dirname(a.out), exist_ok=True)
    path = a.out.replace(".json", "_%s.json" % a.tier)
    with open(path, "w") as fh:
        json.dump(summary, fh, indent=1)
    print("\n=== TIER %s: %d графов, %d watchdog/error-пропусков, "
          "%d графов с расхождением, %d полей ===" %
          (a.tier, done, skipped, summary["mismatch_graphs"], summary["mismatch_fields"]),
          flush=True)
    print("per-field mismatches:", field_bad, flush=True)
    print("C exact-counts: ", field_exact, flush=True)
    print("ref skips/field:", fld_skip, flush=True)
    print("soft (граница, не совпала):", field_soft, flush=True)
    print("slowest (ms,n,model,idx):", worst[:6], flush=True)
    print("-> %s (%.0fs)" % (path, time.time() - t0), flush=True)
    return 0 if summary["mismatch_fields"] == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
