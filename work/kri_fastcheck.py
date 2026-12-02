#!/usr/bin/env python3
"""kri_fastcheck.py — дифференциальная валидация fi_kriesell_fast против fi_kriesell.

Гарантия, которую проверяем (и только она нужна для доказательных прогонов):
  * ncrit совпадает ДОСЛОВНО;
  * predикаты tau<1 / tau==1 / tau>1 совпадают ДОСЛОВНО;
  * m совпадает;
  * для tau<=1 дробь num/den совпадает; для tau>1 дробь может быть грубее.

Заодно меряет ускорение на том же потоке графов.

Запуск:
  python3 work/kri_fastcheck.py --so work/tmp/v10/fi_v10.so
"""
from __future__ import annotations

import argparse
import ctypes
import json
import os
import random
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
GENG = os.path.join(HERE, "research", "nauty2_9_3", "geng")
PROD = os.path.join(HERE, "fast_invariants.so")
import kriesell_geng as KG  # noqa: E402


class Lib:
    def __init__(self, path):
        self.lib = ctypes.CDLL(path)
        for name in ("fi_kriesell", "fi_kriesell_fast"):
            f = getattr(self.lib, name, None)
            if f is None:
                continue
            f.argtypes = [ctypes.c_int, ctypes.POINTER(ctypes.c_uint32), ctypes.c_int64,
                          ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
                          ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
                          ctypes.POINTER(ctypes.c_int)]
            f.restype = ctypes.c_int
        v = ctypes.c_int()
        self.ver = self.lib.fi_multi_version()

    def call(self, fast, n, adj):
        arr = (ctypes.c_uint32 * max(n, 1))()
        for i in range(n):
            arr[i] = adj[i]
        num, den, m, nc, ex = (ctypes.c_int() for _ in range(5))
        fn = self.lib.fi_kriesell_fast if fast else self.lib.fi_kriesell
        rc = fn(n, arr, 0, ctypes.byref(num), ctypes.byref(den), ctypes.byref(m),
                ctypes.byref(nc), ctypes.byref(ex))
        if rc != 0:
            return None
        return (num.value, den.value, m.value, nc.value, ex.value)


def bucket(r):
    """Классификация ровно как в kriesell_geng: tau<1 / ==1 / >1."""
    num, den = r[0], r[1]
    if den == 0:
        return ">1"
    if num < den:
        return "<1"
    if num == den:
        return "=1"
    return ">1"


def all_graphs(n):
    """Все графы на n вершинах (маски рёбер), для малого n."""
    pairs = [(u, v) for u in range(n) for v in range(u + 1, n)]
    for mask in range(1 << len(pairs)):
        adj = [0] * n
        for i, (u, v) in enumerate(pairs):
            if (mask >> i) & 1:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
        yield adj


def geng_stream(gargs, n):
    p = subprocess.Popen([GENG, "-q"] + gargs + [str(n)], stdout=subprocess.PIPE,
                         stderr=subprocess.DEVNULL, text=True, bufsize=1 << 20)
    assert p.stdout is not None
    for line in p.stdout:
        s = line.strip()
        if s and not s.startswith(">"):
            yield KG.g6_decode(s, n)
    p.wait()


def run_set(L9, L10, name, it, cap, tsum):
    bad = 0
    checked = 0
    t0 = time.time()
    t_fast = 0.0
    t_slow = 0.0
    t_exact10 = 0.0
    for adj in it:
        n = len(adj)
        a = time.perf_counter()
        r9 = L9.call(False, n, adj)
        b = time.perf_counter()
        r10 = L10.call(False, n, adj)
        d = time.perf_counter()
        rf = L10.call(True, n, adj)
        c = time.perf_counter()
        t_slow += b - a
        t_exact10 += d - b
        t_fast += c - d
        checked += 1
        diffs = []
        if r9 != r10:
            diffs.append(f"exact-режим разошёлся с v9: {r9} vs {r10}")
        if r10 is None or rf is None:
            diffs.append("rc!=0")
        else:
            if r10[2] != rf[2]:
                diffs.append(f"m {r10[2]}!={rf[2]}")
            if r10[3] != rf[3]:
                diffs.append(f"ncrit {r10[3]}!={rf[3]}")
            if bucket(r10) != bucket(rf):
                diffs.append(f"bucket {bucket(r10)}!={bucket(rf)}")
            if bucket(r10) in ("=1", "<1") and (r10[0], r10[1]) != (rf[0], rf[1]):
                diffs.append(f"дробь tau<=1 {r10[:2]}!={rf[:2]}")
        if diffs:
            bad += 1
            if bad <= 5:
                print(f"  !! {name} #{checked}: " + "; ".join(diffs), file=sys.stderr)
        if cap and checked >= cap:
            break
    dt = time.time() - t0
    tsum.append({"set": name, "checked": checked, "bad": bad, "t_slow": round(t_slow, 2),
                 "t_v10_exact": round(t_exact10, 2), "t_fast": round(t_fast, 2),
                 "speedup": round(t_slow / t_fast, 3) if t_fast else None,
                 "selfcheck_ok": abs(t_slow - t_exact10) < 0.15 * t_slow + 1e-9})
    print(f"[{name}] проверено {checked}, расхождений {bad}; v9 {t_slow:.2f}s, "
          f"v10-exact {t_exact10:.2f}s, v10-fast {t_fast:.2f}s, ускорение "
          f"{(t_slow/t_fast if t_fast else 0):.2f}x")
    return bad


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--so", default=os.path.join(HERE, "tmp", "v10", "fi_v10.so"))
    ap.add_argument("--cap", type=int, default=20000)
    ap.add_argument("--out", default="")
    a = ap.parse_args()
    L9 = Lib(PROD)
    L10 = Lib(a.so)
    print(f"v prod = {L9.ver}, v new = {L10.ver}, файл {a.so}")
    tsum = []
    bad = 0
    bad += run_set(L9, L10, "all n=6", all_graphs(6), 0, tsum)
    bad += run_set(L9, L10, "all n=7", all_graphs(7), 40000, tsum)
    rng = random.Random(7)
    rnd = []
    for n in (9, 11, 13, 15, 17, 20, 22):
        for p in (0.2, 0.35, 0.5, 0.7):
            for _ in range(12):
                adj = [0] * n
                for u in range(n):
                    for v in range(u + 1, n):
                        if rng.random() < p:
                            adj[u] |= 1 << v
                            adj[v] |= 1 << u
                rnd.append(adj)
    bad += run_set(L9, L10, "random n<=22", rnd, 0, tsum)
    for gargs, nm in ((["-c"], "connected n=9"), (["-C"], "biconn n=9"),
                      (["-C", "-d3"], "biconn d3 n=10"), (["-C"], "biconn n=11"),
                      (["-C", "-d3", "-D3"], "cubic biconn n=14"),
                      (["-C", "-d3", "-D4"], "biconn d3-4 n=13"),
                      (["-c", "-d2"], "connected d2 n=12")):
        n = int(nm.split("n=")[1])
        bad += run_set(L9, L10, nm, geng_stream(gargs, n), a.cap, tsum)
    print("\nИТОГО расхождений:", bad)
    for t in tsum:
        print(f"  {t['set']:22s} {t['checked']:8d} bad={t['bad']} "
              f"slow={t['t_slow']:7.2f}s fast={t['t_fast']:7.2f}s x{t['speedup']}")
    if a.out:
        with open(a.out, "w") as f:
            json.dump({"v_prod": L9.ver, "v_new": L10.ver, "bad": bad, "sets": tsum}, f,
                      ensure_ascii=False, indent=1)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
