#!/usr/bin/env python3
"""kri_lamcheck.py — дифференциальная поверка v15 fi_lambda (Stoer-Wagner).

Эталон: точный lambda перебором разрезов cut(U)=|E(U,V-U)| по всем 0<U<V
(kri_lamtest.edge_connectivity, O(2^n)).

Проверяется:
  * lambda совпадает с эталоном на ВСЕХ графах n<=6 (в т.ч. несвязных) и на
    выборках geng (-c, -C -d3, кубические), случайных графах, hand-made классах;
  * dmin/dmax совпадают с python-степенями;
  * экран fi_kri_screen никогда не отбрасывает граф с ncrit>0 (иначе — баг),
    т.е. {lambda>=Delta и Delta>=3} => ncrit==0 (теорема v10 на живом коде);
  * тайминг экрана против точного oвала.

Запуск:  python3 work/kri_lamcheck.py [work/tmp/build/fi_v15.so]
"""
from __future__ import annotations

import ctypes
import os
import random
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import kriesell_geng as KG  # noqa: E402
import multi_hunt as M  # noqa: E402
from kri_lamtest import edge_connectivity, popc  # noqa: E402

LIB = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "fast_invariants.so")


def load(path):
    lib = ctypes.CDLL(path)
    lib.fi_multi_version.restype = ctypes.c_int
    lib.fi_lambda.argtypes = [ctypes.c_int, ctypes.POINTER(ctypes.c_uint32),
                              ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
                              ctypes.POINTER(ctypes.c_int)]
    lib.fi_lambda.restype = ctypes.c_int
    lib.fi_kri_screen.argtypes = [ctypes.c_int, ctypes.POINTER(ctypes.c_uint32),
                                  ctypes.POINTER(ctypes.c_int),
                                  ctypes.POINTER(ctypes.c_int)]
    lib.fi_kri_screen.restype = ctypes.c_int
    return lib


LIBV = load(LIB)


def lam(n, adj):
    a = (ctypes.c_uint32 * n)(*[x & ((1 << 32) - 1) for x in adj[:n]])
    lo = ctypes.c_int(-7)
    di = ctypes.c_int(-7)
    da = ctypes.c_int(-7)
    rc = LIBV.fi_lambda(n, a, ctypes.byref(lo), ctypes.byref(di), ctypes.byref(da))
    if rc != 0:
        return None
    return lo.value, di.value, da.value


def screen(n, adj):
    a = (ctypes.c_uint32 * n)(*[x & ((1 << 32) - 1) for x in adj[:n]])
    lo = ctypes.c_int(-7)
    da = ctypes.c_int(-7)
    rc = LIBV.fi_kri_screen(n, a, ctypes.byref(lo), ctypes.byref(da))
    return rc, lo.value, da.value


bad = []
tot = 0
tough_pos = 0
screen_drop = 0
screen_drop_crit = 0


def check_one(n, adj, tag):
    global tot, tough_pos, screen_drop, screen_drop_crit
    tot += 1
    got = lam(n, adj)
    ref = edge_connectivity(adj, n)
    d = [popc(x & ((1 << n) - 1)) for x in adj[:n]]
    if got is None:
        bad.append(("rc!=0", tag, n))
        return
    lo, di, da = got
    if ref is not None and lo != ref:
        bad.append(("lambda", tag, n, lo, ref))
    if di != min(d) or da != max(d):
        bad.append(("deg", tag, n, (di, da), (min(d), max(d))))
    if min(d) >= 3 and max(d) >= 3:
        r = B.kriesell(n, list(adj), node_limit=1 << 22, fast=True)
        num, den, m, ncrit, ex = r
        if den and num >= den:
            tough_pos += 1
            sc = screen(n, adj)
            if sc[0] == 0:
                screen_drop += 1
                if ncrit > 0:
                    screen_drop_crit += 1
                    bad.append(("ЭКРАН ВЫБРОСИЛ ГРАФ С ncrit>0", tag, n, ncrit, sc))


B = M.Bundle(LIB)
print("версия библиотеки:", B.multi_version, "| fi_lambda:", hasattr(B.lib, "fi_lambda"),
      "| fi_kri_screen:", hasattr(B.lib, "fi_kri_screen"), flush=True)
if B.multi_version != 15:
    print("!! ожидается v15, загружена другая — передайте путь к .so аргументом")

# --- ручные случаи ------------------------------------------------------------
def mk(n, pairs):
    a = [0] * n
    for u, v in pairs:
        a[u] |= 1 << v
        a[v] |= 1 << u
    return a


hand = {
    "K4": (4, mk(4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])),
    "K3,3": (6, mk(6, [(i, 3 + j) for i in range(3) for j in range(3)])),
    "C10": (10, mk(10, [(i, (i + 1) % 10) for i in range(10)])),
    "Petersen": (10, mk(10, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
                             (5, 7), (7, 9), (9, 6), (6, 8), (8, 5),
                             (0, 5), (1, 6), (2, 7), (3, 8), (4, 9)])),
    "2xK4": (8, mk(8, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3),
                       (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)])),
    "K4-K4edge": (8, mk(8, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3),
                            (4, 5), (4, 6), (5, 6), (2, 4), (3, 5)])),
    "tree7": (7, mk(7, [(0, 1), (0, 2), (1, 3), (1, 4), (2, 5), (2, 6)])),
    "K5": (5, mk(5, [(i, j) for i in range(5) for j in range(i + 1, 5)])),
    "K5-minus-e": (5, mk(5, [(i, j) for i in range(5) for j in range(i + 1, 5)
                             if (i, j) != (0, 1)])),
    "one_vertex": (1, mk(1, [])),
    "two_iso": (2, mk(2, [])),
    "single_edge": (2, mk(2, [(0, 1)])),
    "diamond+tail": (5, mk(5, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3),
                               (3, 4)])),
}
for name, (n, a) in hand.items():
    check_one(n, a, "hand:" + name)
    got = lam(n, a)
    print("  %-12s lambda=%s dmin=%s dmax=%s (python %s)"
          % (name, got[0], got[1], got[2], edge_connectivity(a, n)), flush=True)

# --- все графы n<=6 ----------------------------------------------------------
for nn in range(1, 7):
    for s in KG.all_graphs_g6(nn) if hasattr(KG, "all_graphs_g6") else []:
        check_one(nn, KG.g6_decode(s, nn), "all n<=6")
for nn in range(2, 7):
    for s in KG.run_geng(["-q", str(nn)]):
        n = ord(s[0]) - 63
        check_one(n, KG.g6_decode(s, n), "geng n<=6 (все, вкл. несвязные)")

# --- geng-классы -------------------------------------------------------------
for spec in (["-q", "-c", "7"], ["-q", "-C", "-d3", "-D3", "10"],
             ["-q", "-C", "-d3", "-D4", "12", "0/60"],
             ["-q", "-C", "-d2", "-D5", "10", "0/9"]):
    t0 = time.time()
    k = 0
    for s in KG.run_geng(spec):
        n = ord(s[0]) - 63
        check_one(n, KG.g6_decode(s, n), "geng " + "".join(spec[1:]))
        k += 1
    print("  класс %-24s : %d графов, %.1fs" % (" ".join(spec), k, time.time() - t0),
          flush=True)

# --- случайные графы ---------------------------------------------------------
rnd = random.Random(20261202)
for t in range(4000):
    n = rnd.randint(2, 16)
    p = rnd.choice([0.15, 0.3, 0.5, 0.7, 0.9])
    a = [0] * n
    for i in range(n):
        for j in range(i + 1, n):
            if rnd.random() < p:
                a[i] |= 1 << j
                a[j] |= 1 << i
    check_one(n, a, "random")

print("\nпроверено графов        :", tot, "| 1-упорядоченных с delta>=3:", tough_pos)
print("экран отбросил          :", screen_drop,
      "| из них графов с ncrit>0 (должно быть 0):", screen_drop_crit)
print("РАСХОЖДЕНИЙ             :", len(bad))
for b in bad[:12]:
    print("  !!", b)

# --- тайминг -----------------------------------------------------------------
n = 16
a = [0] * n
for i in range(n):
    for j in range(i + 1, n):
        if rnd.random() < 0.35:
            a[i] |= 1 << j
            a[j] |= 1 << i
K = 3000
t0 = time.time()
for _ in range(K):
    screen(n, a)
t_screen = (time.time() - t0) / K * 1e6
t0 = time.time()
for _ in range(20):
    B.kriesell(n, a, node_limit=1 << 22, fast=True)
t_exact = (time.time() - t0) / 20 * 1e6
print("экран %0.1f мкс vs точный oвал %0.1f мкс -> в %.0f раз дешевле (n=%d)"
      % (t_screen, t_exact, t_exact / max(1e-9, t_screen), n))
sys.exit(1 if bad else 0)
