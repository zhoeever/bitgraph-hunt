#!/usr/bin/env python3
"""kri_cutstruct.py — где живут критические рёбра минимально 1-жёстких кубических графов.

Из kri_reg.py известно (эмпирически, n=8..16):
  * tau==1 кубический граф с lambda=3 НЕ имеет критических рёбер вовсе;
  * все критические рёбра встречаются только в графах с lambda<3, т.е. с 2-рёберным разрезом.

Здесь проверяем усиление той же идеи на уровне ОТДЕЛЬНОГО ребра:

  ЛЕММА (проверяемая гипотеза).  Пусть G — кубический, lambda(G)=3, tau(G)=1.  Если ребро e
  критично (есть свидетель S: c(G-S)>=|S|, e — мост в G-S), то e лежит в 2-рёберном разрезе,
  т.е. существует f != e с G-{e,f} — несвязен.

  Частный случай e-bridge(G) уже покрыт (lambda=3 => мостов нет).  Для кубического графа
  «e лежит в 2-рёберном разрезе» <=> «в G-e есть мост» (граф без мостов по условию -C).

Отсюда следует сильное ограничение мощности множества критических рёбер: они лежат внутри
объединения классов 2-рёберных разрезов, а не по всему графу.  Поэтому замеряем и простое
неравенство, не требующее перебора свидетелей:

  ncrit(G) <= #{e : e лежит в 2-рёберном разрезе}          (для всех tau==1 графов)

Запуск:
  python3 work/kri_cutstruct.py --n 14
  python3 work/kri_cutstruct.py --n 16 --deep-limit 120
"""
from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
GENG = os.path.join(HERE, "research", "nauty2_9_3", "geng")

import kriesell_geng as KG          # noqa: E402  (проверенный декодер graph6)
import kri_critmap as CM            # noqa: E402  (независимая карта свидетелей)
from kri_reg import has_bridge      # noqa: E402


def edges_of(adj, n):
    out = []
    for u in range(n):
        nb = adj[u] & ~((1 << (u + 1)) - 1)
        while nb:
            b = nb & -nb
            nb ^= b
            out.append((u, b.bit_length() - 1))
    return out


def in_2ec(adj, n, e):
    """Лежит ли ребро e в 2-рёберном разрезе (для графа без мостов)."""
    u, v = e
    tmp = list(adj)
    tmp[u] &= ~(1 << v)
    tmp[v] &= ~(1 << u)
    return has_bridge(tmp, n)


def analyse(b, n, a):
    st = {"n": n, "reg": a.reg, "scanned": 0, "tau1": 0, "pos_ncrit": 0,
          "deep": 0, "bound_ok": 0, "bound_bad": 0,
          "crit_edges_total": 0, "crit_in_2ec": 0, "crit_not_in_2ec": 0,
          "noncrit_edges_total": 0, "noncrit_in_2ec": 0,
          "max_ncrit": 0, "max_ec_edges": 0, "sum_ec_ratio": 0.0, "n_ratio": 0,
          "bound_bad_examples": [], "orphan_examples": [], "deep_examples": []}
    t0 = time.time()
    for s in geng_stream(n, a):
        st["scanned"] += 1
        adj = KG.g6_decode(s, n)
        r = b.kriesell(n, adj, node_limit=1 << 20)
        if r is None:
            st.setdefault("rc_bad", 0)
            st["rc_bad"] += 1
            continue
        num, den, m, ncrit, exact = r
        if not (den and num == den):
            continue
        st["tau1"] += 1
        if not ncrit:
            continue
        st["pos_ncrit"] += 1
        if ncrit > st["max_ncrit"]:
            st["max_ncrit"] = ncrit
        E = edges_of(adj, n)
        ec = [e for e in E if in_2ec(adj, n, e)]
        if ncrit <= len(ec):
            st["bound_ok"] += 1
        else:
            st["bound_bad"] += 1
            if len(st["bound_bad_examples"]) < 10:
                st["bound_bad_examples"].append([ncrit, len(ec), m, s])
        st["max_ec_edges"] = max(st["max_ec_edges"], len(ec))
        st["sum_ec_ratio"] += ncrit / len(ec) if ec else 0.0
        st["n_ratio"] += 1 if ec else 0
        if st["deep"] < a.deep_limit:
            st["deep"] += 1
            cmap, hist, _ = CM.crit_map(adj, n)
            if len(cmap) != ncrit:
                st.setdefault("critmap_bad", 0)
                st["critmap_bad"] += 1
            ecset = set(ec)
            cin = cout = 0
            for e in cmap:
                if e in ecset:
                    cin += 1
                else:
                    cout += 1
            st["crit_edges_total"] += len(cmap)
            st["crit_in_2ec"] += cin
            st["crit_not_in_2ec"] += cout
            st["noncrit_edges_total"] += m - len(cmap)
            st["noncrit_in_2ec"] += len(ecset) - cin
            if cout and len(st["orphan_examples"]) < 10:
                st["orphan_examples"].append([ncrit, len(ec), m, s, hist_str(hist)])
            if len(st["deep_examples"]) < 25 and ncrit >= n - 4:
                st["deep_examples"].append([ncrit, m, len(ec), s, hist_str(hist)])
        if a.limit and st["scanned"] >= a.limit:
            break
    st["seconds"] = round(time.time() - t0, 1)
    st["ec_ratio_mean"] = round(st["sum_ec_ratio"] / st["n_ratio"], 3) if st["n_ratio"] else None
    return st


def hist_str(hist):
    return ",".join(f"{k}:{v}" for k, v in sorted(hist.items()))


def geng_stream(n, a):
    gargs = [GENG, "-q", "-C", f"-d{a.reg}", f"-D{a.reg}", str(n)]
    if a.erange:
        gargs.append(a.erange)
    p = subprocess.Popen(gargs, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                         text=True, bufsize=1 << 20)
    assert p.stdout is not None
    for line in p.stdout:
        s = line.strip()
        if s and not s.startswith(">"):
            yield s
    p.wait()


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, default=14)
    ap.add_argument("--reg", type=int, default=3)
    ap.add_argument("--erange", default="", help="диапазон рёбер для geng, напр. 21:21")
    ap.add_argument("--deep-limit", type=int, default=400,
                    help="сколько графов с ncrit>0 разбирать картой свидетелей")
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--out", default="")
    a = ap.parse_args()
    import multi_hunt as M
    b = M.Bundle()
    st = analyse(b, a.n, a)
    print(json.dumps(st, ensure_ascii=False, indent=1))
    if a.out:
        d = os.path.dirname(os.path.abspath(a.out))
        if d:
            os.makedirs(d, exist_ok=True)
        with open(a.out, "w") as f:
            json.dump(st, f, ensure_ascii=False)
    return 0


if __name__ == "__main__":
    sys.exit(main())
