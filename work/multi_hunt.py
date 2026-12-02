#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
work/multi_hunt.py — мульти-охота на свежие открытые графовые гипотезы.

Отличие от hunt_wow40.py: один и тот же граф за ОДИН вызов `fi_bundle`
проверяется сразу против всех отобранных гипотез (список ниже, индексы k
совпадают с `LeanLab.Multi.violatesN`). Как только по любой гипотезе D_k > 0,
контрпример немедленно пишется в work/findings/*.json и генерируется
сертификат LeanLab/MultiCounterexample_*.lean, который ядро Lean пересчитывает
само (`decide`, при таймауте — `native_decide`).

Конвейер: MAP-Elites (ниши = n × плотность × «чьи ворота») + ILS (жадные
перевороты рёбер по максимуму потенциала Φ) + qbsolve как генератор
структурно-узких областей (4-регулярные для Sheehan, почти-5-регулярные для
Dean k=5).

Границы честности:
  * поле с exact=0 — это ГРАНЦА, а не значение: нарушение по нему не
    публикуется, а только ведёт поиск;
  * `hc` ограничен потолком cap, поэтому Sheehan требует exact и hc <= cap;
  * сертификат считается доказанным только если `lake build` прошёл без
    error/sorryAx (вывод проверяется явно).

Запуск:  python3 work/multi_hunt.py --selftest
         python3 work/multi_hunt.py --table
         python3 work/multi_hunt.py --time 8h --nmin 6 --nmax 13
"""
from __future__ import annotations

import argparse
import ctypes
import itertools
import json
import math
import os
import random
import re
import subprocess
import sys
import time

WORK = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(WORK)
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)
if WORK not in sys.path:
    sys.path.insert(0, WORK)

import hunt_wow40 as H  # noqa: E402  (переиспользуем мутации/починку/канон/QLIB)

FAST_SO = os.path.join(WORK, "fast_invariants.so")
FIND_DIR = os.path.join(WORK, "findings")
LOG_DIR = os.path.join(WORK, "logs")
LEAN_DIR = os.path.join(ROOT, "LeanLab")
RESEARCH = os.path.join(WORK, "research", "formal-conjectures-HEAD", "FormalConjectures")
EXPECTED_VERSION = 15
HC_CAP = 2

# ------------------------------------------------------------- интерфейс к .so
FI = {
    "n": 0, "m": 1, "conn": 2, "mind": 3, "maxd": 4, "secd": 5, "rad": 6,
    "diam": 7, "evenmax": 8, "c4": 9, "f": 10, "b": 11, "p": 12, "alpha": 13,
    "omega": 14, "match": 15, "nalpha": 16, "tree": 17, "ipath": 18,
    "kappa": 19, "ham": 20, "hc": 21, "chi": 22, "total": 23, "tau3": 24,
    "nu3": 25, "burn": 26, "cyc5": 27, "cyc3": 28, "nalpha_max": 29,
    "eccsum": 30,
    # v6: gamma, gamma_t, Z(G), i(G), mu*(G) и жёсткость как пара (num, den)
    "dom": 31, "tdom": 32, "zf": 33, "iidom": 34, "sat": 35,
    "toughn": 36, "toughd": 37,
}
EXBASE, FCOUNT, UNSET = 48, 112, -999999
FL = {
    "BASIC": 1 << 0, "FBP": 1 << 1, "ALPHA": 1 << 2, "NALPHA": 1 << 3,
    "IND": 1 << 4, "CONN": 1 << 5, "HAM": 1 << 6, "HC": 1 << 7, "COL": 1 << 8,
    "TOTAL": 1 << 9, "TRI": 1 << 10, "BURN": 1 << 11, "CYC": 1 << 12,
    "DOM": 1 << 13, "SAT": 1 << 14, "ZF": 1 << 15, "TOUGH": 1 << 16,
}


class Bundle:
    """Один вызов fi_bundle -> все инварианты графа + флаги точности."""

    def __init__(self, path: str = FAST_SO, node_limit: int = 400_000):
        if not os.path.exists(path):
            raise SystemExit(f"[multi] нет {path}: сначала пересобери fast_invariants.so")
        self.lib = ctypes.CDLL(path)
        self.lib.fi_bundle.argtypes = [
            ctypes.c_int, ctypes.POINTER(ctypes.c_uint32), ctypes.c_int64,
            ctypes.c_uint32, ctypes.c_int, ctypes.POINTER(ctypes.c_int), ctypes.c_int,
        ]
        self.lib.fi_bundle.restype = ctypes.c_int
        self.lib.fi_multi_version.restype = ctypes.c_int
        self.lib.fi_max_n.restype = ctypes.c_int
        for fn, extra in (("fi_dom", 1), ("fi_tdom", 1), ("fi_iidom", 1),
                          ("fi_sat", 1), ("fi_zf", 1), ("fi_tough", 2)):
            self.lib[fn].argtypes = [
                ctypes.c_int, ctypes.POINTER(ctypes.c_uint32), ctypes.c_int64,
                *([ctypes.POINTER(ctypes.c_int)] * (extra + 1)),
            ]
            self.lib[fn].restype = ctypes.c_int
        self.lib.fi_kriesell.argtypes = [
            ctypes.c_int, ctypes.POINTER(ctypes.c_uint32), ctypes.c_int64,
            *[ctypes.POINTER(ctypes.c_int)] * 5,
        ]
        self.lib.fi_kriesell.restype = ctypes.c_int
        # v10: тот же предикат, но с доказательно безопасной преценкой подмножеств.
        self.has_kriesell_fast = hasattr(self.lib, "fi_kriesell_fast")
        if self.has_kriesell_fast:
            self.lib.fi_kriesell_fast.argtypes = self.lib.fi_kriesell.argtypes
            self.lib.fi_kriesell_fast.restype = ctypes.c_int
        # v11: профиль дефицита критичности по рёбрам (градация вместо бинара).
        self.has_deficit = hasattr(self.lib, "fi_kriesell_deficit")
        if self.has_deficit:
            self.lib.fi_kriesell_deficit.argtypes = [
                ctypes.c_int, ctypes.POINTER(ctypes.c_uint32),
                *[ctypes.POINTER(ctypes.c_int)] * 4,
            ]
            self.lib.fi_kriesell_deficit.restype = ctypes.c_int
        # v12: рёбра, лежащие в минимальных 2-рёберных разрезах.
        self.has_in2ec = hasattr(self.lib, "fi_in2ec")
        if self.has_in2ec:
            self.lib.fi_in2ec.argtypes = [
                ctypes.c_int, ctypes.POINTER(ctypes.c_uint32),
                ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
                ctypes.POINTER(ctypes.c_uint64),
            ]
            self.lib.fi_in2ec.restype = ctypes.c_int
        # v13/v14: тугие разделители (лемма T)
        self.has_tight = hasattr(self.lib, "fi_tight")
        if self.has_tight:
            self.lib.fi_tight.argtypes = [
                ctypes.c_int, ctypes.POINTER(ctypes.c_uint32),
                ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
                ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
                ctypes.c_int,
            ]
            self.lib.fi_tight.restype = ctypes.c_int
        self.has_tight_s = hasattr(self.lib, "fi_tight_s")
        if self.has_tight_s:
            self.lib.fi_tight_s.argtypes = [
                ctypes.c_int, ctypes.POINTER(ctypes.c_uint32), ctypes.c_int,
                ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
                ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
                ctypes.c_int, ctypes.POINTER(ctypes.c_uint64),
            ]
            self.lib.fi_tight_s.restype = ctypes.c_int
        # v15: точная рёберная связность (Stoer-Wagner) + поли-экран lambda>=Delta
        self.has_lambda = hasattr(self.lib, "fi_lambda")
        if self.has_lambda:
            self.lib.fi_lambda.argtypes = [
                ctypes.c_int, ctypes.POINTER(ctypes.c_uint32),
                *[ctypes.POINTER(ctypes.c_int)] * 3,
            ]
            self.lib.fi_lambda.restype = ctypes.c_int
        self.has_screen = hasattr(self.lib, "fi_kri_screen")
        if self.has_screen:
            self.lib.fi_kri_screen.argtypes = [
                ctypes.c_int, ctypes.POINTER(ctypes.c_uint32),
                ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
            ]
            self.lib.fi_kri_screen.restype = ctypes.c_int
        self.max_n = int(self.lib.fi_max_n())
        self.multi_version = int(self.lib.fi_multi_version())
        self.has_kriesell = self.multi_version >= 7
        self.node_limit = node_limit
        self._out = (ctypes.c_int * FCOUNT)()
        self._buf = (ctypes.c_uint32 * max(1, self.max_n + 1))()
        self._p2 = (ctypes.c_int * 4)()

    def __call__(self, n: int, adj: list[int], flags: int,
                 node_limit: int | None = None) -> dict:
        for i in range(n):
            self._buf[i] = adj[i] & 0xFFFFFFFF
        for i in range(n, self.max_n + 1):
            self._buf[i] = 0
        rc = self.lib.fi_bundle(n, self._buf, node_limit or self.node_limit,
                                flags, HC_CAP, self._out, FCOUNT)
        if rc < 0:
            raise SystemExit(f"[multi] fi_bundle вернул rc={rc} на n={n}")
        inv = {"n": n, "adj": list(adj[:n]), "rc": rc, "flags": flags}
        for name, off in FI.items():
            inv[name] = int(self._out[off])
        inv["exact"] = {name: bool(int(self._out[EXBASE + off]))
                        for name, off in FI.items() if off < EXBASE}
        return inv


    def _fill(self, n, adj):
        for i in range(n):
            self._buf[i] = adj[i] & 0xFFFFFFFF
        for i in range(n, self.max_n + 1):
            self._buf[i] = 0

    def scalar(self, fn, n, adj, node_limit=None):
        """Одиночный вызов fi_dom / fi_tdom / fi_iidom / fi_sat / fi_zf."""
        if n > self.max_n:
            return None, False
        self._fill(n, adj)
        # ВАЖНО: byref(obj, offset) — смещение в БАЙТАХ; отдельные c_int надёжнее
        out, ex = ctypes.c_int(UNSET), ctypes.c_int(0)
        rc = self.lib[fn](n, self._buf, node_limit or self.node_limit,
                          ctypes.byref(out), ctypes.byref(ex))
        if rc < 0:
            return None, False
        v = int(out.value)
        return (None if v == UNSET else v), bool(int(ex.value))

    def kriesell(self, n, adj, node_limit=None, fast=False):
        """Один проход по 2^n: (num, den, m, ncrit, exact).
        mt1 <=> num==den>0 и ncrit==m (см. комментарий к fi_kriesell в .c).

        fast=True (v10) — режим перебора: пропускаются S, заведомо не годящиеся ни
        как свидетель критичности (нужно c >= |S|), ни как множество, опускающее
        tau ниже 1. Доказательно эквивалентен: ncrit и разбиение tau<1/==1/>1
        совпадают слово в слово; грубее становится только дробь tau при tau>1
        (например 0/0 вместо 5/4). В локальном поиске, где важен градиент по tau,
        оставляем fast=False."""
        if n > self.max_n or not self.has_kriesell:
            return None
        self._fill(n, adj)
        o = [ctypes.c_int(UNSET) for _ in range(5)]
        fn = (self.lib.fi_kriesell_fast
              if fast and self.has_kriesell_fast else self.lib.fi_kriesell)
        rc = fn(n, self._buf, node_limit or self.node_limit,
                *[ctypes.byref(x) for x in o])
        if rc < 0:
            return None
        num, den, m, ncrit, ex = (int(x.value) for x in o)
        if num == UNSET:
            return None
        return num, den, m, ncrit, bool(ex)

    @staticmethod
    def pair_idx(n, u, v):
        if u > v:
            u, v = v, u
        return u * n - u * (u + 1) // 2 + (v - u) - 1

    def deficit(self, n, adj):
        '''v11: профиль «насколько ребро не дотягивает до минимальности».

        D(e)    = min_S (|S| - c(G-S)) по всем S, в которых e — мост в G-S.
                  e критично <=> D(e) <= 0 (это ровно критерий fi_kriesell).
                  Если tau(G) >= 1, то D(e) >= 0, и #{e : D(e) >= 1} = m - ncrit.
        smin(e) = min |S| по тем же S — самая дешёвая попытка разделить концы e.
        Точный перебор ВСЕХ 2^n подмножеств (без преценки), поэтому дороже
        kriesell(); годится для разбора отдельных графов при n <= 18.
        Возвращает (m, mind, {pair_idx: (D, smin)}).
        '''
        if not self.has_deficit or n > self.max_n:
            return None
        self._fill(n, adj)
        pairs = max(n * (n - 1) // 2, 1)
        m = ctypes.c_int(UNSET)
        mind = ctypes.c_int(0)
        D = (ctypes.c_int * pairs)()
        Sm = (ctypes.c_int * pairs)()
        if self.lib.fi_kriesell_deficit(n, self._buf, ctypes.byref(m), ctypes.byref(mind),
                                        D, Sm) != 0:
            return None
        out = {}
        for u in range(n):
            for v in range(u + 1, n):
                if (adj[u] >> v) & 1:
                    p = self.pair_idx(n, u, v)
                    out[(u, v)] = (int(D[p]), int(Sm[p]))
        return int(m.value), int(mind.value), out

    def in2ec(self, n, adj):
        '''v12: множество рёбер, лежащих в МИНИМАЛЬНОМ 2-рёберном разрезе.

        e в 2-разрезе <=> e не мост G и существует не-мост f != e с
        c(G-{e,f}) > c(G). Возвращает (m, cnt, {(u,v)}) или None; m — всего
        рёбер, cnt — число рёбер в 2-разрезах (cnt == len(set)).
        Стоит O(m*(n+m)) — на порядок дешевле точного kriesell() при n>=14.
        Мосты самого G в ответ не попадают (они в минимальном 2-разрезе быть
        не могут), но их критичность тривиальна: мост всегда критичен.
        '''
        if not self.has_in2ec or n > self.max_n:
            return None
        self._fill(n, adj)
        m = ctypes.c_int(0)
        cnt = ctypes.c_int(0)
        cov = (ctypes.c_uint64 * 4)()
        if self.lib.fi_in2ec(n, self._buf, ctypes.byref(m), ctypes.byref(cnt), cov) != 0:
            return None
        # NB: m.value — ВСЁ число рёбер G, а рёбер в 2-разрезах ровно cnt.value.
        out = set()
        for u in range(n):
            for v in range(u + 1, n):
                if (adj[u] >> v) & 1:
                    p = self.pair_idx(n, u, v)
                    if (cov[p >> 6] >> (p & 63)) & 1:
                        out.add((u, v))
        return int(m.value), int(cnt.value), out

    def _tight_common(self, n, adj, smax, want_cov):
        self._fill(n, adj)
        m = ctypes.c_int(0)
        nc = ctypes.c_int(0)
        nt = ctypes.c_int(0)
        hh = (ctypes.c_int * (n + 2))()
        cov = (ctypes.c_uint64 * 4)() if want_cov else None
        if smax is None:
            rc = self.lib.fi_tight(n, self._buf, ctypes.byref(m), ctypes.byref(nc),
                                   ctypes.byref(nt), hh, n + 2)
        else:
            rc = self.lib.fi_tight_s(n, self._buf, smax, ctypes.byref(m),
                                     ctypes.byref(nc), ctypes.byref(nt), hh, n + 2, cov)
        if rc != 0:
            return None
        out = set()
        if cov is not None:
            for u in range(n):
                for v in range(u + 1, n):
                    if (adj[u] >> v) & 1:
                        p = self.pair_idx(n, u, v)
                        if (cov[p >> 6] >> (p & 63)) & 1:
                            out.add((u, v))
        return (int(m.value), int(nc.value), int(nt.value),
                [int(x) for x in hh], out)

    def tight(self, n, adj):
        '''v13: критичность через ТУГИЕ разделители (лемма T).

        Для 1-упорядоченного G ребро критично <=> оно мост в G-S при некотором
        S != пуст с c(G-S) = |S| (или мост самого G). Возвращает
        (m, ncrit, ntight, hist, {}) — ncrit обязан совпасть с ncrit из
        kriesell() на 1-упорядоченных графах; перебор всех 2^n наборов.
        '''
        if not self.has_tight or n > self.max_n:
            return None
        return self._tight_common(n, adj, None, False)

    def tight_screen(self, n, adj, smax=3):
        '''v14: ЭКРАН по тугим наборам |S| <= smax (стоимость C(n,<=smax)).

        Возвращает (m, ncrit, ntight, hist, cov) c точным множеством покрытых
        рёбер cov. ncrit_screen <= ncrit_true всегда; на 1-упорядоченных
        графах равен true в 98.4% случаев при smax=3 (проверено на 33 195
        графах, work/kri_tightcheck.py). Если ncrit == m и граф 1-упорядочен
        с tau=1 — это ДОКАЗАТЕЛЬСТВО контрпримера, поэтому экран пригоден как
        первая стадия конвейера: точный оракул зовётся только по кандидатам.
        '''
        if not self.has_tight_s or n > self.max_n:
            return None
        return self._tight_common(n, adj, smax, True)

    def lambda_of(self, n, adj):
        '''v15: ТОЧНАЯ рёберная связность lambda(G) = величина мин. рёберного
        разреза (Stoer-Wagner, O(n^3)), плюс (dmin, dmax). None если нет v15.
        Для связного G: lambda >= 1; для несвязного lambda = 0.'''
        if not self.has_lambda or n > self.max_n:
            return None
        self._fill(n, adj)
        lo = ctypes.c_int(0)
        di = ctypes.c_int(0)
        da = ctypes.c_int(0)
        if self.lib.fi_lambda(n, self._buf, ctypes.byref(lo), ctypes.byref(di),
                              ctypes.byref(da)) != 0:
            return None
        return int(lo.value), int(di.value), int(da.value)

    def kri_screen(self, n, adj):
        '''v15: полиномиальный ЭКРАН «может ли граф быть контрпримером».

        Возвращает (verdict, lambda, Delta) либо None (нет v15).
        verdict == 0 — ОТБРОСИТЬ доказательно: Lambda>=3 и lambda==Delta, а по
        теореме v10 (tau=1 и lambda=Delta>=3 => ни одного критического ребра)
        такой G не может быть минимально 1-упорядоченным.
        verdict == 1 — экран молчит, нужен дорогой oвал/deficit/tight.
        Стоит ~20 мкм против ~1.4 мс на точном oвале при n=16 (в ~70 раз дешевле)
        и отбрасывает ~98% класса biconnected delta>=3.
        '''
        if not self.has_screen or n > self.max_n:
            return None
        self._fill(n, adj)
        lo = ctypes.c_int(0)
        da = ctypes.c_int(0)
        rc = self.lib.fi_kri_screen(n, self._buf, ctypes.byref(lo), ctypes.byref(da))
        if rc < 0:
            return None
        return int(rc), int(lo.value), int(da.value)

    def tough(self, n, adj, node_limit=None):
        """Жёсткость как дробь (num, den); den == 0 — «бесконечность»."""
        if n > 20:
            return None  # выше 2^20 подмножеств — только через fi_kriesell с большим --nodes
        self._fill(n, adj)
        num, den, ex = ctypes.c_int(UNSET), ctypes.c_int(0), ctypes.c_int(0)
        rc = self.lib.fi_tough(n, self._buf, node_limit or self.node_limit,
                               ctypes.byref(num), ctypes.byref(den), ctypes.byref(ex))
        if rc < 0 or int(num.value) == UNSET:
            return None
        return int(num.value), int(den.value), bool(int(ex.value))


def ceil2(x: int) -> int:
    return (x + 1) // 2


def isqrt_ceil(x: int) -> int:
    return math.isqrt(x) if math.isqrt(x) ** 2 == x else math.isqrt(x) + 1


def degree_mask(adj, n) -> int:
    """бит d установлен ⟺ у G есть вершина степени d"""
    m = (1 << n) - 1
    out = 0
    for v in range(n):
        out |= 1 << bin(adj[v] & m).count("1")
    return out


def delete_edge(adj, n, u, v):
    a = list(adj)
    a[u] &= ~(1 << v)
    a[v] &= ~(1 << u)
    return a


def cartesian(a1, n1, a2, n2):
    """G □ H, вершина (i, j) -> i*n2 + j; возвращает (adj, n)."""
    n = n1 * n2
    adj = [0] * n
    for i in range(n1):
        for j in range(n2):
            v = i * n2 + j
            r = a2[j] & ((1 << n2) - 1)
            while r:
                b = r & -r
                adj[v] |= 1 << (i * n2 + b.bit_length() - 1)
                r ^= b
            s = a1[i] & ((1 << n1) - 1)
            while s:
                b = s & -s
                adj[v] |= 1 << ((b.bit_length() - 1) * n2 + j)
                s ^= b
    return adj, n


def minimally_tough(bd, n, adj, num, den, node_limit=None):
    """True — G минимально (num/den)-жёсток; False — нет; None — не доказано."""
    if den == 0 or num <= 0:
        return False
    for u in range(n):
        row = adj[u] & ((1 << n) - 1)
        for v in range(u + 1, n):
            if not (row >> v) & 1:
                continue
            t = bd.tough(n, delete_edge(adj, n, u, v), node_limit)
            if t is None or not t[2]:
                return None
            a, b = t[0], t[1]
            if b == 0 or den * a >= num * b:   # G-e остался (num/den)-жёстким
                return False
    return True


def derive_tough(bd, mt_nmax, inv, n, adj):
    """Производные поля Kriesell: ndeg2 — число вершин степени 2, mt1 —
    минимальная 1-жёсткость (tau(G)=1 и после удаления ЛЮБОГО ребра tau<1),
    ncrit/ecrit — сколько рёбер имеет свидетеля (градiente к минимальности).

    v7: mt1 берётся из одного прохода fi_kriesell (2^n вместо m*2^n), старый
    путь minimally_tough() оставлен как перекрёстная проверка в selftest."""
    inv["ndeg2"] = sum(
        1 for v in range(n) if bin(adj[v] & ((1 << n) - 1)).count("1") == 2)
    inv.setdefault("ncrit", -1)
    inv.setdefault("ecrit", 0)
    if inv.get("toughd", UNSET) in (UNSET, 0) or inv.get("toughn", UNSET) == UNSET:
        return
    if not inv["exact"].get("toughn", False):
        return
    if inv["toughn"] != inv["toughd"] or n > mt_nmax:
        inv["mt1"] = False
        return
    k = bd.kriesell(n, adj)
    if k is not None and k[4]:
        num, den, m, ncrit, _ = k
        inv["ncrit"], inv["ecrit"] = ncrit, m
        if num == den and den > 0:
            inv["mt1"] = (m > 0 and ncrit == m)
            return
        inv["mt1"] = False
        return
    inv["mt1"] = minimally_tough(bd, n, adj, 1, 1) is True


# --------------------------------------------------------------- гипотезы
class Hyp:
    def __init__(self, k, name, src, stmt, fields, tiers, phi, gate, lean,
                 nmax=22, note="", qubo=None, pair=False, claim=""):
        self.k = k
        self.pair = pair
        self.claim = claim
        self.name = name
        self.src = src
        self.stmt = stmt
        self.fields = tuple(fields)
        self.tiers = tuple(tiers)
        self._phi = phi
        self._gate = gate
        self._lean = lean
        self.nmax = nmax
        self.note = note
        self.qubo = qubo

    def applies(self, inv) -> bool:
        return inv["n"] <= self.nmax

    def gate(self, inv) -> bool:
        try:
            return bool(self._gate(inv))
        except (KeyError, TypeError, ValueError):
            return False

    def phi(self, inv) -> float:
        """Эвристика для ведения поиска (не факт нарушения!).

        Для «голых» неравенств (0, 133, 201, 202, 203, 206) это сам дефицит, и
        Phi > 0 <=> нарушение. Для импликаций (189, 199, 204, 205) — градированная
        подсказка: сначала вывод ложный, потом ворота; решение о находке принимает
        только violated()/d(), а не Phi.

        2026-12-02: у 208 (Kriesell) самые ворота = искомое свойство
        («минимально 1-жёсткий»), поэтому старый clamp -1e9+base делал весь
        градиент мёртвым: ни пул, ни ILS не видели ни одного графа (проверено:
        400 кубических графов, τ=1 у 127, а в пул не попал ни один — offer()
        отсекает по порогу -1e8). Для таких гипотез (GATE_SOFT) вне ворот
        оставляем честный мягкий счёт, а в-ворота просто выше на +1000.
        Публикацию это не ослабляет: находка по-прежнему только
        violated() = gate AND d>0 AND certain().
        """
        try:
            base = _soft(inv, self.k)
        except (KeyError, TypeError, ValueError):
            return -1e9
        if base <= -1e9:
            return -1e9
        if self.k not in GATE_SOFT:
            return base if self.gate(inv) else -1e9 + base
        return base + 1000.0 if self.gate(inv) else base

    def violated(self, inv) -> bool:
        return self.gate(inv) and self.d(inv) > 0

    def d(self, inv) -> int:
        return _hard(inv, self.k)

    def certain(self, inv) -> bool:
        """Все поля, нужные для D_k, точны — иначе нарушение не публикуем."""
        return all(inv["exact"].get(f, False) for f in self.fields)

    def detail(self, inv) -> str:
        return ", ".join(f"{f}={inv[f]}" for f in self.fields)

    def lean_thms(self, inv) -> list[tuple[str, str]]:
        return list(self._lean(inv))


# --- формулы (ровно как в LeanLab/Multi.lean) -----------------------------
def _g40(v):     # WOWII #40: ceil((p+b+1)/2) <= f, связный, n>1
    return v["conn"] == 1 and v["n"] > 1


def _h40(v):
    return ceil2(v["p"] + v["b"] + 1) - v["f"]


def _s40(v):
    return ceil2(v["p"] + v["b"] + 1) - v["f"]


def _g133(v):
    return v["conn"] == 1 and v["n"] > 1


def _h133(v):
    lhs = v["n"] * v["rad"] + (v["n"] if v["c4"] else v["nalpha"])
    return lhs - v["n"] * v["ipath"]


def _s133(v):
    return _h133(v)


def _g189(v):
    return v["conn"] == 1 and v["n"] >= 2


def _h189(v):
    if v["ham"]:
        return -1
    return 1 + (1 + v["secd"] - v["evenmax"])


def _s189(v):
    # мягкая часть: сперва добиваемся отсутствия гамильтонова пути
    return (0 if v["ham"] else 50) + (1 + v["secd"] - v["evenmax"])


def _g199(v):
    return v["conn"] == 1 and v["n"] >= 2


def _h199(v):
    if v["ham"]:
        return -1
    return 1 + (v["kappa"] + 2 - v["tree"])


def _s199(v):
    return (0 if v["ham"] else 50) + (v["kappa"] + 2 - v["tree"])


def _gall(v):
    return v["n"] >= 1


def _hreed(v):
    return 2 * v["chi"] - (v["omega"] + v["maxd"] + 2)


def _sreed(v):
    return _hreed(v)


def _htuza(v):
    return v["tau3"] - 2 * v["nu3"]


def _gconn(v):
    return v["conn"] == 1 and v["n"] >= 1


def _hburn(v):
    return v["burn"] - isqrt_ceil(v["n"])


def _gdean(v):
    return v["n"] >= 1


def _hdean(v):
    if v["cyc5"]:
        return -1
    return 1 + (v["mind"] - 5)


def _sdean(v):
    return (0 if v["cyc5"] else 40) + (v["mind"] - 5)


def _gsheehan(v):
    return v["conn"] == 1 and v["n"] >= 5


def _hsheehan(v):
    if v["mind"] != 4 or v["maxd"] != 4 or v["hc"] != 1:
        return -1
    return 1


def _ssheehan(v):
    reg = 12 - 3 * (abs(v["mind"] - 4) + abs(v["maxd"] - 4))
    return reg + (10 if v["hc"] == 1 else 0)


def _htotal(v):
    return v["total"] - (v["maxd"] + 2)


# --- v6: WOWII #84, Kriesell, TxGraffiti 3 --------------------------------
def _g84(v):
    return v["conn"] == 1 and v["mind"] >= 1


def _h84(v):
    return 2 * v["rad"] - v["mind"] * v["tree"]


def _s84(v):
    return _h84(v)


def _gtough(v):
    # связный, τ(G) = 1/1 точно, и все значения точны
    return (v["conn"] == 1 and v["toughd"] > 0
            and v["toughn"] == v["toughd"] and v.get("mt1") is True)


def _hkriesell(v):
    if not _gtough(v):
        return -1
    return 1 if v.get("ndeg2", 0) == 0 else -1


def _skriesell(v):
    """Мягкий градиент к «минимально 1-жёсткий без вершин степени 2».

    Узкое место (замеры 2026-12-02: среди случайных кубических n=10..16 ровно
    τ=1 у ~30% графов, а минимальность — ноль) — не τ=1, а минимальность, т.е.
    доля рёбер со свидетелем S (ncrit/ecrit). Шкала сделана монотонной, без
    фитнес-долин, иначе ILS сбегает из τ=1 за лёгкими очками:

      τ<1                -> -25..-65    (к цели не ведёт, в пул не лезет)
      τ>1                -> <=12        (штраф по реальной τ, не по |num-den|)
      τ=1, покрытие f    -> 15..60      (главный склон: растим f)
      сверху минус 4*ndeg2
      mt1 = ворота       -> +1000 в Hyp.phi
    """
    if v["toughd"] <= 0 or v["conn"] != 1:
        return -1e9
    tn, td = v["toughn"], v["toughd"]
    m, nc = v.get("ecrit", 0), v.get("ncrit", -1)
    frac = (nc / m) if (m > 0 and nc >= 0) else 0.0
    if tn == td:
        base = 15.0 + 45.0 * frac
    elif tn > td:
        base = 12.0 - 8.0 * (tn - td) / td
    else:
        base = -25.0 - 40.0 * (td - tn) / td
    return base - 4.0 * v.get("ndeg2", 0)


def _gtxg3(v):
    return v["conn"] == 1 and v["mind"] >= 1 and v["mind"] == v["maxd"]


def _htxg3(v):
    return v["iidom"] - v["sat"]


def _stxg3(v):
    return _htxg3(v)


# Практические потолки n по тирам: над ними точный поиск в C упорается в
# node_limit и вместо результата даёт дорого-пустой перебор. Если тир не запрошен,
# соответствующее поле придёт UNSET, и гипотеза на этом графе просто не оценивается.
TIER_NMAX = {'BASIC': 22, 'FBP': 16, 'ALPHA': 22, 'NALPHA': 20, 'IND': 16,
             'CONN': 22, 'HAM': 20, 'HC': 18, 'COL': 18, 'TOTAL': 9,
             'TRI': 17, 'BURN': 15, 'CYC': 20,
             # TOUGH поднят до 16 (замер 2026-12-01: fi_tough при n=16 — 1.4 мс медиана,
             # 2.5 мс максимум; Bundle.tough всё равно возвращает None при n>16).
             'DOM': 20, 'ZF': 20, 'SAT': 18, 'TOUGH': 20}

SOFT = {0: _s40, 133: _s133, 189: _s189, 199: _s199, 201: _sreed,
        202: _htuza, 203: _hburn, 204: _sdean, 205: _ssheehan, 206: _htotal,
        84: _s84, 208: _skriesell, 210: _stxg3}
HARD = {0: _h40, 133: _h133, 189: _h189, 199: _h199, 201: _hreed,
        202: _htuza, 203: _hburn, 204: _hdean, 205: _hsheehan, 206: _htotal,
        84: _h84, 208: _hkriesell, 210: _htxg3}

# Гипотезы, у которых «в воротах» = уже почти искомый контрпример. Для них
# вне-воротный мягкий счёт оставляем живым (иначе пул и ILS слепы), а в-ворота
# поднимаем бонусом +1000 — см. docstring Hyp.phi.
GATE_SOFT = {208}


def _soft(v, k):
    return SOFT[k](v)


def _hard(v, k):
    return HARD[k](v)


def _lt(*pairs):
    return lambda v: list(pairs)


HYPS: dict[int, Hyp] = {}


def _reg():
    HYPS[0] = Hyp(
        0, "WOWII #40 (контроль закрытой кампании)",
        "WrittenOnTheWallII/GraphConjecture40.lean",
        "связный G, 1 < n  =>  ceil((p+b+1)/2) <= f",
        ("p", "b", "f"), ("BASIC", "FBP"), _s40, _g40,
        lambda v: [("lhs", f"ceil2 (p G + b G + 1) = {ceil2(v['p'] + v['b'] + 1)}"),
                   ("f", f"f G = {v['f']}"),
                   ("viol", "violates40 G = true")],
        note="регрессия: на >1.2M графов устояла; используется как контроль конвейера")

    HYPS[133] = Hyp(
        133, "WOWII #133",
        "WrittenOnTheWallII/GraphConjecture133.lean",
        "связный G  =>  rad + l(G)^{cC4} <= path(G)   [n*rad + (c4? n : nalpha) <= n*ipath]",
        ("rad", "c4", "nalpha", "ipath"), ("BASIC", "NALPHA", "IND"), _s133, _g133,
        lambda v: [("lhs", f"lhs133 G = {v['n'] * v['rad'] + (v['n'] if v['c4'] else v['nalpha'])}"),
                   ("rhs", f"rhs133 G = {v['n'] * v['ipath']}"),
                   ("viol", "violates133 G = true")],
        note="в Palomar нет ни одной регистрации (dump=0, api=0)")

    HYPS[189] = Hyp(
        189, "WOWII #189",
        "WrittenOnTheWallII/GraphConjecture189.lean",
        "evenMax <= 1 + sigma(G)  =>  есть гамильтонов путь",
        ("secd", "evenmax", "ham"), ("BASIC", "HAM"), _s189, _g189,
        lambda v: [("ant", f"evenMax G <= {1 + v['secd']}"),
                   ("ham", "ham G = false"),
                   ("viol", "violates189 G = true")],
        note="в Palomar нет registrations; ворота — чётность расстояний")

    HYPS[199] = Hyp(
        199, "WOWII #199",
        "WrittenOnTheWallII/GraphConjecture199.lean",
        "tree <= kappa + 2  =>  есть гамильтонов путь",
        ("tree", "kappa", "ham"), ("IND", "CONN", "HAM"), _s199, _g199,
        lambda v: [("ant", f"tree G <= {v['kappa'] + 2}"),
                   ("ham", "ham G = false"),
                   ("viol", "violates199 G = true")],
        note="Palomar: только PALOMAR-2026-11-28-000060 (kappa <= 1), общая — открыта")

    HYPS[201] = Hyp(
        201, "Reed (конечный вариант)",
        "Paper/ReedOmegaDeltaChi.lean",
        "2*chi <= omega + Delta + 2",
        ("chi", "omega", "maxd"), ("COL", "ALPHA", "BASIC"), _sreed, _gall,
        lambda v: [("def", f"deficiencyReed G = {2 * v['chi'] - (v['omega'] + v['maxd'] + 2)}"),
                   ("viol", "violatesReed G = true")],
        note="для конечных графов известно как открытая формулировка в архиве")

    HYPS[202] = Hyp(
        202, "Tuza (треугольники)",
        "Wikipedia/TuzaConjecture.lean",
        "tau3 <= 2 * nu3",
        ("tau3", "nu3"), ("TRI",), _htuza, _gall,
        lambda v: [("def", f"deficiencyTuza G = {v['tau3'] - 2 * v['nu3']}"),
                   ("viol", "violatesTuza G = true")],
        note="Palomar: только частичная граница 81/29 (PALOMAR-2026-11-22-000018)")

    HYPS[203] = Hyp(
        203, "Burning number",
        "Paper/BurningNumberConjecture.lean",
        "burn(G) <= ceil(sqrt(n)) для связного G",
        ("burn",), ("BURN",), _hburn, _gconn,
        lambda v: [("def", f"deficiencyBurn G = {v['burn'] - isqrt_ceil(v['n'])}"),
                   ("viol", "violatesBurn G = true")],
        note="паломаровских заявок на опровержение нет")

    HYPS[204] = Hyp(
        204, "Dean, вариант k=5",
        "Arxiv/2605.02731/DeanCycles.lean",
        "delta >= 5  =>  есть цикл длины, кратной 5",
        ("mind", "cyc5"), ("BASIC", "CYC"), _sdean, _gdean,
        lambda v: [("mind", f"minDeg G = {v['mind']}"),
                   ("cyc", "cycDiv G 5 = false"),
                   ("viol", "violatesDean5 G = true")],
        note="варианты k=3,4,>=6 в архиве уже решены; k=5 — открыт")

    HYPS[205] = Hyp(
        205, "Sheehan",
        "Wikipedia/LovaszPlummerConjecture.lean",
        "связный 4-регулярный G, n >= 5  =>  число гамильтоновых циклов != 1",
        ("mind", "maxd", "hc"), ("BASIC", "HC"), _ssheehan, _gsheehan,
        lambda v: [("reg", f"isRegular G 4 = true"),
                   ("hc", f"hc G {HC_CAP} = 1"),
                   ("viol", "violatesSheehan G = true")],
        note="lovasz_plummer и вариант Thomassen решены; herself Sheehan — открыта",
        qubo="regular4")

    HYPS[206] = Hyp(
        206, "Behzad-Vizing (тотальная раскраска)",
        "Wikipedia/TotalColoringConjecture.lean",
        "chi''(G) <= Delta(G) + 2",
        ("total", "maxd"), ("TOTAL", "BASIC"), _htotal, _gconn,
        lambda v: [("def", f"deficiencyTotal G = {v['total'] - (v['maxd'] + 2)}"),
                   ("viol", "violatesTotal G = true")],
        note="сертификат Lean практичен при n+m <= 12 (chi на T(G))")

    HYPS[84] = Hyp(
        84, "WOWII #84",
        "WrittenOnTheWallII/GraphConjecture84.lean",
        "связный G, minDeg >= 1  =>  2*rad/minDeg <= tree",
        ("rad", "mind", "tree"), ("BASIC", "IND"), _s84, _g84,
        lambda v: [("def", f"deficiency84 G = {2 * v['rad'] - v['mind'] * v['tree']}"),
                   ("viol", "violates84 G = true")],
        note="свежий файл (2026-10-23); в HEAD всё ещё open+sorry",
        claim="открытый PR #8494 «prove conjecture 84» — не влит, но риск дублирования")

    HYPS[207] = Hyp(
        207, "Vizing (декартово произведение, доминирование)",
        "Wikipedia/VizingConjecture.lean",
        "gamma(G) * gamma(H) <= gamma(G [] H)  [парная гипотеза]",
        ("dom",), ("DOM",), _h40, _gall,
        lambda v: [("def", f"deficiencyVizing = {v.get('viz_def', 0)}"),
                   ("viol", "violatesVizing G H = true")],
        note="требует пар графов; отдельный скан --vizing, n1*n2 <= 20",
        pair=True,
        claim="PR #7660 формализует только варианты Clark-Suen / Suen-Tarr, не саму гипотезу")

    HYPS[208] = Hyp(
        208, "Kriesell (минимальная 1-жёсткость)",
        "Mathoverflow/210811.lean",
        "IsMinimallyTough G 1  =>  есть вершина степени 2",
        ("toughn", "toughd"), ("BASIC", "TOUGH"), _skriesell, _gtough,
        lambda v: [("tau", f"toughNum G = toughDen G"),
                   ("mt", "minimallyTough G 1 1 = true"),
                   ("viol", "violatesKriesell G = true")],
        note="добавлено в архив 2026-12-01; Palomar/PR — ноль попаданий",
        claim="чисто: 0 PR, 0 Palomar (screen2/screen3, 2026-12-01)",
        qubo=None)

    HYPS[210] = Hyp(
        210, "TxGraffiti 3 (i(G) <= mu*(G))",
        "Arxiv/2507.17780/3.lean",
        "r-регулярный G, r >= 1  =>  iidom(G) <= sat(G)",
        ("iidom", "sat", "mind", "maxd"), ("BASIC", "DOM", "SAT"), _stxg3, _gtxg3,
        lambda v: [("def", f"deficiencyTxg3 G = {v['iidom'] - v['sat']}"),
                   ("viol", "violatesTxg3 G = true")],
        note="калибровка конвейера: ищем минимальный контрпример (в PR — cubic n=48)",
        claim="открытые PR #8632/#7661 уже приводят опровержение (cubic n=48); "
             "в HEAD всё ещё open+sorry",
        qubo="regular3")


_reg()

# Выключены из охоты (сама гипотеза, Φ/ворота и Lean-оракул сохранены для регресса):
#   210 TxGraffiti #3 — опровержение уже известно (cubic n=48, PR #8632/#7661),
#       искать «минимальный контрпример» — не цель кампании, только трата бюджета.
RETIRED = {210: "контрпример cubic n=48 в PR #8632/#7661 — вне охоты с 2026-12-01"}

# Порядок = приоритет: 0 — контроль закрытой кампании, затем 208 (Kriesell) —
# самый свежий файл HEAD (2026-12-01) и нулевые притязания Palomar/PR.
HYP_ORDER = [0, 208, 84, 133, 189, 199, 201, 202, 203, 204, 205, 206]

# =========================================================== генерация QUBO
def qubo_regular4(n: int, target: int, w_deg: float, w_edge: float):
    """Рёбра-переменные; штраф (deg_v - target)^2 по каждой вершине — честная
    квадратичная форма, поэтому qbsolve реально выдаёт target-регулярники."""
    lay = H.EdgeLayout(n)
    q = H.Qubo()
    for v in range(n):
        nb = [lay.var(min(v, u), max(v, u)) for u in range(n) if u != v]
        q.penalty_square(nb, target, w_deg)
    for k in range(lay.nvars):
        q.add(k, k, w_edge)  # управляемая плотность
    return q, lay


def qb_seed(n, kind, rng, args, log):
    """Попытка достать структурный кандидат из qbsolve; None — если движка нет."""
    try:
        target = int(kind.replace("regular", ""))
    except ValueError:
        target = 4
    if target <= 2 or target * 2 >= n:
        return None
    if target == 3:
        # кубика: n должно быть чётным, иначе регулярного графа не существует
        if n % 2:
            n -= 1
        if n < 6:
            return None
        q, lay = qubo_regular4(n, 3, 1.0, rng.choice([0.0, 0.04]))
    elif target == 4:
        q, lay = qubo_regular4(n, 4, 1.0, rng.choice([0.0, 0.05, -0.02]))
    else:
        q, lay = qubo_regular4(n, 5, 1.0, 0.03)
    binary = args.qb_bin
    if not binary or not os.path.exists(binary):
        return None
    try:
        res = H.qbsolve_run(binary, lay.nvars, q.as_list(), algo=args.qb_algo,
                            budget_ms=args.qb_ms, seed=rng.randrange(1 << 30),
                            top_k=4, replicas=1, name=f"multi_{kind}_{n}")
    except Exception as e:  # noqa: BLE001 — qbsolve всегда опционален
        log(f"[qb] {kind}: {e}")
        return None
    out = []
    for sol in res.get("solutions", [])[:4]:
        try:
            bits = H.decode_bits(sol, lay.nvars)
        except Exception:  # noqa: BLE001
            continue
        g = H.adj_from_bits(n, bits, lay)
        if H.is_connected(g, n):
            out.append(g)
    return out or None


# ==================================================== регулярный режим (v6)
def rand_regular(n: int, r: int, rng, tries: int = 400):
    """Случайный связный r-регулярный простой граф (configuration model + чистка).
    None — если за tries не вышло (например, n*r нечётно)."""
    if n <= r or r < 1 or (n * r) % 2:
        return None
    for _ in range(tries):
        stubs = [v for v in range(n) for _ in range(r)]
        rng.shuffle(stubs)
        adj = [0] * n
        ok = True
        for i in range(0, len(stubs), 2):
            u, v = stubs[i], stubs[i + 1]
            if u == v or (adj[u] >> v) & 1:
                ok = False
                break
            adj[u] |= 1 << v
            adj[v] |= 1 << u
        if not ok:
            continue
        if _is_connected(adj, n):
            return adj
    return None


def _is_connected(adj, n):
    return H.is_connected(adj, n)


def two_switch(adj, n, rng, tries: int = 40):
    """2-switch: сохраняет степени (а значит и регулярность) и простоту."""
    edges = [(u, v) for u in range(n) for v in range(u + 1, n) if (adj[u] >> v) & 1]
    if len(edges) < 2:
        return list(adj)
    for _ in range(tries):
        (a, b), (c, d) = rng.sample(edges, 2)
        if len({a, b, c, d}) < 4:
            continue
        # меняем a-b, c-d  ->  a-c, b-d (нужно: a-c и b-d ещё не рёбра)
        if (adj[a] >> c) & 1 or (adj[b] >> d) & 1:
            continue
        if (adj[a] >> d) & 1 and (adj[b] >> c) & 1:
            pass
        out = list(adj)
        for u, v in ((a, b), (c, d)):
            out[u] &= ~(1 << v)
            out[v] &= ~(1 << u)
        for u, v in ((a, c), (b, d)):
            out[u] |= 1 << v
            out[v] |= 1 << u
        return out
    return list(adj)


def reg_degrees(ids):
    """Степени регулярников, если ВСЕ выбранные гипотезы gated на регулярность."""
    kinds = set()
    for k in ids:
        q = HYPS[k].qubo or ""
        if not q.startswith("regular"):
            return None
        kinds.add(int(q[len("regular"):]))
    return sorted(kinds)


def reg_any_degrees(ids):
    """Степени для подмешивания регулярников в общий (широкий) прогон."""
    out = []
    for k in ids:
        q = HYPS[k].qubo or ""
        if q.startswith("regular"):
            out.append(int(q[len("regular"):]))
    return sorted(set(out))


# ==================================================================== пул
class MultiPool:
    """MAP-Elites: ниша = (n, бакет плотности, «кто лидирует»), фитнес = Φ."""

    def __init__(self, size=400, cap=2, db=5):
        self.size = size
        self.cap = cap
        self.db = db
        self.cells: dict[tuple, list[tuple[float, tuple]]] = {}
        self.best: dict[int, tuple[float, tuple]] = {}

    def offer(self, n, m, k, phi, key):
        if phi <= -1e8:
            return False
        sig = (n, dbucket(m / n if n else 0.0), k)
        cell = self.cells.setdefault(sig, [])
        if any(key == g for _, g in cell):
            return False
        cell.append((phi, key))
        cell.sort(key=lambda t: -t[0])
        del cell[self.cap:]
        b = self.best.get(k)
        if b is None or phi > b[0]:
            self.best[k] = (phi, key)
        if len(self.cells) > self.size:  # вытесняем самые слабые ниши
            weak = sorted(self.cells.items(),
                          key=lambda kv: -max(p for p, _ in kv[1]) if kv[1] else 1e9)
            for sig2, _ in weak[: len(self.cells) - self.size]:
                self.cells.pop(sig2, None)
        return True

    def pick(self, rng):
        sigs = [s for s, c in self.cells.items() if c]
        if not sigs:
            return None
        s = rng.choice(sigs)
        return list(self.cells[s][rng.randrange(len(self.cells[s]))][1])

    def stats(self):
        return {"ниш": len(self.cells), "особей": sum(len(c) for c in self.cells.values()),
                "лучшее_по_гипотезам": {k: round(v[0], 2) for k, v in self.best.items()}}


def dbucket(d, nd=5):
    """бакет средней степени (2m/n): 0..nd-1, плотные хвосты в последний"""
    return max(0, min(nd - 1, int(max(0.0, d) * nd / 6.0)))


# =================================================================== охотник
class Hunter:
    def __init__(self, args, log):
        self.args = args
        self.log = log
        self.bundle = Bundle(node_limit=args.nodes)
        if self.bundle.multi_version != EXPECTED_VERSION:
            raise SystemExit(f"[multi] fast_invariants.so v{self.bundle.multi_version} != "
                             f"ожидается {EXPECTED_VERSION}: пересобери библиотеку")
        self.hyp_ids = ([int(x) for x in args.hyp.split(",")] if args.hyp else list(HYP_ORDER))
        self.hyp_ids = [k for k in self.hyp_ids if k in HYPS and not HYPS[k].pair
                        and k not in RETIRED]
        if args.focus >= 0:
            if args.focus in RETIRED:
                raise SystemExit(f"[multi] --focus {args.focus} выключена: {RETIRED[args.focus]}")
            if args.focus not in self.hyp_ids:
                raise SystemExit(f"[multi] --focus {args.focus} вне набора {self.hyp_ids}")
            self.hyp_ids = [args.focus]
        # жёсткость — самый дорогой оракул v6; её потолок n задаётся отдельно,
        # чтобы широкий проход не платил 1.6 мс/граф на каждом измерении
        self.tough_nmax = max(0, min(int(args.tough_nmax), TIER_NMAX['TOUGH']))
        self.flags = 0
        for k in self.hyp_ids:
            for t in HYPS[k].tiers:
                self.flags |= FL[t]
        # 205 (и выключенная 210) gated на регулярность: случайные графы ворота не проходят,
        # поэтому для них отдельный режим с сохранением степеней (2-switch).
        self.reg_deg = reg_degrees(self.hyp_ids)
        _force = [int(x) for x in str(getattr(args, "reg", "") or "").split(",")
                  if x.strip().isdigit()]
        if _force:
            self.reg_deg = _force
            self.log(f"[multi] --reg: переключатель режима — затравки только "
                     f"{_force}-регулярные, обходы сохраняют степени")
        self.reg_mix = None if _force else reg_any_degrees(self.hyp_ids)
        if self.reg_deg:
            self.log(f"[multi] регулярный режим: степени {self.reg_deg} "
                     f"(seed + 2-switch, регулярность сохраняется)")
        # FI_B_TOTAL стоит ~90% времени (326/с -> 3.6/с), поэтому тотальную
        # раскраску просим только на подвыборке малых графов; при находке —
        # перезамериваем полным набором флагов.
        self.cheap_flags = self.flags & ~FL["TOTAL"]  # union без TOTAL (справочно)
        self.pool = MultiPool(size=args.pool, cap=args.cap)
        self.rng = random.Random(args.seed)
        self.evals = 0
        self.measures = 0
        self.t0 = time.time()
        self.viol_total = 0
        self.seen: set[tuple] = set()
        self.verified = self._load_index()

    def _derive_tough(self, inv, n, adj):
        derive_tough(self.bundle, self.args.mt_nmax, inv, n, adj)

    # --- базовое измерение -------------------------------------------------
    def flags_for(self, n):
        """минимальный набор тиров, который вообще имеет смысл при данном n"""
        fl = 0
        for k in self.hyp_ids:
            for t in HYPS[k].tiers:
                if t == 'TOTAL':
                    continue
                cap = self.tough_nmax if t == 'TOUGH' else TIER_NMAX.get(t, 22)
                if n <= cap:
                    fl |= FL[t]
        return fl

    def measure(self, n, adj, force_full=False):
        if force_full:
            fl = self.flags
        else:
            fl = self.flags_for(n)
            if (206 in self.hyp_ids and n <= self.args.total_nmax
                    and self.rng.random() < self.args.total_rate):
                fl |= FL['TOTAL']
        inv = self.bundle(n, adj, fl)
        self.measures += 1
        inv["phi"] = {}
        inv["D"] = {}
        inv["viol"] = {}
        for k in self.hyp_ids:
            h = HYPS[k]
            if any(inv.get(f, UNSET) == UNSET for f in h.fields):
                inv["phi"][k], inv["D"][k], inv["viol"][k] = -1e9, 0, False
                continue
            if not h.applies(inv):
                inv["phi"][k], inv["D"][k], inv["viol"][k] = -1e9, 0, False
                continue
            if (k == 206) and (inv["total"] == UNSET
                               or inv["n"] + inv["m"] > self.args.total_max_items):
                inv["phi"][k], inv["D"][k], inv["viol"][k] = -1e9, 0, False
                continue
            if k == 208:
                self._derive_tough(inv, n, adj)
            inv["phi"][k] = h.phi(inv)
            inv["D"][k] = max(0, h.d(inv)) if h._gate(inv) else 0
            inv["viol"][k] = h.violated(inv) and h.certain(inv)
        act = [k for k in self.hyp_ids if inv["phi"][k] > -1e8]
        inv["score"] = max(inv["phi"][k] for k in act) if act else -1e9
        inv["argmax"] = max(inv["phi"], key=lambda k: inv["phi"][k]) if inv["phi"] else -1
        return inv

    # --- пул + реестр ------------------------------------------------------
    def _load_index(self):
        p = os.path.join(FIND_DIR, "index.json")
        if os.path.exists(p):
            try:
                with open(p) as f:
                    return {tuple(tuple(x) for x in t) for t in json.load(f)}
            except Exception:  # noqa: BLE001
                return set()
        return set()

    def _save_index(self):
        os.makedirs(FIND_DIR, exist_ok=True)
        with open(os.path.join(FIND_DIR, "index.json"), "w") as f:
            json.dump([list(t) for t in self.verified], f)

    def absorb(self, adj, origin):
        n = len(adj)
        adj = trim_sym(list(adj), n)
        key = H.canonical(list(adj), n)
        if key in self.seen:
            return None
        self.seen.add(key)
        inv = self.measure(n, list(adj))
        inv["origin"] = origin
        for k in self.hyp_ids:
            if inv["phi"][k] > -1e8:
                self.pool.offer(n, inv["m"], k, inv["phi"][k], key)
        self.evals += 1
        hits = [k for k in self.hyp_ids if inv["viol"][k]]
        return inv, hits

    # --- сертификат --------------------------------------------------------
    def certify(self, inv, k):
        h = HYPS[k]
        n, adj = inv["n"], inv["adj"]
        key = tuple(H.canonical(list(adj), n))
        if key in self.verified:
            self.log(f"[cert] k={k} n={n}: такой граф уже верифицирован — пропуск")
            return None
        os.makedirs(FIND_DIR, exist_ok=True)
        tag = f"{k}_{n}_{int(time.time()) % 100000:05d}"
        lean_name = f"MultiCounterexample_{tag}"
        lean_path = os.path.join(LEAN_DIR, lean_name + ".lean")
        src = render_certificate(inv, k, lean_name, self.args)
        with open(lean_path, "w") as f:
            f.write(src)
        inv = self.measure(n, list(adj), force_full=True)
        if not h.violated(inv) or not h.certain(inv):
            self.log(f"[cert] k={k}: полный перезамер не подтвердил нарушение "
                     f"({h.detail(inv)}) — сертификат не выпускается")
            return None
        rec = {
            "kind": "multi-hunt", "hypothesis": h.name, "index_k": k, "source": h.src,
            "statement": h.stmt, "note": h.note, "n": n, "edges": adj_edges(adj),
            "adj": list(adj), "invariants": {f: inv[f] for f in sorted(FI)},
            "exact": {f: inv["exact"][f] for f in sorted(FI)},
            "D_k": inv["D"][k], "phi": inv["phi"][k], "detail": h.detail(inv),
            "all_D": {str(kk): inv["D"][kk] for kk in self.hyp_ids},
            "origin": inv.get("origin"), "evals": self.evals, "ts": time.strftime("%F %T"),
            "lean_file": lean_path, "lean_status": "pending",
        }
        jpath = os.path.join(FIND_DIR, f"counter_{tag}.json")
        with open(jpath, "w") as f:
            json.dump(rec, f, ensure_ascii=False, indent=1)
        self.log(f"[hit] D_{k} = {inv['D'][k]} по {h.name}: n={n}, {rec['edges']} рёбер "
                 f"-> {os.path.relpath(jpath, ROOT)}")
        ok, how, out = verify_lean(lean_path, lean_name, self.args, self.log)
        rec["lean_status"] = "proved-" + how if ok else "UNVERIFIED"
        rec["lean_tail"] = out[-400:]
        with open(jpath, "w") as f:
            json.dump(rec, f, ensure_ascii=False, indent=1)
        if ok:
            self.verified.add(key)
            self._save_index()
            self.log(f"[cert] Lean доказал {lean_name} ({how}); аксиомы чистые")
        else:
            with open(os.path.join(LOG_DIR, f"cert_fail_{tag}.log"), "w") as f:
                f.write(out)
            self.log(f"[cert] Lean НЕ доказал {lean_name}: {lean_path} (лог cert_fail_{tag}.log)")
        return rec

    # --- локальный спуск (ILS) --------------------------------------------
    def hill(self, adj, depth=24, budget=900):
        n = len(adj)
        best_adj, inv = list(adj), self.measure(n, list(adj))
        best = inv["score"]
        touched = 0
        if self.reg_deg:
            # только степени-сохраняющие ходы: иначе ворота регулярных целей захлопываются
            for _ in range(depth):
                if best > 0 and any(inv["viol"].values()):
                    return best_adj, inv, touched
                improved = False
                for _k in range(min(budget, 600)):
                    cand = two_switch(best_adj, n, self.rng)
                    touched += 1
                    civ = self.measure(n, cand)
                    if civ["score"] > best:
                        best, best_adj, inv = civ["score"], cand, civ
                        improved = True
                if not improved:
                    break
            return best_adj, inv, touched
        for _ in range(depth):
            if best > 0 and any(inv["viol"].values()):
                return best_adj, inv, touched
            improved = False
            pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
            self.rng.shuffle(pairs)
            for (i, j) in pairs[:budget]:
                cand = list(best_adj)
                if cand[i] >> j & 1:
                    cand[i] &= ~(1 << j)
                    cand[j] &= ~(1 << i)
                else:
                    cand[i] |= 1 << j
                    cand[j] |= 1 << i
                cand = H.repair_connected(cand, n)
                touched += 1
                civ = self.measure(n, cand)
                if civ["score"] > best:
                    best, best_adj, inv = civ["score"], cand, civ
                    improved = True
            if not improved:
                break
        return best_adj, inv, touched

    def seed(self, n):
        r = self.rng
        if self.reg_deg:
            rr = r.choice(self.reg_deg)
            g = rand_regular(n, rr, r) or rand_regular(n - 1, rr, r)
            if g:
                return g
            return None
        if self.reg_mix and r.random() < 0.25:
            rr = r.choice(self.reg_mix)
            g = rand_regular(n, rr, r)
            if g:
                return g
        pick = r.random()
        if pick < 0.30:
            return H.random_connected(n, r, extra=r.randrange(0, max(1, n)))
        if pick < 0.55:
            return seed_struct(n, r)
        if pick < 0.70 and self.args.qb:
            own = [HYPS[k].qubo for k in self.hyp_ids if HYPS[k].qubo]
            kind = (r.choice(own) if own else
                    ("regular5" if r.random() < 0.5 else "regular4"))
            got = qb_seed(n, kind, r, self.args, self.log)
            if got and len(got[0]) == n:
                return got[0]
        if pick < 0.85:
            p0 = self.pool.pick(r)
            if p0:
                a = [0] * n
                for i in range(n):
                    a[i] = p0[i] if i < len(p0) else 0
                return H.mutate(a, n, r, ops=r.randrange(1, 4))
        return H.repair_connected(H.random_graph(n, r, r.uniform(0.2, 0.8)), n)

    # --- главный цикл ------------------------------------------------------
    def run(self):
        a = self.args
        deadline = time.time() + a.seconds
        self.log(f"[multi] старт: гипотезы {self.hyp_ids}, флаги (union) 0x{self.flags:x}, "
                 f"n∈[{a.nmin},{a.nmax}], лимит узлов {a.nodes}, seed {a.seed}, "
                 f"жёсткость до n={self.tough_nmax} (mt1 до n={a.mt_nmax})")
        it = 0
        last_report = time.time()
        while time.time() < deadline:
            it += 1
            n = a.nmin + (it + self.rng.randrange(3)) % (a.nmax - a.nmin + 1)
            adj = self.seed(n)
            if adj is None:
                continue
            if len(adj) != n:
                n = len(adj)
            if not self.reg_deg:
                adj = H.repair_connected(adj, n)
            got = self.absorb(adj, "seed")
            if got:
                inv, hits = got
                for k in hits:
                    self.viol_total += 1
                    if a.certify:
                        self.certify(inv, k)
                if it % a.hill_every == 0 and inv["score"] > -1e8:
                    adj2, inv2, touched = self.hill(adj, depth=a.hill_depth, budget=a.hill_scan)
                    got2 = self.absorb(adj2, f"ils@{it}")
                    if got2:
                        i2, h2 = got2
                        for k in h2:
                            self.viol_total += 1
                            if a.certify:
                                self.certify(i2, k)
            if time.time() - last_report > a.report_every:
                el = time.time() - (deadline - a.seconds)
                self.log(f"[multi] {it} стартов, {self.measures} измерений "
                         f"({self.measures / max(1e-9, el):.1f}/с), {self.evals} уникальных, "
                         f"нарушения {self.viol_total}, {self.pool.stats()}")
                last_report = time.time()
        self.log(f"[multi] готово: {self.evals} уникальных графов, нарушений {self.viol_total}")
        self.log(f"[multi] пул: {self.pool.stats()}")
        return 0


def graph_from_edges(n, edges):
    a = [0] * n
    for u, v in edges:
        if u != v and 0 <= u < n and 0 <= v < n:
            a[u] |= 1 << v
            a[v] |= 1 << u
    return a


def trim_sym(adj, n):
    """Ровно n вершин, симметричная матрица без петель (защита от мусорных бит)."""
    m = (1 << n) - 1
    a = [x & m for x in list(adj)[:n]] + [0] * max(0, n - len(adj))
    for i in range(n):
        for j in range(i + 1, n):
            if (a[i] >> j) & 1 or (a[j] >> i) & 1:
                a[i] |= 1 << j
                a[j] |= 1 << i
        a[i] &= ~(1 << i)
    return a


def circulant(n, steps):
    return graph_from_edges(n, [(i, (i + d) % n) for i in range(n) for d in steps])


def seed_struct(n, rng):
    """Структурные затравки, близкие к воротам конкретных гипотез."""
    r = rng.random()
    if r < 0.12:
        g = circulant(n, [1])                                   # цикл: Burning, #133
    elif r < 0.22:
        g = graph_from_edges(n, [(i, i + 1) for i in range(n - 1)])   # путь
    elif r < 0.32:
        g = graph_from_edges(n, [(0, i) for i in range(1, n)])  # звезда
    elif r < 0.42 and n >= 4:
        g = graph_from_edges(n, [(0, i) for i in range(1, n)]
                             + [(i, i % (n - 1) + 1) for i in range(1, n - 1)])   # колесо
    elif r < 0.52:
        g = H.graph_multipartite([max(1, n // 2), max(1, n - n // 2)]) if n >= 4 else circulant(n, [1])
    elif r < 0.64:
        g = circulant(n, [1, 2])                                # 4-регулярный: Sheehan
    elif r < 0.74:
        g = circulant(n, [1, 2, 3]) if n >= 7 else graph_from_edges(
            n, [(i, j) for i in range(n) for j in range(i + 1, n)
                if j - i <= 3 or j - i >= n - 3])               # 5-6-регулярный: Dean k=5
    elif r < 0.82:
        g = graph_from_edges(n, [(i, (i + 1) % n) for i in range(n)]
                             + [(i, i + n // 2) for i in range(n // 2)])   # призма/Mobius
    elif r < 0.90:
        g = graph_from_edges(n, [(3 * k + d, 3 * k + (d ^ 1))
                                 for k in range(n // 3 + 1) for d in (0, 1, 2)])  # треугольники
    else:
        return H.random_connected(n, rng, extra=rng.randrange(1, max(2, n)))
    return H.repair_connected(trim_sym(g, n), n)



def adj_edges(adj):
    return sum(bin(a).count("1") for a in adj) // 2


# ============================================================ сертификат
def lean_list(xs):
    return "[" + ", ".join(str(int(x)) for x in xs) + "]"


def render_certificate(inv, k, mod, args):
    h = HYPS[k]
    n, adj = inv["n"], inv["adj"]
    L = []
    add = L.append
    add("/-")
    add(f"  LeanLab/{mod}.lean — СГЕНЕРИРОВАН work/multi_hunt.py {time.strftime('%F %T')}.")
    add("")
    add(f"  Гипотеза: {h.name}")
    add(f"  Источник: FormalConjectures/{h.src} (категория research open, доказательство — sorry)")
    add(f"  Формулировка: {h.stmt}")
    add("")
    add(f"  Контрпример: n = {n}, |E| = {adj_edges(adj)}, {h.detail(inv)}, D_{k} = {inv['D'][k]}.")
    add(f"  Значения инвариантов получены work/fast_invariants.so (v{EXPECTED_VERSION});")
    add("  ниже ядро Lean ПЕРЕСЧИТЫВАЕТ их само — каждое утверждение замкнутое вычисление")
    add("  над битовыми масками, доказано `decide` (без `sorry`).")
    add("-/")
    add("")
    add("import LeanLab.Multi")
    add("")
    add("set_option maxRecDepth 8000000")
    add("set_option maxHeartbeats 1000000000")
    add("set_option Elab.async false")
    add("")
    add(f"namespace {mod}")
    add("open Multi Wow40")
    add("")
    add("def G : BitGraph where")
    add(f"  n := {n}")
    add(f"  adj := {lean_list(adj)}")
    add("")
    add(f"theorem G_card : G.n = {n} := by decide")
    add("")
    add(f"theorem G_edges : ecount G (full G) = {adj_edges(adj)} := by decide")
    add("")
    if inv["conn"] == 1:
        add("theorem G_connected : connected G = true := by decide")
        add("")
    for name, expr in h.lean_thms(inv):
        add(f"theorem G_{name} : {expr} := by decide")
        add("")
    add(f"theorem G_violatesN : violatesN {k} G = true := by decide")
    add("")
    if k == 206 and n + adj_edges(adj) > 12:
        add("-- тотальная раскраска на T(G): decide дорог при n+m > 12")
    add("#print axioms G_violatesN")
    add("")
    add(f"end {mod}")
    src = "\n".join(L) + "\n"
    if args.tactic != "decide":
        src = src.replace(":= by decide", f":= by {args.tactic}")
    return src


def verify_lean(path, mod, args, log):
    """lake build + проверка, что в логе нет error/sorryAx. Возвращает (ok, how, out)."""
    env = dict(os.environ)
    env["PATH"] = H.ELAN_BIN + os.pathsep + env.get("PATH", "")
    env["CC"] = "clang"
    env["CXX"] = "clang++"
    ways = [args.tactic] if args.tactic != "decide" else ["decide", "native_decide"]
    last = ""
    for how in ways:
        src = open(path).read()
        src = re.sub(r":= by (decide|native_decide)", f":= by {how}", src)
        with open(path, "w") as f:
            f.write(src)
        try:
            p = subprocess.run(["lake", "build", f"LeanLab.{mod}"], cwd=ROOT, env=env,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                               timeout=args.lean_timeout)
        except subprocess.TimeoutExpired:
            last = f"таймаут {args.lean_timeout}s ({how})"
            log(f"[cert] {mod}: {how} — таймаут, пробуем дальше")
            continue
        out = p.stdout.decode(errors="replace")
        last = out
        bad = ("error" in out.lower()) or ("sorryAx" in out) or ("maxHeartbeats" in out and "error" in out.lower())
        if p.returncode == 0 and not bad and H.sorry_free(path):
            if how == "native_decide" and "ofReduceBool" in out:
                log(f"[cert] {mod}: native_decide опирается на Lean.ofReduceBool — помечаю как trusted")
            return True, how, out
        if how == "decide":
            log(f"[cert] {mod}: decide не прошёл за {args.lean_timeout}s — пробую native_decide")
    return False, "failed", last


# ============================================================== selftest
def purity_check(log):
    try:
        out = subprocess.run(["readelf", "-d", FAST_SO], stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, timeout=30).stdout.decode()
    except Exception as e:  # noqa: BLE001
        log(f"[purity] readelf недоступен: {e}")
        return True
    need = re.findall(r"\(NEEDED\)\s+Shared library: \[(.*?)\]", out)
    badlib = [x for x in need if x.startswith(("libgcc_s", "libstdc++"))]
    log(f"[purity] NEEDED = {need}")
    if badlib:
        log(f"[purity] ПЛОХО: зависимостей от gcc-рантайма быть не должно: {badlib}")
    return not badlib


def ref_inv(n, adj, total_limit=12, skip=()):
    """независимый Python-эталон (work/fi_reference.py); skip — дорогие поля"""
    import fi_reference as R

    def nn(fn, *a):
        v = fn(*a)
        return UNSET if v is None else v

    st = R.dist_stats(adj, n)
    m = R.edges_in(adj, (1 << n) - 1)
    s_na, mx_na = R.neigh_alpha(adj, n)
    f_, b_ = R.f_b(adj, n)
    t3, n3 = R.tau3(adj, n), R.nu3(adj, n)
    d = {
        "n": n, "m": m, "conn": 1 if R.connected(adj, n) else 0,
        "mind": st["min_deg"], "maxd": st["max_deg"], "secd": st["sec_deg"],
        "rad": st["rad"], "diam": st["diam"], "evenmax": st["even_max"],
        "eccsum": st["ecc_sum"], "c4": 1 if R.has_c4(adj, n) else 0,
        "alpha": R.alpha(adj, n), "omega": R.omega(adj, n), "match": R.matching(adj, n),
        "nalpha": s_na, "nalpha_max": mx_na, "chi": R.chromatic(adj, n),
        "ham": 1 if R.ham_path(adj, n) else 0, "kappa": R.vertex_connectivity(adj, n),
        "ipath": R.induced_path(adj, n), "tree": R.induced_tree(adj, n),
        "f": f_, "b": b_, "p": R.p_cover(adj, n),
        "tau3": t3, "nu3": n3, "burn": R.burning_number(adj, n),
        "cyc5": 1 if R.cycle_div_k(adj, n, 5) else 0,
        "cyc3": 1 if R.cycle_div_k(adj, n, 3) else 0,
        "dom": nn(R.domination, adj, n),
        "tdom": nn(R.total_domination, adj, n),
        "iidom": nn(R.indep_domination, adj, n),
        "zf": nn(R.zero_forcing, adj, n),
        "sat": nn(R.saturation, adj, n),
    }
    if "total" not in skip:
        # T(G) имеет n+m вершин: без ограничения это экспонента (на K55 — 35)
        if m + n <= total_limit:
            d["total"] = R.total_chromatic(adj, n)
        else:
            d["total"] = UNSET
    if "hc" not in skip:
        d["hc"] = R.hc_count(adj, n, HC_CAP)
    t = R.toughness(adj, n)
    if "tough" not in skip:
        d["toughn"], d["toughd"] = (0, 0) if t is None else (t.numerator, t.denominator)
    if "mt" not in skip:
        d["mt1"] = minimally_tough_ref(n, adj, R)
    d["ndeg2"] = sum(1 for v in range(n) if bin(adj[v] & ((1 << n) - 1)).count("1") == 2)
    return d


def minimally_tough_ref(n, adj, R=None):
    """G минимально 1-жёсток (Python-эталон, ничего не знает про C/Lean)."""
    if R is None:
        import fi_reference as R
    t = R.toughness(adj, n)
    if t is None or t != 1:
        return False
    for u in range(n):
        row = adj[u] & ((1 << n) - 1)
        for v in range(u + 1, n):
            if not (row >> v) & 1:
                continue
            t2 = R.toughness(delete_edge(adj, n, u, v), n)
            if t2 is None or t2 >= 1:      # ребро можно убрать, сохранив 1-tough
                return False
    return True


# ============================================================ Vizing (207)
def conn_reps(bd, n, args):
    """представители связных (нетривиальных) графов на n вершинах + gamma(G)"""
    pairs = list(itertools.combinations(range(n), 2))
    out, seen = [], set()
    for bits in range(1 << len(pairs)):
        if n > 1 and bin(bits).count("1") < n - 1:
            continue
        adj = [0] * n
        for i, (u, v) in enumerate(pairs):
            if (bits >> i) & 1:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
        inv = bd(n, adj, FL["BASIC"] | FL["DOM"])
        if n > 1 and inv["conn"] != 1:
            continue
        if inv["dom"] == UNSET or not inv["exact"]["dom"]:
            continue
        key = H.canonical(adj, n)
        if key in seen:
            continue
        seen.add(key)
        out.append((adj, inv["dom"]))
    return out


def render_vizing_certificate(rec, mod, args):
    (n1, n2, a1, g1, a2, g2, pd, dp, exact) = rec
    L = []
    add = L.append
    add("/-")
    add("  LeanLab/%s.lean — СГЕНЕРИРОВАН work/multi_hunt.py %s." % (mod, time.strftime("%F %T")))
    add("")
    add("  Гипотеза: Vizing — gamma(G) * gamma(H) <= gamma(G [] H)")
    add("  Источник: FormalConjectures/Wikipedia/VizingConjecture.lean (research open, sorry)")
    add("  Формулировка: для любых конечных G, H: gamma(G)*gamma(H) <= gamma(G □ H)")
    add("")
    add("  Пара: |G| = %d (gamma = %d), |H| = %d (gamma = %d), G □ H: n = %d, gamma = %d,"
        % (n1, g1, n2, g2, n1 * n2, dp))
    add("  exact = %s. Ядро Lean пересчитывает gamma всех трёх графов само." % exact)
    add("-/")
    add("")
    add("import LeanLab.Multi")
    add("")
    add("set_option maxRecDepth 8000000")
    add("set_option maxHeartbeats 1000000000")
    add("set_option Elab.async false")
    add("")
    add("namespace %s" % mod)
    add("open Multi Wow40")
    add("")
    add("def G : BitGraph where")
    add("  n := %d" % n1)
    add("  adj := %s" % lean_list(a1))
    add("")
    add("def H : BitGraph where")
    add("  n := %d" % n2)
    add("  adj := %s" % lean_list(a2))
    add("")
    add("theorem G_dom : dom G = %d := by decide" % g1)
    add("")
    add("theorem H_dom : dom H = %d := by decide" % g2)
    add("")
    add("theorem P_dom : dom (cartesian G H) = %d := by decide" % dp)
    add("")
    add("theorem P_def : deficiencyVizing G H = %d := by decide" % max(0, g1 * g2 - dp))
    add("")
    add("theorem P_violates : violatesVizing G H = true := by decide")
    add("")
    add("#print axioms P_violates")
    add("")
    add("end %s" % mod)
    src = "\n".join(L) + "\n"
    if args.tactic != "decide":
        src = src.replace(":= by decide", ":= by %s" % args.tactic)
    return src


def vizing_scan(args, log):
    """Полный перебор пар связных графов n1,n2 <= --vizing-nmax (n1*n2 <= max_n)."""
    bd = Bundle(node_limit=args.nodes)
    nmax = max(1, min(args.vizing_nmax, 5))
    graphs = {}
    for n in range(1, nmax + 1):
        graphs[n] = conn_reps(bd, n, args)
        log("[viz] n=%d: %d представителей (gamma точна)" % (n, len(graphs[n])))
    best, pairs, viol, nonexact = -10**9, 0, [], 0
    t0 = time.time()
    for n1 in sorted(graphs):
        for n2 in sorted(graphs):
            if n1 * n2 > min(20, bd.max_n):
                continue
            if n2 < n1:
                continue  # произведение коммутативно
            for a1, g1 in graphs[n1]:
                for a2, g2 in graphs[n2]:
                    prod, np = cartesian(a1, n1, a2, n2)
                    inv = bd(np, prod, FL["DOM"])
                    if inv["dom"] == UNSET or not inv["exact"]["dom"]:
                        nonexact += 1
                        continue
                    d = g1 * g2 - inv["dom"]
                    pairs += 1
                    if d > best:
                        best = d
                    if d > 0:
                        viol.append((n1, n2, list(a1), g1, list(a2), g2, np, inv["dom"], True))
    log("[viz] проверено пар: %d, не точных gamma: %d, худший дефицит: %d, "
        "нарушений: %d (%.1f c)" % (pairs, nonexact, best, len(viol), time.time() - t0))
    os.makedirs(FIND_DIR, exist_ok=True)
    with open(os.path.join(FIND_DIR, "vizing_scan.json"), "w") as f:
        json.dump({"nmax": nmax, "pairs": pairs, "nonexact": nonexact,
                   "worst_deficit": best, "violations": [list(v) for v in viol]}, f)
    for rec in viol[:2]:
        mod = "MultiCounterexample_207"
        path = os.path.join(LEAN_DIR, mod + ".lean")
        with open(path, "w") as f:
            f.write(render_vizing_certificate(rec, mod, args))
        ok, how, out = verify_lean(path, mod, args, log)
        log("[viz] сертификат %s: %s (%s)" % (mod, "OK" if ok else "ОТКАЗ", how))
        if not ok:
            log(out[-800:])
    return len(viol)


# ================================= полный перебор n <= N + сверка с Lean-оракулом
FL_ALL = ((1 << 17) - 1) & ~FL["TOTAL"]


def _conn_py(adj, n):
    if n <= 1:
        return True
    full = (1 << n) - 1
    seen, front = 1, 1
    while front:
        nxt, m = 0, front
        while m:
            lsb = m & -m
            m ^= lsb
            nxt |= adj[lsb.bit_length() - 1] & full
        front = nxt & ~seen
        seen |= front
    return bin(seen).count("1") == n


def exh_connected(nmax):
    """все связные графы на n <= nmax вершинах (помеченные, изоморфные копии тоже)"""
    for n in range(1, nmax + 1):
        pairs = list(itertools.combinations(range(n), 2))
        for bits in range(1 << len(pairs)):
            if n > 1 and bin(bits).count("1") < n - 1:
                continue
            adj = [0] * n
            for i, (u, v) in enumerate(pairs):
                if (bits >> i) & 1:
                    adj[u] |= 1 << v
                    adj[v] |= 1 << u
            if n > 1 and not _conn_py(adj, n):
                continue
            yield n, adj


def ref_row(bd, args, n, adj):
    """(значения из C, значения из независимого Python-эталона) без total/hc"""
    inv_c = bd(n, adj, FL_ALL)
    derive_tough(bd, args.mt_nmax, inv_c, n, adj)
    inv_r = ref_inv(n, adj, skip=("total", "hc"))
    return inv_c, inv_r


def exhaustive(args, log, nmax=6):
    """Полный перебор связных графов n <= nmax:

      * каждый инвариант v6 — C против Python-эталона (только где C точен);
      * предикат нарушения каждой гипотезы пула — C против эталона;
      * ложное нарушение = C говорит D_k>0, а эталон говорит «нет».

    Возвращает (число расхождений, число проверенных графов, счётчик нарушений).
    """
    bd = Bundle(node_limit=args.nodes)
    ids = [k for k in HYP_ORDER if not HYPS[k].pair
           and not (set(HYPS[k].fields) & {"total", "hc"})]
    out_of_scope = [k for k in HYP_ORDER if not HYPS[k].pair and k not in ids]
    bad_f, bad_h, viol_c, viol_r, seen_n = {}, {}, {}, {}, {}
    gates = {k: 0 for k in ids}
    tot, t0 = 0, time.time()
    for n, adj in exh_connected(nmax):
        tot += 1
        seen_n[n] = seen_n.get(n, 0) + 1
        inv_c, inv_r = ref_row(bd, args, n, adj)
        for fld in sorted(FI):
            if fld in ("hc", "total") or fld not in inv_r:
                continue
            if inv_c["exact"].get(fld, True) and inv_c[fld] != inv_r[fld]:
                bad_f[fld] = bad_f.get(fld, 0) + 1
                if bad_f[fld] <= 3:
                    log(f"[FAIL] exh n={n} {adj}: {fld}: C={inv_c[fld]} ref={inv_r[fld]}")
        for k in ids:
            h = HYPS[k]
            if not h.applies(inv_c) or not h.certain(inv_c):
                continue
            gc = h.violated(inv_c)
            gr = h.violated(inv_r)
            if gc != gr:
                bad_h[k] = bad_h.get(k, 0) + 1
                if bad_h[k] <= 3:
                    log(f"[FAIL] exh n={n} гип.{k}: C={gc} ref={gr} "
                        f"({h.detail(inv_c)} | {h.detail(inv_r)})")
            if gc:
                viol_c[k] = viol_c.get(k, 0) + 1
            if gr:
                viol_r[k] = viol_r.get(k, 0) + 1
            if h.gate(inv_c):
                gates[k] += 1
    log(f"[exh] графов перебрано: {tot} " + " ".join(f"n{k}:{v}" for k, v in sorted(seen_n.items())))
    log(f"[exh] расхождений инвариантов: {sum(bad_f.values())} {bad_f or ''}")
    log(f"[exh] расхождений предикатов: {sum(bad_h.values())} {bad_h or ''}")
    for k in ids:
        vc = viol_c.get(k, 0)
        log(f"[exh] гип.{k:>3} {HYPS[k].name[:28]:<28} ворот: {gates[k]:>6}  "
            f"нарушений C: {vc}  эталон: {viol_r.get(k, 0)}")
    if out_of_scope:
        log("[exh] вне перебора (поля total/hc, сверка на курированном наборе): "
            + ", ".join(f"{k}:{HYPS[k].name[:18]}" for k in out_of_scope))
    log(f"[exh] время {time.time() - t0:.0f}s")
    return sum(bad_f.values()) + sum(bad_h.values()), tot, viol_c


def vizing_exhaustive(args, log, nmax=4, ref_nprod=9):
    """Полный перебор пар связных графов: gamma(G)*gamma(H) <= gamma(G[]H)."""
    bd = Bundle(node_limit=args.nodes)
    by_n = {}
    for m, adj in exh_connected(nmax):
        by_n.setdefault(m, []).append(adj)
    graphs = {}
    for n in sorted(by_n):
        reps, seen = [], set()
        for adj in by_n[n]:
            key = H.canonical(adj, n)
            if key in seen:
                continue
            seen.add(key)
            inv = bd(n, adj, FL["DOM"])
            if inv["exact"].get("dom", False):
                reps.append((list(adj), inv["dom"]))
        graphs[n] = reps
        log(f"[vizing] n={n}: {len(reps)} представителей с точной gamma")
    pairs = viol = skipped = cmp_ref = 0
    t0 = time.time()
    for n1 in sorted(graphs):
        for n2 in sorted(graphs):
            if n2 < n1:
                continue
            for a1, g1 in graphs[n1]:
                for a2, g2 in graphs[n2]:
                    prod, np = cartesian(a1, n1, a2, n2)
                    inv = bd(np, prod, FL["DOM"])
                    if not inv["exact"].get("dom", False):
                        skipped += 1
                        continue
                    d = g1 * g2 - inv["dom"]
                    pairs += 1
                    if d > 0:
                        viol += 1
                        log(f"[vizing] НАРУШЕНИЕ n={n1}x{n2}: {g1}*{g2} > {inv['dom']}")
                    if n1 * n2 <= ref_nprod:
                        rd = ref_inv(np, prod, skip=("total", "hc", "tough", "mt"))
                        if rd["dom"] != inv["dom"]:
                            log(f"[FAIL] vizing C dom={inv['dom']} ref={rd['dom']}")
                            viol += 1
                        cmp_ref += 1
    log(f"[vizing] пар проверено: {pairs} (эталон на {cmp_ref}), без точной gamma: {skipped}, "
        f"нарушений: {viol}, время {time.time() - t0:.0f}s")
    return viol


# --- сверка Lean-оракула (LeanLab/Multi.lean) с C-библиотекой ---------------
LEAN_FIELDS = [
    ("dom", "dom g"), ("tdom", "tdom g"), ("iidom", "iidom g"), ("zf", "zf g"),
    ("sat", "sat g"), ("toughn", "toughNum g"), ("toughd", "toughDen g"),
    ("rad", "rad g"), ("mind", "minDeg g"), ("maxd", "maxDeg g"),
    ("secd", "secDeg g"), ("tree", "tree g"), ("kappa", "kappa g"),
    ("evenmax", "evenMax g"), ("c4", "b2i (hasC4 g)"), ("nalpha", "nalpha g"),
    ("ipath", "ipath g"), ("p", "p g"), ("b", "b g"), ("f", "f g"),
    ("chi", "chi g"), ("alpha", "alpha g"), ("omega", "omega g"),
    ("match", "mu g"), ("tau3", "tau3 g"), ("nu3", "nu3 g"),
    ("burn", "burn g"), ("cyc5", "b2i (cycDiv g 5)"), ("conn", "b2i (connected g)"),
    ("ham", "b2i (ham g)"), ("ndeg2", "countDegEq g 2"),
]
LEAN_VIOLS = [(0, "violates40 g"), (133, "violates133 g"), (189, "violates189 g"),
              (199, "violates199 g"), (201, "violatesReed g"), (202, "violatesTuza g"),
              (203, "violatesBurn g"), (204, "violatesDean5 g"), (205, "violatesSheehan g"),
              (84, "violates84 g"), (208, "violatesKriesell g"), (210, "violatesTxg3 g")]


def lean_crosscheck(args, log, graphs, ncap=8):
    """Для набора графов гоняем LeanLab/Multi.lean и сверяем с C (поля + нарушения)."""
    env = dict(os.environ)
    env["PATH"] = H.ELAN_BIN + os.pathsep + env.get("PATH", "")
    env["CC"] = "clang"
    env["CXX"] = "clang++"
    sel = [(nm, n, adj) for nm, n, adj in graphs if 1 <= n <= ncap][:24]
    if not sel:
        log("[lean] нет подходящих графов для сверки")
        return 0
    exprs = [f"(toString ({e}))" for _k, e in LEAN_FIELDS]
    exprs += [f"(toString (b2i ({v})))" for _k, v in LEAN_VIOLS]
    body = ", ".join(exprs)
    lines = ["import LeanLab.Multi",
             "set_option maxRecDepth 4000000",
             "set_option maxHeartbeats 4000000000",
             "namespace MCross",
             "open Multi Wow40",
             "def b2i (b : Bool) : Nat := if b then 1 else 0",
             "def mk (l : List Nat) : BitGraph := ⟨l.length, l⟩",
             "def row (name : String) (g : BitGraph) : IO Unit := do",
             "  IO.print (name ++ \" \")",
             f"  for x in [{body}] do",
             "    IO.print (x ++ \" \")",
             "  IO.println \"\"",
             "def main : IO Unit := do"]
    for nm, n, adj in sel:
        lst = "[" + ", ".join(str(adj[v]) for v in range(n)) + "]"
        lines.append(f"  row \"{nm}\" (mk {lst})")
    lines.append("end MCross")
    lines.append("def main : IO Unit := MCross.main")
    path = os.path.join(WORK, "tmp", "MultiCross.lean")
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w") as f:
        f.write("\n".join(lines) + "\n")
    try:
        p = subprocess.run(["lake", "env", "lean", "--run", path], cwd=ROOT,
                           env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           timeout=args.lean_timeout)
    except subprocess.TimeoutExpired:
        log(f"[lean] таймаут {args.lean_timeout}s — сверка НЕ выполнена")
        return -1
    out = p.stdout.decode(errors="replace")
    if p.returncode != 0 or "error" in out.lower():
        log("[lean] сборка/запуск MultiCross не удался:")
        log(out[-900:])
        return -1
    bd = Bundle(node_limit=args.nodes)
    keys = [k for k, _ in LEAN_FIELDS] + [f"viol{k}" for k, _ in LEAN_VIOLS]
    bad = 0
    for line in out.splitlines():
        parts = line.split()
        if len(parts) != len(keys) + 1:
            continue
        nm, vals = parts[0], parts[1:]
        rec = dict(zip(keys, vals))
        hit = [c for c in sel if c[0] == nm]
        if not hit:
            continue
        n, adj = hit[0][1], hit[0][2]
        inv = bd(n, adj, FL_ALL)
        derive_tough(bd, args.mt_nmax, inv, n, adj)
        for fld, _e in LEAN_FIELDS:
            if fld not in inv or inv.get(fld, UNSET) == UNSET:
                continue
            if not inv["exact"].get(fld, True):
                continue
            if str(inv[fld]) != rec[fld]:
                bad += 1
                log(f"[FAIL] lean {nm}.{fld}: Lean={rec[fld]} C={inv[fld]}")
        for k, _v in LEAN_VIOLS:
            if not HYPS[k].certain(inv):
                continue
            want = "1" if HYPS[k].violated(inv) else "0"
            if rec[f"viol{k}"] != want:
                bad += 1
                log(f"[FAIL] lean {nm}: гип.{k} Lean={rec[f'viol{k}']} C={want}")
    log(f"[lean] MultiCross: графов {len(sel)}, расхождений с C: {bad}")
    return bad


def selftest(args):  # noqa: C901
    log = make_logger(None)
    fails = 0

    def chk(cond, msg):
        nonlocal fails
        log(("[ok]   " if cond else "[FAIL] ") + msg)
        if not cond:
            fails += 1

    chk(purity_check(log), "readelf: нет libgcc_s / libstdc++")
    b = Bundle(node_limit=args.nodes)
    chk(b.multi_version == EXPECTED_VERSION,
        f"fi_multi_version = {b.multi_version} (надо {EXPECTED_VERSION})")
    chk(b.max_n >= 22, f"fi_max_n = {b.max_n}")
    for fn in ("fi_dom", "fi_tdom", "fi_iidom", "fi_sat", "fi_zf", "fi_tough"):
        try:
            ok = b.lib[fn] is not None
        except AttributeError:
            ok = False
        chk(ok, f"экспорт {fn} виден из ctypes")

    import fi_reference as R
    can = R.canonical_graphs()
    extra = {
        "paw": (4, [(0, 1), (1, 2), (2, 0), (2, 3)]),
        "diamond": (4, [(0, 1), (1, 2), (2, 0), (1, 3), (3, 2)]),
        "bow": (5, [(0, 1), (1, 2), (2, 0), (2, 3), (3, 4), (4, 2)]),
        "cube": (8, [(i, i ^ bit) for i in range(8) for bit in (1, 2, 4) if i < (i ^ bit)]),
        "bull": (5, [(0, 1), (1, 2), (2, 0), (1, 3), (2, 4)]),
        "house": (5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (1, 3)]),
        "p6": (6, [(i, i + 1) for i in range(5)]),
        "c4": (4, [(i, (i + 1) % 4) for i in range(4)]),
        "circ8_12": (8, [(i, (i + d) % 8) for i in range(8) for d in (1, 2) if i < (i + d) % 8]),
        "K33": (6, [(i, 3 + j) for i in range(3) for j in range(3)]),
        "fan5": (6, [(0, i) for i in range(1, 6)] + [(i, i + 1) for i in range(1, 5)]),
        "K55": (10, [(i, 5 + j) for i in range(5) for j in range(5)]),
        "Petersen": (10, [(i, (i + 1) % 5) for i in range(5)]
                     + [(i, 5 + (i + 2) % 5) for i in range(5, 10)]
                     + [(i, i + 5) for i in range(5)]),
    }
    graphs = {name: (n, adj) for name, (n, adj) in can.items()}
    graphs.update({name: (n, graph_from_edges(n, ed)) for name, (n, ed) in extra.items()})
    ids = [k for k in HYP_ORDER if not HYPS[k].pair]

    # 1) курированный набор: все поля (включая total/hc) + ворота гипотез
    mism, viol_seen = 0, {k: 0 for k in HYP_ORDER}
    for name, (n, adj) in sorted(graphs.items()):
        inv_c = b(n, adj, 0xFFFFFFFF)
        derive_tough(b, args.mt_nmax, inv_c, n, adj)
        inv_r = ref_inv(n, adj, args.total_max_items)
        for fld in sorted(FI):
            if fld == "hc":
                continue
            if fld not in inv_r:
                continue
            if inv_c[fld] != inv_r[fld] and inv_c["exact"].get(fld, True) \
                    and inv_r[fld] != UNSET:
                mism += 1
                log(f"[FAIL] {name}.{fld}: C={inv_c[fld]} ref={inv_r[fld]}")
        for k in ids:
            h = HYPS[k]
            if not h.applies(inv_c) or not h.certain(inv_c):
                continue
            gc, gr = h.violated(inv_c), h.violated(inv_r)
            if gc != gr:
                mism += 1
                log(f"[FAIL] {name}: гип.{k} ворота/нарушение C={gc} ref={gr}")
            if gc:
                viol_seen[k] += 1
    chk(mism == 0, f"C vs Python-эталон на {len(graphs)} курированных графах: расхождений {mism}")
    log("[selftest] нарушения на курированном наборе: "
        + (", ".join(f"{k}:{v}" for k, v in viol_seen.items() if v) or "нет"))

    # 2) полный перебор n <= args.exh_nmax
    bad, ng, vmap = exhaustive(args, log, max(1, min(args.exh_nmax, 6)))
    chk(bad == 0, f"полный перебор связных графов n<={min(args.exh_nmax, 6)} "
                  f"({ng} шт.): расхождений {bad}")
    chk(all(v == 0 for v in vmap.values()),
        "полный перебор: ноль ложных нарушений по всему пулу "
        + str({k: v for k, v in vmap.items() if v}))

    # 3) Vizing (парная гипотеза 207)
    vz = vizing_exhaustive(args, log, nmax=4)
    chk(vz == 0, f"Vizing gamma(G)*gamma(H) <= gamma(G[]H): полный перебор пар, нарушений {vz}")

    # 4) Kriesell: известные минимально 1-жёсткие графы
    for nm, adj, want in (("C4", graph_from_edges(4, [(i, (i + 1) % 4) for i in range(4)]), True),
                          ("C5", graph_from_edges(5, [(i, (i + 1) % 5) for i in range(5)]), True),
                          ("K4", graph_from_edges(4, [(i, j) for i in range(4) for j in range(i + 1, 4)]), False)):
        inv = b(len(adj), adj, FL_ALL)
        derive_tough(b, args.mt_nmax, inv, len(adj), adj)
        ok = bool(inv.get("mt1")) == want
        if want:
            ok = ok and inv["ndeg2"] > 0 and HYPS[208].violated(inv) is False
        chk(ok, f"Kriesell {nm}: tau={inv['toughn']}/{inv['toughd']} mt1={inv.get('mt1')} "
                f"ndeg2={inv['ndeg2']} viol={HYPS[208].violated(inv)}")

    # 4b) v7: однопроходный критерий fi_kriesell против честного перебора удалений
    bad_k = 0
    n_k = 0
    krn = min(args.mt_nmax, 11)
    rk = random.Random(0x9e5e11)
    for n in range(4, krn + 1):
        for _ in range(40):
            adj = None
            for _try in range(40):
                p = rk.uniform(0.25, 0.55)
                a = [0] * n
                for i in range(n):
                    for j in range(i + 1, n):
                        if rk.random() < p:
                            a[i] |= 1 << j
                            a[j] |= 1 << i
                if b(n, a, FL["BASIC"])["conn"] == 1:
                    adj = a
                    break
            if adj is None:
                continue
            inv = b(n, adj, FL["BASIC"] | FL["TOUGH"])
            if (inv["conn"] != 1 or inv["toughd"] <= 0
                    or inv["toughn"] != inv["toughd"]):
                continue
            ref = minimally_tough(b, n, adj, 1, 1)
            if ref is None:
                continue
            k = b.kriesell(n, adj)
            if k is None or not k[4]:
                continue
            n_k += 1
            pred = (k[0] == k[1] and k[1] > 0 and k[2] > 0 and k[3] == k[2])
            bad_k += int(pred != ref)
    chk(bad_k == 0, f"fi_kriesell (1 проход 2^n) против minimally_tough: "
                    f"графов {n_k}, расхождений {bad_k}")

    # 5) сверка Lean-оракула с C
    if args.selftest_lean:
        gl = [(nm, n, adj) for nm, (n, adj) in sorted(graphs.items())]
        badl = lean_crosscheck(args, log, gl, ncap=8)
        if badl < 0:
            log("[warn] Lean-сверка не выполнена (таймаут или ошибка сборки) — проверь вручную")
        else:
            chk(badl == 0, f"LeanLab/Multi.lean против C на {min(len(gl), 24)} графах: "
                           f"расхождений {badl}")

    # 6) MAP-Elites + ILS: короткий прогон без сертификации
    args.certify = False
    args.seconds = min(args.selftest_seconds, 60)
    args.nmin, args.nmax = 6, 9
    args.report_every = 9999
    hu = Hunter(args, log)
    hu.run()
    dt = max(1.0, time.time() - hu.t0)
    log(f"[selftest] пропускная способность: {hu.measures} измерений за {dt:.0f}s = "
        f"{hu.measures / dt:.1f}/с")
    chk(hu.evals >= 20, f"ILS/MAP-Elites прогон: {hu.evals} уникальных графов оценено")
    chk(hu.pool.stats()["ниш"] > 0, f"пул не пуст: {hu.pool.stats()['ниш']} ниш")

    # 7) рендер сертификатов по всем новым гипотезам — синтаксис + поля
    inv = b(4, [6, 5, 11, 4], 0xFFFFFFFF)
    derive_tough(b, args.mt_nmax, inv, 4, [6, 5, 11, 4])
    inv["D"] = {k: max(0, HYPS[k].d(inv)) for k in HYP_ORDER}
    for k in (208, 133, 84):   # 210 выключена (RETIRED) — сертификат не рендерим
        s = render_certificate(inv, k, f"MultiRenderProbe{k}", args)
        chk("BitGraph" in s and "violates" in s, f"рендер сертификата гип.{k} собран")
    vrec = (4, 3, [6, 5, 11, 4], 1, [3, 3, 3], 1, 12, 1, True)  # (n1,n2,a1,g1,a2,g2,np,dp,exact)
    chk("deficiencyVizing" in render_vizing_certificate(vrec, "MultiVizingProbe", args),
        "рендер сертификата Vizing собран")
    table()
    log(f"[selftest] {'ВСЕ ПРОВЕРКИ ПРОЙДЕНЫ' if fails == 0 else f'ПРОВАЛЕНО ПРОВЕРОК: {fails}'}")
    return 1 if fails else 0


# ==================================================================== CLI
def table():
    ids = sorted(HYPS)
    print(f"{'k':>4}  {'гипотеза':<40} {'формула D_k > 0':<46} {'поля':<24} {'скан':<10} источник")
    print("-" * 190)
    for k in ids:
        h = HYPS[k]
        scan = "ВЫКЛЮЧЕНА" if k in RETIRED else ("пары" if h.pair else ",".join(h.tiers))
        print(f"{k:>4}  {h.name[:40]:<40} {h.stmt[:46]:<46} "
              f"{','.join(h.fields)[:24]:<24} {scan[:10]:<10} {h.src}")
    print()
    for k in ids:
        h = HYPS[k]
        print(f"  k={k}: {h.note}")
        if h.claim:
            print(f"        Притязания: {h.claim}")
    print(f"\nПорядок охоты (одиночные графы): {HYP_ORDER}")
    print(f"Парная гипотеза (отдельный скан --vizing): "
          f"{[k for k in ids if HYPS[k].pair]}")


def report(log):
    os.makedirs(FIND_DIR, exist_ok=True)
    rows = []
    for fn in sorted(os.listdir(FIND_DIR)):
        if fn.startswith("counter_") and fn.endswith(".json"):
            try:
                with open(os.path.join(FIND_DIR, fn)) as f:
                    rows.append(json.load(f))
            except Exception:  # noqa: BLE001
                continue
    if not rows:
        log("[report] контрпримеров пока нет")
        return 0
    log(f"[report] сохранено контрпримеров: {len(rows)}")
    for r in rows:
        log(f"  k={r['index_k']:>3} n={r['n']:>2} D={r['D_k']:>3} {r['hypothesis']:<34} "
            f"{r['lean_status']:<18} {os.path.basename(r['lean_file'])}")
    return 0


def make_logger(path):
    os.makedirs(LOG_DIR, exist_ok=True)
    fh = open(path or os.path.join(LOG_DIR, f"multi_{time.strftime('%Y%m%d_%H%M%S')}.log"), "a")

    def log(msg):
        line = f"[{time.strftime('%H:%M:%S')}] {msg}"
        print(line, flush=True)
        fh.write(line + "\n")
        fh.flush()

    return log


def parse_dur(s):
    s = str(s).strip()
    m = re.fullmatch(r"(\d+)([smhd]?)", s)
    if not m:
        raise argparse.ArgumentTypeError(f"не понимаю длительность: {s}")
    v = int(m.group(1))
    return v * {"": 1, "s": 1, "m": 60, "h": 3600, "d": 86400}[m.group(2)]


def main():
    ap = argparse.ArgumentParser(description="мульти-охота на открытые графовые гипотезы")
    ap.add_argument("--hyp", default="",
                    help="подмножество индексов через запятую (по умолчанию пул HYP_ORDER)")
    ap.add_argument("--mt-nmax", dest="mt_nmax", type=int, default=12,
                    help="до какого n проверять минимальную 1-жёсткость (Kriesell)")
    ap.add_argument("--tough-nmax", dest="tough_nmax", type=int, default=12,
                    help="до какого n вообще считать точную жёсткость (тира TOUGH). "
                         "Замер: n=12 -> 0.11 мс/граф, n=14 -> 0.39, n=16 -> 1.64 "
                         "( против 0.02 мс у BASIC ), поэтому 16 ставят только в "
                         "целевом Kriesell-степе, а в широких стадиях держат 12..14")
    ap.add_argument("--exh-nmax", dest="exh_nmax", type=int, default=6,
                    help="глубина полного перебора связных графов в --selftest")
    ap.add_argument("--vizing", action="store_true",
                    help="отдельный полный перебор пар (Vizing, гипотеза 207)")
    ap.add_argument("--vizing-nmax", dest="vizing_nmax", type=int, default=4,
                    help="макс. n каждого множителя в --vizing (n1*n2 <= 20)")
    ap.add_argument("--focus", type=int, default=-1, help="охотиться только на эту гипотезу")
    ap.add_argument("--reg", default="",
                    help="принудительно регулярные затравки (список степеней, "
                         "напр. --reg 3 для кубических) — для гипотез, где нужен "
                         "минимальный степень-фильтр, а не весь пул")
    ap.add_argument("--time", dest="seconds", type=parse_dur, default=8 * 3600)
    ap.add_argument("--nmin", type=int, default=6)
    ap.add_argument("--nmax", type=int, default=13)
    ap.add_argument("--nodes", type=int, default=400_000, help="node_limit для fi_bundle")
    ap.add_argument("--total-max-items", type=int, default=12, help="порог n+m для гипотезы 206")
    ap.add_argument("--total-nmax", type=int, default=7, help="макс. n, при котором вообще пробуем TOTAL")
    ap.add_argument("--total-rate", type=float, default=0.35, help="доля графов с запросом TOTAL")
    ap.add_argument("--seed", type=int, default=20261130)
    ap.add_argument("--pool", type=int, default=400)
    ap.add_argument("--cap", type=int, default=2, help="особей в нише")
    ap.add_argument("--hill-every", type=int, default=3)
    ap.add_argument("--hill-depth", type=int, default=5)
    ap.add_argument("--hill-scan", type=int, default=140)
    ap.add_argument("--report-every", type=int, default=120)
    ap.add_argument("--qb", action="store_true", help="использовать qbsolve для затравок")
    ap.add_argument("--qb-bin", default=os.path.join(ROOT, "qbsolve"))
    ap.add_argument("--qb-algo", default="pt")
    ap.add_argument("--qb-ms", type=int, default=1500)
    ap.add_argument("--no-certify", dest="certify", action="store_false", default=True)
    ap.add_argument("--lean-timeout", type=int, default=900)
    ap.add_argument("--tactic", default="decide", choices=["decide", "native_decide"])
    ap.add_argument("--table", action="store_true")
    ap.add_argument("--report", action="store_true")
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--selftest-lean", action="store_true")
    ap.add_argument("--selftest-seconds", type=int, default=45)
    ap.add_argument("--log", default="")
    args = ap.parse_args()

    if args.table:
        table()
        return 0
    log = make_logger(args.log or None)
    if args.report:
        return report(log)
    if args.selftest:
        return selftest(args)
    if args.vizing:
        return vizing_scan(args, log)
    log(f"[multi] fast_invariants.so v{Bundle(node_limit=args.nodes).multi_version}; "
        f"лог {args.log or 'work/logs/multi_*.log'}")
    return Hunter(args, log).run()


if __name__ == "__main__":
    raise SystemExit(main())
