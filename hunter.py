#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
hunter.py — автономный охотник за контрпримерами к тестовой гипотезе из истории Graffiti.

    Гипотеза:     для любого связного графа G  gamma(G) <= rad(G)
    Контрпример:  связный граф G с gamma(G) > rad(G)

Связка инструментов (только стандартная библиотека Python — без numpy и внешних пакетов):

  1. qbsolve (/home/c2412/projects/qbsolve-mcp/qbsolve --json): нативный QUBO-вход
     {"qubo": [[u, v, w], ...]} над x_i in {0,1}, энергия минимизируется; по умолчанию
     algo="tabu", budget_ms=1000. Из каждого прогона берётся не только best_x, но и
     top_k альтернативных состояний — это дешёвые дополнительные кандидаты.
  2. Точные инварианты графа в Python (битовые маски, без эвристик): связность,
     эксцентриситеты, rad, diam, gamma (перебор объединений замкнутых окрестностей по
     мощности), 2-упаковка, явное доминирующее множество. QUBO кодирует только ДОСТАТОЧНЫЕ
     условия контрпримера, поэтому арбитр — точная проверка, а не значение энергии.
  3. Lean 4: генерация LeanLab/Counterexample.lean с матрицей смежности, доказательства
     через `decide` (связность, rad, gamma, нарушение неравенства — без `sorry`), сборка
     `CC=clang lake build` и разбор выведенных аксиом.

Режимы QUBO (все члены квадратичные; для нелинейных условий — вспомогательные переменные)

  pack   Конструкция, а не угадывание. Центр — вершина 0, 2-упаковка — вершины 1..k
         (без потери общности: свойство инвариантно относительно переименования вершин,
         это просто сломаанная симметрия). Жёсткие ограничения:
           (а) для каждой вершины v есть свидетель пути 0-v длины 1 или 2  => ecc(0) <= 2;
           (б) упаковочные вершины попарно на расстоянии >= 3 (нет ребра и нет общего
               соседа) => шары радиуса 1 вокруг них дизъюнктны => gamma >= k,
               и универсальной вершины нет => rad >= 2.
         При k = 3: gamma >= 3 > 2 = rad — контрпример следует из самой конфигурации.
  cubic  (deg_v - Delta)^2 по всем вершинам + то же условие rad <= 2. Тогда
         gamma >= ceil(n/(Delta+1)) (классическая оценка через максимальную степень),
         и при Delta = 3, n >= 10 это уже 3 при rad = 2. Здесь контрпример находится
         внутри множества допустимых графов, а gamma считается точно (так находится
         и граф Петерсена на n = 10).
  radius Только rad <= 2 и минимум рёбер: широкий класс, всё решает точная проверка.

Plus `local` — чистый Python-подъём по (gamma - rad) со случайными перезапусками:
страховка, если qbsolve недоступен, и независимое подтверждение результата.

Примеры:
    python3 hunter.py                                  # n = 10..14, pack+cubic + Lean
    python3 hunter.py --n 10 --mode cubic --rounds 6
    python3 hunter.py --algo pt --budget-ms 1500 --no-lean
    python3 hunter.py --local-only
"""

from __future__ import annotations

import argparse
import json
import os
import random
import re
import subprocess
import sys
import time
from itertools import combinations

HERE = os.path.dirname(os.path.abspath(__file__))
WORK = os.path.join(HERE, "work")
LEAN_DIR = os.path.join(HERE, "LeanLab")
LEAN_FILE = os.path.join(LEAN_DIR, "Counterexample.lean")
LEAN_ROOT = os.path.join(HERE, "LeanLab.lean")
QBSOLVE_DEFAULT = "/home/c2412/projects/qbsolve-mcp/qbsolve"
ELAN_BIN = os.path.expanduser("~/.elan/bin")   # только читаем: добавляем в PATH


# --------------------------------------------------------------------------- граф

class Graph:
    """Простой граф на n вершинах; смежность — список битовых масок строк."""

    __slots__ = ("n", "adj", "closed")

    def __init__(self, n: int, adj: list[int]):
        self.n = n
        self.adj = adj
        self.closed = [adj[i] | (1 << i) for i in range(n)]

    @classmethod
    def from_edges(cls, n: int, edges) -> "Graph":
        adj = [0] * n
        for u, v in edges:
            adj[u] |= 1 << v
            adj[v] |= 1 << u
        return cls(n, adj)

    @classmethod
    def from_edge_bits(cls, n: int, bits, order) -> "Graph":
        """bits — значения бинарных переменных рёбер в порядке пар списка `order`."""
        adj = [0] * n
        for (u, v), b in zip(order, bits):
            if b:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
        return cls(n, adj)

    # --- примитивы ----------------------------------------------------------

    @staticmethod
    def bits_of(mask: int):
        while mask:
            lsb = mask & -mask
            yield lsb.bit_length() - 1
            mask ^= lsb

    def union_adj(self, mask: int) -> int:
        out = 0
        for i in self.bits_of(mask):
            out |= self.adj[i]
        return out

    def edges(self):
        return [(u, v) for u in range(self.n) for v in range(u + 1, self.n)
                if (self.adj[u] >> v) & 1]

    def m(self) -> int:
        return sum(bin(a).count("1") for a in self.adj) // 2

    def degrees(self):
        return [bin(a).count("1") for a in self.adj]

    def is_simple(self) -> bool:
        """Проверка на всякий случай: симметричная матрица без петель."""
        return all(not (a >> i) & 1 for i, a in enumerate(self.adj))

    # --- слои BFS -----------------------------------------------------------

    def balls(self, src: int):
        """Последовательность множеств «расстояние <= d» (маски), d = 0,1,2,..."""
        full = (1 << self.n) - 1
        seq = [1 << src]
        while seq[-1] != full and len(seq) <= self.n + 1:
            prev = seq[-1]
            nxt = prev | (self.union_adj(prev) & ~prev)
            if nxt == prev:
                break
            seq.append(nxt)
        return seq

    def ecc(self, src: int):
        """(эксцентриситет, покрыта ли каждая вершина). При недостижимости ecc = n+1."""
        full = (1 << self.n) - 1
        seq = self.balls(src)
        if seq[-1] != full:
            return self.n + 1, False
        return len(seq) - 1, True

    def is_connected(self) -> bool:
        return self.ecc(0)[1]

    # --- точные инварианты --------------------------------------------------

    def domination_number(self, upto: int | None = None):
        """Точный gamma: минимальное k, при котором объединение k замкнутых окрестностей
        покрывает граф. Состояния дедуплицируются по маске — перебор по мощности, не 2^n."""
        full = (1 << self.n) - 1
        if full == 0:
            return 0
        reach = {0}
        kmax = self.n if upto is None else min(self.n, upto)
        for k in range(1, kmax + 1):
            nxt: set[int] = set()
            for m in reach:
                for i in range(self.n):
                    nm = m | self.closed[i]
                    if nm == full:
                        return k
                    nxt.add(nm)
            if not nxt:
                return None
            reach = nxt
        return None

    def dominating_set(self, k: int):
        full = (1 << self.n) - 1
        for combo in combinations(range(self.n), k):
            m = 0
            for i in combo:
                m |= self.closed[i]
            if m == full:
                return list(combo)
        return None

    def packing(self, k: int):
        """2-упаковка мощности k: попарные расстояния >= 3 => gamma >= k."""
        for combo in combinations(range(self.n), k):
            ok = True
            for a, b in combinations(combo, 2):
                if (self.adj[a] >> b) & 1 or (self.adj[a] & self.adj[b]):
                    ok = False
                    break
            if ok:
                return list(combo)
        return None

    def distances(self):
        """Матрица расстояний (n+1 = недостижимо)."""
        d = [[self.n + 1] * self.n for _ in range(self.n)]
        for s in range(self.n):
            seq = self.balls(s)
            for layer, mask in enumerate(seq):
                for v in self.bits_of(mask):
                    if d[s][v] > layer:
                        d[s][v] = layer
        return d

    def matrix_rows(self):
        return [[(self.adj[u] >> v) & 1 for v in range(self.n)] for u in range(self.n)]

    def fingerprint(self) -> str:
        """Дешёвый (не канонический!) отпечаток для дедупликации кандидатов:
        n, m, степени, профиль BFS-слоёв, профиль степеней рёбер, треугольники."""
        deg = tuple(sorted(self.degrees(), reverse=True))
        prof = sorted(tuple(bin(x).count("1") for x in self.balls(s)) for s in range(self.n))
        eprof = tuple(sorted((self.degrees()[u], self.degrees()[v]) for u, v in
                             self.edges()))
        tri = sum(bin(self.adj[u] & self.adj[v]).count("1")
                  for u, v in self.edges()) // 3
        return json.dumps([self.n, self.m(), deg, prof, eprof, tri])


def evaluate(g: Graph) -> dict:
    """Полный точный набор инвариантов — единственный арбитр корректности."""
    ecc = []
    conn = True
    for s in range(g.n):
        e, cov = g.ecc(s)
        ecc.append(e)
        conn = conn and cov
    rad, diam = min(ecc), max(ecc)
    gamma = g.domination_number()
    deg = g.degrees()
    delta = max(deg) if deg else 0
    inv = {
        "n": g.n,
        "edges": g.m(),
        "degrees": sorted(deg, reverse=True),
        "Delta": delta,
        "min_degree": min(deg) if deg else 0,
        "connected": bool(conn),
        "ecc": ecc,
        "rad": rad,
        "diam": diam,
        "gamma": gamma,
        "gamma_bound_degree": -(-g.n // (delta + 1)) if delta else g.n,
        "packing3": g.packing(3),
        "is_counterexample": bool(conn and gamma is not None and gamma > rad),
    }
    inv["dominating_set"] = g.dominating_set(gamma) if gamma else None
    return inv


# --------------------------------------------------------------------------- QUBO

class Qubo:
    """Накопитель квадратичной бинарной формы E(x) = Σ w_ij x_i x_j + Σ w_i x_i + C."""

    def __init__(self):
        self.lin: dict[int, float] = {}
        self.quad: dict[tuple[int, int], float] = {}
        self.const = 0.0

    def add_lin(self, i: int, w: float):
        self.lin[i] = self.lin.get(i, 0.0) + w

    def add_quad(self, i: int, j: int, w: float):
        if i == j:
            self.add_lin(i, w)
            return
        self.quad[(i, j) if i < j else (j, i)] = \
            self.quad.get((i, j) if i < j else (j, i), 0.0) + w

    def penalty_exactly_one(self, vs: list[int], w: float):
        """w*(Σvs - 1)^2 = -Σvs + 2Σ_{i<j}vivj + 1: ноль iff ровно одна переменная = 1."""
        for v in vs:
            self.add_lin(v, -w)
        for a, b in combinations(vs, 2):
            self.add_quad(a, b, 2 * w)
        self.const += w

    def penalty_leq(self, p: int, q: int, w: float):
        """w * p * (1 - q): ноль iff p <= q (обе бинарные)."""
        self.add_lin(p, w)
        self.add_quad(p, q, -w)

    def penalty_square(self, vs: list[int], target: int, w: float):
        """w*(Σvs - target)^2: ноль iff сумма равна target."""
        for v in vs:
            self.add_lin(v, w * (1 - 2 * target))
        for a, b in combinations(vs, 2):
            self.add_quad(a, b, 2 * w)
        self.const += w * target * target

    def terms(self) -> list[list]:
        out = [[i, i, r] for i, r in sorted(self.lin.items()) if abs(r) > 1e-9]
        out += [[i, j, r] for (i, j), r in sorted(self.quad.items()) if abs(r) > 1e-9]
        return out

    def energy(self, x: list[int]) -> float:
        e = self.const
        for i, w in self.lin.items():
            e += w * x[i]
        for (i, j), w in self.quad.items():
            e += w * x[i] * x[j]
        return e


class Layout:
    """Переменные: сначала рёбра (i<j), затем вспомогательные свидетели."""

    def __init__(self, n: int):
        self.n = n
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        self.edge = {p: k for k, p in enumerate(pairs)}
        self.edge_order = pairs
        self.nedge = len(pairs)
        self.aux: dict[tuple, int] = {}
        self._next = self.nedge

    def var(self, tag: tuple) -> int:
        if tag not in self.aux:
            self.aux[tag] = self._next
            self._next += 1
        return self.aux[tag]

    def ex(self, u: int, v: int) -> int:
        return self.edge[(min(u, v), max(u, v))]

    @property
    def nvars(self) -> int:
        return self._next


def terms_radius_le_2(q: Qubo, lay: Layout, w: float, center: int = 0):
    """Сертификат ecc(center) <= 2 (ровно квадратичный).

    Для каждой v != center ровно один свидетель:
      p0[v]  — прямое ребро center-v (подразумевает x[center,v] = 1);
      p[v,u] — путь center-u-v длины 2 (подразумевает x[center,u] = x[u,v] = 1).
    Ограничения «свидетель => ребро есть» + «ровно один свидетель» дают точный
    сертификат расстояния <= 2 без линеаризации OR-по-всем-соседям.
    """
    n = lay.n
    for v in range(n):
        if v == center:
            continue
        p0 = lay.var(("p0", v))
        ps = [lay.var(("p", v, u)) for u in range(n) if u not in (center, v)]
        q.penalty_exactly_one([p0] + ps, w)
        q.penalty_leq(p0, lay.ex(center, v), w)
        for u in range(n):
            if u in (center, v):
                continue
            pvu = lay.var(("p", v, u))
            q.penalty_leq(pvu, lay.ex(u, v), w)
            q.penalty_leq(pvu, lay.ex(center, u), w)


def terms_packing(q: Qubo, lay: Layout, w: float, packing):
    """Вершины `packing` попарно на расстоянии >= 3.
    (а) запрет ребра между парой — линейный штраф;
    (б) запрет общего соседа — квадратичный штраф x[a,t]*x[b,t]."""
    n = lay.n
    for a, b in combinations(packing, 2):
        q.add_lin(lay.ex(a, b), w)
        for t in range(n):
            if t in (a, b):
                continue
            q.add_quad(lay.ex(a, t), lay.ex(b, t), w)


def terms_degree(q: Qubo, lay: Layout, w: float, target: int):
    """Точная target-регулярность: (deg_v - target)^2 по каждой вершине."""
    for v in range(lay.n):
        row = [lay.ex(v, u) for u in range(lay.n) if u != v]
        q.penalty_square(row, target, w)


def terms_edge_bias(q: Qubo, lay: Layout, w: float, rng: random.Random | None = None,
                    uniform: bool = True):
    """Предпочтение рёбер: uniform=True — все ребра одинаково (режим «меньше рёбер»),
    иначе случайный пейзажный шум, чтобы раунды не сходились в один и тот же граф."""
    for k in range(lay.nedge):
        a = w if uniform else rng.uniform(-w, w)
        if a:
            q.add_lin(k, a)


MODES = ("pack", "cubic", "radius")


def build_problem(mode: str, n: int, rng: random.Random,
                  args) -> tuple[Layout, Qubo, Qubo, dict]:
    """Возвращает (раскладку, полную форму, ТОЛЬКО жёсткие ограничения, инфо).

    Отдельная форма для ограничений нужна, чтобы честный признак «QUBO выполнен»
    был E_hard == 0: предпочтения (реже рёбра / пейзажный шум) имеют свой знак и
    в сумме с ограничениями маскируют нарушение.
    """
    lay, info = Layout(n), {"mode": mode, "center": 0}
    hard = Qubo()
    wh = args.hard
    if mode == "pack":
        packing = list(range(1, 1 + args.packing_k))
        terms_radius_le_2(hard, lay, wh, 0)
        terms_packing(hard, lay, wh, packing)
        info["packing"] = packing
    elif mode == "cubic":
        terms_radius_le_2(hard, lay, wh, 0)
        terms_degree(hard, lay, args.reg_w, args.delta)
        info["delta"] = args.delta
    elif mode == "radius":
        terms_radius_le_2(hard, lay, wh, 0)
    else:
        raise ValueError(mode)
    q = Qubo()
    q.lin, q.quad, q.const = dict(hard.lin), dict(hard.quad), hard.const
    if args.sparse:
        terms_edge_bias(q, lay, args.sparse, uniform=True)
    if args.bias:
        terms_edge_bias(q, lay, args.bias, rng=rng, uniform=False)
    return lay, q, hard, info


# --------------------------------------------------------------------------- qbsolve

def qbsolve_run(binary: str, nvars: int, terms, *, algo: str, budget_ms: int, seed: int,
                top_k: int, replicas: int, name: str) -> dict:
    """Один прогон `qbsolve --json` (stdin/stdout; файлов в песочнице не создаём)."""
    payload = {
        "n": nvars,
        "qubo": [[int(u), int(v), float(w)] for u, v, w in terms],
        "algo": algo,
        "budget_ms": budget_ms,
        "top_k": top_k,
        "replicas": replicas,
        "seed": seed,
        "name": name,
    }
    proc = subprocess.run([binary, "--json"], input=json.dumps(payload).encode(),
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, cwd=WORK,
                          timeout=max(30, budget_ms // 150 + 60))
    if not proc.stdout:
        raise RuntimeError(f"qbsolve rc={proc.returncode}: {proc.stderr.decode()[:200]}")
    res = json.loads(proc.stdout.decode())
    if not res.get("ok", False):
        raise RuntimeError(f"qbsolve error: {res.get('error')} "
                           f"(offset {res.get('error_offset')})")
    return res


def decode_bits(sol, nvars: int) -> list[int]:
    """Решение qbsolve -> вектор x in {0,1}. Формы: массив 0/1, массив +-1, строка."""
    if isinstance(sol, str):
        s = sol.strip()
        if set(s) <= set("01"):
            return [int(c) for c in s[:nvars]]
        return [0 if c == "+" else 1 for c in s[:nvars]]
    out = []
    for v in sol[:nvars]:
        if v in (0, 1):
            out.append(int(v))
        else:
            out.append(0 if v > 0 else 1)      # спин s = 1 - 2x  =>  x = (1 - s)/2
    return out


# --------------------------------------------------------------------------- Lean

def lean_matrix(rows) -> str:
    return "[\n      " + ",\n      ".join(
        "[" + ", ".join("true" if c else "false" for c in r) + "]" for r in rows) + "]"


def render_lean(g: Graph, inv: dict, meta: dict) -> str:
    """Текст LeanLab/Counterexample.lean: данные + теоремы, доказуемые `decide`."""
    n, rad, gamma = g.n, inv["rad"], inv["gamma"]
    ds = inv["dominating_set"] or []
    pk = inv["packing3"]
    L: list[str] = []
    add = L.append
    add("/-")
    add("  LeanLab/Counterexample.lean — СГЕНЕРИРОВАН hunter.py "
        + time.strftime("%Y-%m-%d %H:%M:%S") + ". Руками не править: перезапишется.")
    add("")
    add("  Тестовая гипотеза из истории Graffiti:")
    add("      «для любого связного графа G  gamma(G) <= rad(G)»")
    add("  Найденный контрпример (gamma(G) > rad(G)):")
    add(f"      n = {n}, |E| = {g.m()}, степенной профиль = {inv['degrees']},")
    add(f"      rad = {rad}, diam = {inv['diam']}, gamma = {gamma}, зазор = +{gamma - rad}.")
    add(f"      Режим поиска: {meta.get('mode')}; прогон: {meta.get('run')}.")
    add(f"      Достаточное условие из QUBO: {meta.get('certificate', '—')}.")
    add("")
    add("  Формальная часть: инварианты определены в LeanLab/Graph.lean (связный BFS-перебор,")
    add("  минимум мощности доминирующего множества), здесь все утверждения — замкнутые")
    add("  выражения, проверяемые `decide` конечным перебором в ядре. Никаких заглушек:")
    add("  список использованных аксиом печатается в конце файла.")
    add("-/")
    add("")
    add("import LeanLab.Graph")
    add("")
    add("set_option maxRecDepth 400000")
    add("")
    add("namespace Counterexample")
    add("open GraphTheory")
    add("")
    add(f"/-- Контрпример: граф на {n} вершинах, матрица смежности (строка i — соседи i). -/")
    add("def G : Graph where")
    add("  rows := " + lean_matrix(g.matrix_rows()))
    add("")
    add("/-! ### Структурные свойства -/")
    add("")
    add("theorem G_card : G.n = " + str(n) + " := by decide")
    add("")
    add("theorem G_simple : G.isSimple = true := by decide")
    add("")
    add("theorem G_connected : G.connected = true := by decide")
    add("")
    add("/-! ### Инварианты и нарушение гипотезы -/")
    add("")
    add(f"theorem G_radius : G.rad = {rad} := by decide")
    add("")
    add(f"theorem G_diameter : G.diam = {inv['diam']} := by decide")
    add("")
    add(f"theorem G_domination : G.gamma = {gamma} := by decide")
    add("")
    add(f"/-- gamma(G) = {gamma} > {rad} = rad(G): гипотеза Graffiti для этого графа ложна. -/")
    add("theorem G_violates : G.gamma > G.rad := by decide")
    add("")
    add("theorem G_hypothesis_false : ¬ (G.gamma ≤ G.rad) := by decide")
    add("")
    add("theorem G_graffiti_flag : G.graffiti = false := by decide")
    add("")
    add("theorem G_is_counterexample : G.isCounterexample = true := by decide")
    add("")
    add("/-! ### Явные свидетели -/")
    add("")
    add(f"/-- Доминирующее множество мощности {gamma}, найденное охотником. -/")
    add(f"def domWitness : List Nat := {json.dumps(ds)}")
    add("")
    add("theorem domWitness_ok : G.dominates domWitness = true := by decide")
    add("")
    add("/-- Нет доминирующего множества мощности " + str(gamma - 1) +
        " — именно это и даёт gamma = " + str(gamma) + ". -/")
    add(f"theorem no_smaller_set : G.hasDominating {gamma - 1} = false := by decide")
    add("")
    if pk:
        add("/-- Сертификат режима pack: 2-упаковка — вершины попарно на расстоянии >= 3")
        add("    (нет ребра и нет общего соседа), откуда gamma >= |packingSet|. -/")
        add(f"def packingSet : List Nat := {json.dumps(pk)}")
        add("")
        add("def packingFar : Bool := allL (fun a => allL (fun b =>")
        add("  a == b || (!G.adj a b && allL (fun c => !(G.adj a c && G.adj b c))")
        add("      G.vertices)) packingSet) packingSet")
        add("")
        add("theorem packing_far : packingFar = true := by decide")
        add("")
    add("#eval \"counterexample: n=" + str(n) + f" m={g.m()} rad={rad} gamma={gamma}\"")
    add("#eval G.showMatrix")
    add("")
    add("/- Аксиомы доказательства: ожидаются только propext / Quot.sound / Classical.choice;")
    add("   появление sorryAx означало бы недоказанное утверждение. -/")
    for t in ("G_connected", "G_radius", "G_domination", "G_violates",
              "G_hypothesis_false", "G_is_counterexample", "no_smaller_set",
              "domWitness_ok"):
        add("#print axioms " + t)
    add("")
    add("end Counterexample")
    return "\n".join(L) + "\n"


def ensure_root_import():
    """LeanLab.lean должен импортировать Graph и Counterexample.

    Дополнительно подхватываем уже существующие модули самопроверки
    (Examples/Minimal/Qubo/Basic), чтобы regeneration не роняла полный
    build из-за отсутствующего импорта.
    """
    need = ["import LeanLab.Graph", "import LeanLab.Counterexample"]
    for opt in ("Basic", "Qubo", "Examples", "Minimal"):
        if os.path.exists(os.path.join(LEAN_DIR, opt + ".lean")):
            need.append("import LeanLab." + opt)
    cur = ""
    if os.path.exists(LEAN_ROOT):
        with open(LEAN_ROOT) as f:
            cur = f.read()
    lines = [l.strip() for l in cur.splitlines() if l.strip()]
    changed = False
    for imp in need:
        if imp not in lines:
            lines.append(imp)
            changed = True
    if changed:
        with open(LEAN_ROOT, "w") as f:
            f.write("\n".join(dict.fromkeys(lines)) + "\n")
    return changed


def lake_run(args: list[str], timeout: int = 1800) -> subprocess.CompletedProcess:
    env = dict(os.environ)
    env["PATH"] = ELAN_BIN + os.pathsep + env.get("PATH", "")
    env["CC"] = "clang"
    env["CXX"] = "clang++"
    return subprocess.run(args, cwd=HERE, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, timeout=timeout)


def lean_code_only(src: str) -> str:
    """Убрать из текста Lean комментарии и строковые литералы.

    Нужно, чтобы самопроверка «нет заглушек» не срабатывала на слове sorry в
    пояснительных комментариях и не пропускала реальный `sorry` в теле теоремы.
    """
    out: list[str] = []
    i, n = 0, len(src)
    depth = 0          # вложенность /- -/ и /-- -/
    in_str = False
    while i < n:
        two = src[i:i + 2]
        if in_str:
            if two == "\\x" or (src[i] == "\\" and i + 1 < n):
                out.append(" ")
                out.append(" ")
                i += 2
                continue
            if src[i] == '"':
                in_str = False
            out.append(" ")
            i += 1
            continue
        if depth:
            if two == "/-":
                depth += 1
                i += 2
                continue
            if two == "-/":
                depth -= 1
                i += 2
                continue
            out.append("\n" if src[i] == "\n" else " ")
            i += 1
            continue
        if two == "/-":
            depth += 1
            i += 2
            continue
        if two == "--":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if src[i] == '"':
            in_str = True
            out.append(" ")
            i += 1
            continue
        out.append(src[i])
        i += 1
    return "".join(out)


def verify_lean(g: Graph, inv: dict, meta: dict, log, timeout: int = 1800) -> dict:
    """Записать Counterexample.lean, собрать `CC=clang lake build`, проверить аксиомы."""
    out: dict = {"ok": False, "stage": "render"}
    src = render_lean(g, inv, meta)
    code = lean_code_only(src)
    bad = [w for w in ("sorry", "admit", "native_decide") if re.search(r"\b" + w + r"\b", code)]
    out["placeholders"] = bad
    if bad:
        out["log"] = "в коде теорем есть заглушка/непроверяемое: " + ", ".join(bad)
        return out
    os.makedirs(LEAN_DIR, exist_ok=True)
    with open(LEAN_FILE, "w") as f:
        f.write(src)
    out["stage"] = "lake build"
    if ensure_root_import():
        log("   LeanLab.lean: добавлены импорты Graph/Counterexample")
    t0 = time.time()
    p = lake_run(["lake", "build"], timeout=timeout)
    out["build_rc"] = p.returncode
    out["build_log"] = p.stdout.decode(errors="replace").strip()
    out["build_seconds"] = round(time.time() - t0, 2)
    if p.returncode != 0:
        return out
    out["stage"] = "lean check"
    p2 = lake_run(["lake", "env", "lean", "LeanLab/Counterexample.lean"], timeout=timeout)
    log2 = p2.stdout.decode(errors="replace")
    out["check_rc"] = p2.returncode
    out["check_log"] = log2.strip()
    out["check_seconds"] = round(time.time() - t0, 2)
    if p2.returncode != 0:
        return out
    for line in log2.splitlines():
        if line.startswith("Counterexample"):
            log("    lean| " + line)
    ax = [l for l in log2.splitlines() if "depends on axioms" in l]
    out["axioms"] = ax
    names = sorted({a.strip(" []") for l in ax for a in l.split(":", 1)[1].split(",")})
    out["axiom_names"] = names
    out["sorry"] = any("sorryAx" in a for a in names)
    out["admit"] = any("admit" in a for a in names)
    expected = len(re.findall(r"^#print axioms ", src, flags=re.M))
    out["axioms_checked"] = expected
    out["ok"] = (not out["sorry"]) and (not out["admit"]) and len(ax) >= expected > 0
    out["stage"] = "done" if out["ok"] else "axioms"
    return out


# --------------------------------------------------------------------------- охота

class Hunt:
    def __init__(self, args, log):
        self.args = args
        self.log = log
        self.rng = random.Random(args.seed)
        self.seen: set[str] = set()
        self.candidates: list[dict] = []      # описания просмотренных кандидатов
        self.found: list[tuple[dict, Graph]] = []
        self.n_checked = 0
        self.feasible = 0                     # прогонов с E_qubo ~ 0

    # --- регистрация графа --------------------------------------------------

    def consider(self, g: Graph, meta: dict, energy: float | None = None):
        self.n_checked += 1
        fp = g.fingerprint()
        if fp in self.seen:
            return None
        self.seen.add(fp)
        inv = evaluate(g)
        desc = {
            "fingerprint": fp,
            "n": g.n,
            "edges": inv["edges"],
            "degrees": inv["degrees"],
            "connected": inv["connected"],
            "rad": inv["rad"],
            "diam": inv["diam"],
            "gamma": inv["gamma"],
            "gap": None if inv["gamma"] is None else inv["gamma"] - inv["rad"],
            "Delta": inv["Delta"],
            "gamma_bound_degree": inv["gamma_bound_degree"],
            "packing3": inv["packing3"],
            "dominating_set": inv["dominating_set"],
            "counterexample": inv["is_counterexample"],
            "qubo_energy": None if energy is None else round(energy, 6),
            "qubo_energy_hard": meta.get("e_hard"),
            "mode": meta.get("mode"),
            "algo": meta.get("algo"),
            "seed": meta.get("seed"),
            "round": meta.get("round"),
            "rank": meta.get("rank"),
        }
        self.candidates.append(desc)
        if inv["is_counterexample"] and not any(d["fingerprint"] == fp
                                                for d, _ in self.found):
            desc["run"] = meta.get("run")
            desc["certificate"] = meta.get("certificate")
            self.found.append((desc, g))
            self.log(f"    ** КОНТРПРИМЕР n={g.n} m={inv['edges']} rad={inv['rad']} "
                     f"diam={inv['diam']} gamma={inv['gamma']} (зазор +{desc['gap']}) "
                     f"[{meta.get('mode')} ранг {meta.get('rank')}]")
        return desc

    # --- QUBO-режимы --------------------------------------------------------

    def certificate_text(self, mode: str, inv: dict) -> str:
        parts = []
        if inv["packing3"]:
            parts.append(f"2-упаковка {inv['packing3']} => gamma >= "
                         f"{self.args.packing_k}")
        if mode == "cubic":
            parts.append(f"Delta = {inv['Delta']} => gamma >= "
                         f"ceil(n/(Delta+1)) = {inv['gamma_bound_degree']}")
        if mode in ("pack", "cubic", "radius"):
            parts.append(f"rad <= 2 (свидетели ecc(0) <= 2), универсальной вершины нет "
                         f"=> rad = {inv['rad']}")
        parts.append(f"точно: gamma = {inv['gamma']}, rad = {inv['rad']}")
        return "; ".join(parts)

    def run_qbsolve(self, mode: str, n: int, rnd: int) -> dict | None:
        a = self.args
        seed = self.rng.randrange(1, 2 ** 62)
        lay, q, hard, pinfo = build_problem(mode, n, self.rng, a)
        terms = q.terms()
        name = f"{mode}-n{n}-r{rnd}"
        try:
            res = qbsolve_run(a.qbsolve, lay.nvars, terms, algo=a.algo,
                              budget_ms=a.budget_ms, seed=seed, top_k=a.top_k,
                              replicas=a.replicas, name=name)
        except Exception as exc:
            self.log(f"    !! {mode} n={n} раунд {rnd}: {exc}")
            return None
        sols: list = []
        if res.get("best_x") is not None:
            sols.append((res["best_x"], res.get("qubo_energy"), 0))
        for s in res.get("solutions", []) or []:
            sols.append((s.get("solution"), s.get("qubo_energy"), s.get("rank", 0)))
        n_feas = n_ce = 0
        for sol, en, rank in sols:
            if sol is None:
                continue
            x = decode_bits(sol, lay.nvars)
            e, eh = q.energy(x), hard.energy(x)
            if abs(eh) < 1e-6:
                n_feas += 1
            g = Graph.from_edge_bits(n, x[:lay.nedge], lay.edge_order)
            inv_now = evaluate(g)
            if inv_now["connected"] and inv_now["rad"] <= 2:
                n_ce += 1
            meta = dict(pinfo)
            meta.update({"algo": a.algo, "seed": seed, "round": rnd, "rank": rank,
                         "run": f"{mode} n={n} round={rnd} rank={rank} "
                                f"E_hard={eh:.3f} E={e:.3f} seed={seed} "
                                f"vars={lay.nvars} terms={len(terms)} "
                                f"runtime={res.get('runtime_ms')}ms",
                         "certificate": self.certificate_text(mode, inv_now),
                         "e_hard": eh})
            self.consider(g, meta, e)
        self.feasible += n_feas
        self.log(f"    - {mode} n={n} раунд {rnd}: vars={lay.nvars} terms={len(terms)} "
                 f"E_hard=0 у {n_feas}/{len(sols)} решений, rad<=2 и связен у {n_ce}, "
                 f"qbsolve E_qubo={res.get('qubo_energy')} "
                 f"({res.get('runtime_ms')}ms), лучший зазор {self.best_gap(n, mode)}")
        return res

    def best_gap(self, n: int | None = None, mode: str | None = None):
        vals = [d["gap"] for d in self.candidates
                if d["gap"] is not None and (n is None or d["n"] == n)
                and (mode is None or d["mode"] == mode)]
        return max(vals) if vals else None

    def hunt_qbsolve(self):
        a = self.args
        if not os.path.exists(a.qbsolve):
            self.log(f"  qbsolve не найден: {a.qbsolve}")
            return False
        modes = [m for m in a.modes if m in MODES]
        for n in a.ns:
            for mode in modes:
                for rnd in range(1, a.rounds + 1):
                    self.run_qbsolve(mode, n, rnd)
                    if a.stop_first and any(d["n"] == n and d["mode"] == mode
                                            for d, _ in self.found):
                        self.log(f"    stop_first: достаточно {mode} n={n}")
                        break
                if a.stop_first and any(d["n"] == n for d, _ in self.found):
                    break
            if a.stop_first and self.found and a.once:
                self.log("    once: контрпример получен, переходим к Lean")
                return True
        return True

    # --- чистый Python (страховка/подтверждение) ----------------------------

    def hunt_local(self):
        a = self.args
        for n in a.ns:
            rng = random.Random(a.seed + 7919 * n)
            got = any(d["n"] == n for d, _ in self.found)
            if got:
                continue
            best_desc = None
            for attempt in range(a.local_restarts):
                adj = [0] * n
                p = rng.uniform(0.12, 0.40)
                for u in range(n):
                    for v in range(u + 1, n):
                        if rng.random() < p:
                            adj[u] |= 1 << v
                            adj[v] |= 1 << u
                g = Graph(n, adj)
                if not g.is_connected():
                    continue
                inv = evaluate(g)
                score = (inv["gamma"] or 0) - inv["rad"]
                # подъём: одна замена ребра, максимум по ga
                for _ in range(a.local_steps):
                    cands = []
                    for u in range(n):
                        for v in range(u + 1, n):
                            bu, bv = 1 << v, 1 << u
                            has = (g.adj[u] >> v) & 1
                            na = list(g.adj)
                            if has:
                                na[u] ^= bu
                                na[v] ^= bv
                            else:
                                na[u] |= bu
                                na[v] |= bv
                            h = Graph(n, na)
                            if not h.is_connected():
                                continue
                            hi = evaluate(h)
                            cands.append(((hi["gamma"] or 0) - hi["rad"], h))
                    if not cands:
                        break
                    cands.sort(key=lambda t: -t[0])
                    if cands[0][0] > score:
                        score, g = cands[0]
                        inv = evaluate(g)
                    else:
                        break
                meta = {"mode": "local", "algo": "python", "seed": a.seed,
                        "round": attempt + 1, "rank": 0,
                        "run": f"local restart={attempt + 1} score={score}",
                        "certificate": "чистый Python-поиск (без qbsolve)"}
                desc = self.consider(g, meta)
                if desc and desc["counterexample"]:
                    best_desc = desc
                    break
            if best_desc is None:
                self.log(f"    local n={n}: контрпримера нет за {a.local_restarts} "
                         f"перезапусков (лучший зазор {self.best_gap(n)})")


# --------------------------------------------------------------------------- main

def parse_ns(spec: str) -> list[int]:
    if "-" in spec and "," not in spec:
        a, b = spec.split("-")
        return list(range(int(a), int(b) + 1))
    return [int(s) for s in spec.replace(" ", "").split(",") if s]


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(
        description="Автономный охотник за контрпримерами gamma(G) > rad(G) "
                    "(qbsolve + точные инварианты + Lean 4)")
    ap.add_argument("--n", default="10-14", help="значения n: '10', '10-14', '10,12'")
    ap.add_argument("--mode", default="pack,cubic", help="pack,cubic,radius или all")
    ap.add_argument("--rounds", type=int, default=3, help="прогонов qbsolve на (n, режим)")
    ap.add_argument("--budget-ms", type=int, default=1000, help="budget_ms для qbsolve")
    ap.add_argument("--algo", default="tabu", choices=["tabu", "pt", "sa", "sb"])
    ap.add_argument("--replicas", type=int, default=4)
    ap.add_argument("--top-k", type=int, default=12, help="решений за прогон (макс. 64)")
    ap.add_argument("--seed", type=int, default=20261129)
    ap.add_argument("--hard", type=float, default=10.0, help="вес жёстких ограничений")
    ap.add_argument("--reg-w", type=float, default=0.5, help="вес степенного штрафа")
    ap.add_argument("--delta", type=int, default=3, help="целевая степень в cubic")
    ap.add_argument("--packing-k", type=int, default=3, help="размер 2-упаковки в pack")
    ap.add_argument("--sparse", type=float, default=0.3,
                    help="штраф за ребро: предпочитать разреженные графы")
    ap.add_argument("--bias", type=float, default=0.15, help="амплитуда пейзажного шума")
    ap.add_argument("--qbsolve", default=QBSOLVE_DEFAULT)
    ap.add_argument("--stop-first", action="store_true", default=True,
                    help="на каждом n остановиться после первого контрпримера")
    ap.add_argument("--no-stop-first", dest="stop_first", action="store_false")
    ap.add_argument("--once", action="store_true", default=True,
                    help="первый контрпример — и в Lean (иначе обойти все n)")
    ap.add_argument("--all-n", dest="once", action="store_false",
                    help="обойти все n и выбрать минимальный контрпример")
    ap.add_argument("--local-fallback", action="store_true", default=True,
                    help="догнать чистым Python, если qbsolve ничего не дал")
    ap.add_argument("--no-local-fallback", dest="local_fallback", action="store_false")
    ap.add_argument("--local-only", action="store_true")
    ap.add_argument("--local-restarts", type=int, default=25)
    ap.add_argument("--local-steps", type=int, default=6)
    ap.add_argument("--lean", action="store_true", default=True)
    ap.add_argument("--no-lean", dest="lean", action="store_false")
    ap.add_argument("--verify-all", action="store_true",
                    help="формально проверить в Lean каждый найденный контрпример "
                         "(на диске остаётся минимальный по n)")
    ap.add_argument("--lean-timeout", type=int, default=1800)
    ap.add_argument("--report", default=os.path.join(WORK, "hunt_report.json"))
    args = ap.parse_args(argv)

    args.ns = parse_ns(args.n)
    args.modes = (list(MODES) if args.mode == "all"
                  else [m for m in args.mode.replace(" ", "").split(",") if m])
    os.makedirs(WORK, exist_ok=True)
    os.makedirs(LEAN_DIR, exist_ok=True)

    def log(msg):
        print(msg, flush=True)

    log("hunter.py — охота на контрпример к «gamma(G) <= rad(G) для связного G»")
    log(f"  n = {args.ns} | режимы {args.modes} | algo={args.algo} "
        f"budget_ms={args.budget_ms} rounds={args.rounds} top_k={args.top_k}")
    log(f"  qbsolve: {args.qbsolve} ({'есть' if os.path.exists(args.qbsolve) else 'НЕТ'})")

    h = Hunt(args, log)
    t0 = time.time()
    if not args.local_only:
        ok = h.hunt_qbsolve()
        if not ok and not h.found:
            log("  QUBO-фаза не дала результата")
    if (args.local_only or not h.found) and args.local_fallback:
        log("  локальный Python-поиск (fallback):")
        h.hunt_local()

    log(f"\n  просмотрено графов: {h.n_checked} | уникальных кандидатов: {len(h.candidates)} "
        f"| с E_qubo = 0: {h.feasible} | контрпримеров: {len(h.found)} "
        f"| поиск: {time.time() - t0:.1f}s")

    lean_out = {"ok": None, "stage": "skipped"}
    best_desc = None
    if not h.found:
        log("\n  Контрпример не найден — Lean-доказательство не генерируется.")
    else:
        h.found.sort(key=lambda t: (t[0]["n"], t[0]["edges"], t[0]["rad"]))
        best_desc, g_best = h.found[0]
        log("\n  Лучшие контрпримеры:")
        for d, g in h.found[:8]:
            log(f"    n={d['n']:2d} m={d['edges']:3d} rad={d['rad']} diam={d['diam']} "
                f"gamma={d['gamma']} зазор +{d['gap']} [{d['mode']}] {d['run']}")
        inv = evaluate(g_best)
        if args.lean:
            log("\n  Формальное подтверждение (CC=clang lake build):")
            todo = list(reversed(h.found)) if args.verify_all else [(best_desc, g_best)]
            for d, g in todo:
                tag = f"n={d['n']} m={d['edges']} gamma={d['gamma']} rad={d['rad']}"
                lo = verify_lean(g, evaluate(g), d, log, args.lean_timeout)
                d["lean"] = lo
                log(f"    [{tag}] build rc={lo.get('build_rc')} "
                    f"({lo.get('build_seconds')}s), check rc={lo.get('check_rc')} "
                    f"({lo.get('check_seconds')}s), ok={lo['ok']}, "
                    f"заглушки={lo.get('placeholders')}, "
                    f"аксиомы={lo.get('axiom_names')}")
                if not lo["ok"]:
                    log("      ЛОГ ОШИБКИ:\n" + (lo.get("build_log")
                                                 or lo.get("check_log")
                                                 or lo.get("log") or "")[:4000])
            lean_out = best_desc.get("lean") or lean_out
            if lean_out.get("ok"):
                th = [w.split("'")[1] for w in lean_out.get("axioms", []) if "'" in w]
                log(f"    итоговый файл: {LEAN_FILE}")
                log(f"    доказанные теоремы ({len(th)}): {', '.join(th)}")
        best_desc["matrix"] = g_best.matrix_rows()
        best_desc["invariants"] = {k: v for k, v in inv.items() if k != "ecc"}
        best_desc["lean"] = lean_out

    report = {
        "hypothesis": "для любого связного графа G: gamma(G) <= rad(G)",
        "verdict": ("Контрпример найден и формально доказан в Lean 4 (без sorry)"
                    if lean_out.get("ok") else
                    ("Контрпример не найден" if not h.found else
                     "Контрпример найден, Lean-подтверждение не удалось: "
                     + str(lean_out.get("stage")))),
        "best": best_desc,
        "lean_verified": [
            {"n": d["n"], "edges": d["edges"], "rad": d["rad"], "gamma": d["gamma"],
             "ok": (d.get("lean") or {}).get("ok"),
             "axioms": (d.get("lean") or {}).get("axiom_names"),
             "seconds": (d.get("lean") or {}).get("check_seconds")}
            for d, _ in h.found if d.get("lean")],
        "counterexamples": [{k: v for k, v in d.items() if k != "fingerprint"}
                            for d, _ in h.found],
        "candidates_viewed": len(h.candidates),
        "best_gap_by_n": {str(n): h.best_gap(n) for n in args.ns},
        "search_seconds": round(time.time() - t0, 1),
        "params": {k: v for k, v in vars(args).items()
                   if k not in ("ns", "modes")},
        "lean_file": LEAN_FILE if lean_out.get("ok") else None,
    }
    with open(args.report, "w") as f:
        json.dump(report, f, ensure_ascii=False, indent=1, default=str)
    log(f"  отчёт: {args.report}")
    return 0 if (not args.lean or lean_out.get("ok")) else 2


if __name__ == "__main__":
    sys.exit(main())
