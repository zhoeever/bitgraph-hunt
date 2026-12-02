#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
hunt_wow40.py — автономный ночной охотник за контрпримером к WOWII Conjecture 40.

Цель (google-deepmind/formal-conjectures, WrittenOnTheWallII/GraphConjecture40.lean,
`@[category research open, AMS 5]`, полный перебор остановки на n = 11):

    для связного нетривиального G   ceil((p(G) + b(G) + 1) / 2) <= f(G)

    f(G) — размер наибольшего индуцированного ЛЕСА,
    b(G) — размер наибольшего индуцированного ДВОУДОЛЬНОГО подграфа,
    p(G) — число покрытия путями: минимум вершинно-непересекающихся путей,
           покрывающих V (пути — Walk.IsPath, т.е. без повторов вершин, но НЕ
           обязательно индуцированные; это важно и учтено в калькуляторах).

Контрпример: связный G, n >= 12,  p(G) + b(G) + 1 > 2 * f(G)
(для целых значений это в точности ceil((p+b+1)/2) > f).

Связка (только stdlib Python + qbsolve --json + Lean 4, без обращений к LLM):

  1. ТОЧНЫЕ калькуляторы на битовых масках:
       f = n - tau, tau = минимум feedback vertex set — ветвление по 2-ядру, memo;
       b = n - tau_odd, tau_odd = минимум odd cycle transversal — ветвление по
         вершинам нечётной компоненты (любое OCT обязано её коснуться), memo;
       p = IDA: перебор простых путей через голову множества + memo по (mask, k),
         нижняя оценка p >= c(G-S) - |S|, верхняя — жадное покрытие.
     Если точный поиск не уложился в бюджет, результат помечается exact=False и
     контрпримером НЕ считается (энергия/эвристика арбитром не является).
  2. qbsolve (tabu / pt) — генератор структурных ПРЕДЛОЖЕНИЙ: шаблон (part, side)
     + квадратичное управление степенями. Арбитр — точный Python.
  3. Локальные мутации (добавить/удалить/switch ребро) с починкой связности.
  4. Lean 4: LeanLab/Wow40.lean (инварианты на структурной fuel-рекурсии) +
     генерируемые Wow40Checks.lean (пересчёт f,b,p в ядре для n<=8) и
     Wow40Counterexample.lean (нарушение через decide, без sorry);
     сборка CC=clang lake build и разбор выведенных аксиом.

Запуски:

    python3 hunt_wow40.py --selftest --lean-check 6   # проверка точности
    python3 hunt_wow40.py --time 30 --n 12-16         # контрольный прогон
    python3 hunt_wow40.py --time 28800 --n 12-16 --lean-check 6   # ночь
"""

from __future__ import annotations

import argparse
import ctypes
import hashlib
import json
import os
import random
import subprocess
import sys
import time
from collections import deque

HERE = os.path.dirname(os.path.abspath(__file__))
WORK = os.path.join(HERE, "work")
RESEARCH = os.path.join(WORK, "research")
LEAN_DIR = os.path.join(HERE, "LeanLab")
LEAN_ROOT = os.path.join(HERE, "LeanLab.lean")
QBSOLVE_DEFAULT = "/home/c2412/projects/qbsolve-mcp/qbsolve"
ELAN_BIN = os.path.expanduser("~/.elan/bin")


# ============================================================ базовые хелперы


def full_mask(n: int) -> int:
    return (1 << n) - 1


def bits_of(mask: int):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def lsb(mask: int) -> int:
    return (mask & -mask).bit_length() - 1


def pc(mask: int) -> int:
    return mask.bit_count()


class Budget(Exception):
    """Точный поиск не уложился в бюджет: результат не объявляем точным."""


# ============================================================ C-ядро (ctypes)
#
# Точные f, b, p вынесены в чистый C11 (work/fast_invariants.c): битовые маски
# uint32_t + Branch-and-Bound по убыванию степеней. В C-ядре НЕТ искусственного
# таймаута, который раньше ставил заглушку f=0: узловой лимит передаётся 0
# («без лимита»), а внутренний soft-cap не обрезает поиск, а переключает его на
# независимый полный DP — ответ всегда точный. Отсюда inexact = 0 при n <= fi_max_n.
# Если .so собран не был, молча возвращаемся на Python-калькуляторы (там бюджет
# остаётся, и такие оценки честно помечаются exact=False).

FAST_SO = os.path.join(WORK, "fast_invariants.so")


class FastInvariants:
    """Обёртка над work/fast_invariants.so; None-результат = «используй Python»."""

    def __init__(self, path: str = FAST_SO):
        self.path = path
        self.lib = None
        self.max_n = 0
        self.version = ""
        if not os.path.exists(path):
            return
        try:
            lib = ctypes.CDLL(path)
            lib.fi_version.restype = ctypes.c_char_p
            lib.fi_max_n.restype = ctypes.c_int
            for name in ("fi_all", "fi_f", "fi_b", "fi_p", "fi_connected",
                         "fi_brute_all", "fi_brute_f", "fi_brute_b", "fi_brute_p",
                         "fi_free"):
                fn = getattr(lib, name)
                fn.restype = ctypes.c_int
            self.lib = lib
            self.max_n = int(lib.fi_max_n())
            self.version = (lib.fi_version() or b"?").decode("utf-8", "replace")
        except (OSError, AttributeError) as e:
            sys.stderr.write(f"[fastlib] не загрузился {path}: {e}\n")
            self.lib = None

    @property
    def ok(self) -> bool:
        return self.lib is not None

    def usable(self, n: int) -> bool:
        return self.ok and 0 <= n <= self.max_n

    @staticmethod
    def _buf(adj: list[int], n: int):
        return (ctypes.c_uint32 * n)(*[int(x) & 0xFFFFFFFF for x in adj])

    def tri(self, n: int, adj: list[int]) -> tuple[int, int, int] | None:
        """(f, b, p) точно, или None — если C-ядро не применимо/не успело."""
        if not self.usable(n):
            return None
        buf = self._buf(adj, n)
        f, b, p = ctypes.c_int(-1), ctypes.c_int(-1), ctypes.c_int(-1)
        rc = self.lib.fi_all(n, buf, ctypes.c_longlong(0),
                             ctypes.byref(f), ctypes.byref(b), ctypes.byref(p))
        if rc != 0:
            return None
        return int(f.value), int(b.value), int(p.value)

    def one(self, which: str, n: int, adj: list[int]) -> int | None:
        if not self.usable(n):
            return None
        fn = getattr(self.lib, f"fi_{which}", None)
        if fn is None:
            return None
        out = ctypes.c_int(-1)
        rc = fn(n, self._buf(adj, n), ctypes.c_longlong(0), ctypes.byref(out))
        return int(out.value) if rc == 0 else None

    def brute(self, which: str, n: int, adj: list[int]) -> int | None:
        """Независимая brute-реализация (другой алгоритм: перебор подмножеств /
        Held-Karp + DP по разбиениям) — для перекрёстной сверки на больших n."""
        if not self.usable(n):
            return None
        fn = getattr(self.lib, f"fi_brute_{which}", None)
        if fn is None:
            return None
        out = ctypes.c_int(-1)
        rc = fn(n, self._buf(adj, n), ctypes.byref(out))
        return int(out.value) if rc == 0 else None

    def brute_all(self, n: int, adj: list[int]) -> tuple[int, int, int] | None:
        """(f, b, p) независимым brute-путём в C (перебор подмножеств / Held-Karp+DP)."""
        if not self.usable(n):
            return None
        f, b, p = ctypes.c_int(-1), ctypes.c_int(-1), ctypes.c_int(-1)
        rc = self.lib.fi_brute_all(n, self._buf(adj, n),
                                   ctypes.byref(f), ctypes.byref(b), ctypes.byref(p))
        if rc != 0:
            return None
        return int(f.value), int(b.value), int(p.value)

    def connected(self, n: int, adj: list[int]) -> bool | None:
        if not self.usable(n):
            return None
        rc = self.lib.fi_connected(n, self._buf(adj, n))
        return None if rc < 0 else bool(rc)

    def free(self) -> None:
        if self.lib is not None:
            self.lib.fi_free()


_FAST: FastInvariants | None = None
_FAST_FORCED_OFF = False


def fastlib() -> FastInvariants | None:
    """Синглтон C-ядра; None — если .so отсутствует/не загрузился или выключен."""
    global _FAST
    if _FAST_FORCED_OFF:
        return None
    if _FAST is None:
        _FAST = FastInvariants()
    return _FAST if _FAST.ok else None


def set_fastlib_off() -> None:
    global _FAST, _FAST_FORCED_OFF
    _FAST_FORCED_OFF = True
    _FAST = None


# ============================================================ компоненты/связность


def components(adj: list[int], mask: int) -> list[int]:
    """Компоненты связности G[mask] как список масок."""
    out = []
    rest = mask
    while rest:
        root = rest & -rest
        rest ^= root
        comp = 0
        frontier = root
        while frontier:
            comp |= frontier
            nb = 0
            for v in bits_of(frontier):
                nb |= adj[v]
            nb &= rest
            rest &= ~nb
            frontier = nb
        out.append(comp)
    return out


def is_connected(adj: list[int], n: int) -> bool:
    return n <= 1 or len(components(adj, full_mask(n))) == 1


def degrees(adj: list[int]) -> list[int]:
    return [a.bit_count() for a in adj]


def nbr_union(adj: list[int], mask: int) -> int:
    u = 0
    for v in bits_of(mask):
        u |= adj[v]
    return u


# ============================================================ циклы


def two_core(adj: list[int], mask: int) -> int:
    """2-ядро: снимаем вершины степени <= 1 до неподвижной точки.

    Пустое ядро <=> лес. Любое feedback vertex set обязано содержать
    вершину ядра, поэтому ветвление `1 + min_{v in core}` корректно.
    """
    m = mask
    while True:
        drop = 0
        for v in bits_of(m):
            if (adj[v] & m).bit_count() <= 1:
                drop |= 1 << v
        if drop == 0:
            return m
        m &= ~drop


def nonbip_component(adj: list[int], mask: int) -> int:
    """Маска компоненты, не являющейся двудольной (0 — если всё двудольно)."""
    uncolored = mask
    while uncolored:
        root = lsb(uncolored)
        color = {root: 0}
        comp = 1 << root
        q = deque([root])
        bad = False
        while q:
            v = q.popleft()
            for u in bits_of(adj[v] & mask):
                c = color.get(u)
                if c is None:
                    color[u] = color[v] ^ 1
                    comp |= 1 << u
                    q.append(u)
                elif c == color[v]:
                    bad = True
        if bad:
            return comp
        uncolored &= ~comp
    return 0


def has_odd_cycle(adj: list[int], mask: int) -> bool:
    return nonbip_component(adj, mask) != 0


def longest_path_len(adj: list[int], mask: int, budget: list[int] | None = None) -> int:
    """Длина наибольшего простого пути в G[mask] (для нижних оценок p)."""
    best = 0 if mask == 0 else 1
    for s in bits_of(mask):
        stack = [(1 << s, s)]
        while stack:
            pm, last = stack.pop()
            if pc(pm) > best:
                best = pc(pm)
            if budget is not None:
                budget[0] += 1
                if budget[0] > budget[1]:
                    raise Budget()
            for u in bits_of(adj[last] & mask & ~pm):
                stack.append((pm | (1 << u), u))
    return best


# ============================================================ f(G) и b(G)


def min_fvs(adj: list[int], mask: int, memo: dict[int, int], state: list[int]) -> int:
    if mask in memo:
        return memo[mask]
    state[0] += 1
    if state[0] > state[1]:
        raise Budget()
    core = two_core(adj, mask)
    if core == 0:
        memo[mask] = 0
        return 0
    best = pc(core)
    for v in bits_of(core):
        sub = 1 + min_fvs(adj, mask & ~(1 << v), memo, state)
        if sub < best:
            best = sub
            if best == 1:
                break
    memo[mask] = best
    return best


def largest_induced_forest(adj: list[int], n: int, limit: int = 200000) -> int:
    """f(G): точное значение (или Budget)."""
    memo: dict[int, int] = {}
    tau = min_fvs(adj, full_mask(n), memo, [0, limit])
    return n - tau


def min_oct(adj: list[int], mask: int, memo: dict[int, int], state: list[int]) -> int:
    if mask in memo:
        return memo[mask]
    state[0] += 1
    if state[0] > state[1]:
        raise Budget()
    comp = nonbip_component(adj, mask)
    if comp == 0:
        memo[mask] = 0
        return 0
    # ВАЛИДНАЯ верхняя оценка: удалить ВЕСЬ comp плюс всё, что потребуют остальные
    # компоненты. Раньше стояло best = pc(comp), что молча предполагало двудольность
    # остальных компонент и занижало OCT (завышало b) на графах типа K3 ∪ K5,
    # то есть рождало фальшивые контрпримеры.
    rest = pc(comp) + min_oct(adj, mask & ~comp, memo, state)
    best = rest
    for v in bits_of(comp):
        sub = 1 + min_oct(adj, mask & ~(1 << v), memo, state)
        if sub < best:
            best = sub
            if best == 1:
                break
    memo[mask] = best
    return best


def largest_induced_bipartite(adj: list[int], n: int, limit: int = 200000) -> int:
    """b(G): точное значение (или Budget)."""
    memo: dict[int, int] = {}
    tau = min_oct(adj, full_mask(n), memo, [0, limit])
    return n - tau


# --- anytime-нижние оценки (замена заглушке f=0 в Python-фоллбэке) -------------
#
# Старый фоллбэк ставил f=0, что раздувало D = p+b+1-2f и рождало фальшивых
# «лучших графов» (в wow40_state_17_20.json пул — это K10,10 с честным f=11,
# а не 0). Здесь возвращается ЧЕСТНОЕ достижимое значение: индуцированный лес /
# двудольный подграф реально построен, значит f/b — корректные нижние оценки.


def forest_bound_any(adj: list[int], n: int, tries: int = 12) -> int:
    """Нижняя оценка f: снимаем вершины из 2-ядра, пока ядро не опустеет."""
    best = 0
    for t in range(tries):
        m = full_mask(n)
        removed = 0
        while True:
            core = two_core(adj, m)
            if core == 0:
                break
            if t == 0:
                cand = max(bits_of(core), key=lambda v: (adj[v] & m).bit_count())
            else:
                cand = random.Random((n * 1000003 + t * 7919 + removed) & 0xFFFFFFF).choice(
                    list(bits_of(core)))
            m &= ~(1 << cand)
            removed += 1
        best = max(best, n - removed)
    return best


def bipartite_bound_any(adj: list[int], n: int, tries: int = 12) -> int:
    """Нижняя оценка b: удаляем по вершине из не-двудольной компоненты."""
    best = 0
    for t in range(tries):
        m = full_mask(n)
        removed = 0
        while True:
            comp = nonbip_component(adj, m)
            if comp == 0:
                break
            if t == 0:
                cand = max(bits_of(comp), key=lambda v: (adj[v] & m).bit_count())
            else:
                cand = random.Random((n * 999983 + t * 65537 + removed) & 0xFFFFFFF).choice(
                    list(bits_of(comp)))
            m &= ~(1 << cand)
            removed += 1
        best = max(best, n - removed)
    return best


# ============================================================ p(G)


def lower_bound_p(adj: list[int], n: int, max_set: int = 2, budget: int = 200000) -> int:
    """p >= c(G-S) - |S| (каждый путь пересекает не больше |P∩S|+1 компонент)."""
    full = full_mask(n)
    best = 1
    vs = list(range(n))
    sets = [[v] for v in vs] + [[a, b] for i, a in enumerate(vs) for b in vs[i + 1:]]
    if max_set >= 3:
        sets += [[a, b, c] for i, a in enumerate(vs)
                 for j, b in enumerate(vs[i + 1:], i + 1) for c in vs[j + 1:]]
    for S in sets:
        m = 0
        for v in S:
            m |= 1 << v
        c = len(components(adj, full & ~m))
        if c - len(S) > best:
            best = c - len(S)
    return best


def paths_through(adj: list[int], mask: int, head: int, state: list[int]) -> list[int]:
    """Маски ВСЕХ простых путей внутри mask, СОДЕРЖАЩИХ head.

    ВАЖНО: head может быть внутренней вершиной покрывающего пути, поэтому путь
    растётся с ОБОИХ концов; рост только "от head как конца" даёт неверный (завышенный)
    ответ. Состояние (pm, lo, hi) дедуплицируется, множества выходов дедуплицируются.
    """
    out: dict[int, None] = {}
    seen: set[tuple[int, int, int]] = set()
    stack = [(1 << head, head, head)]
    while stack:
        pm, lo, hi = stack.pop()
        key = (pm, lo, hi)
        if key in seen:
            continue
        seen.add(key)
        out[pm] = None
        state[0] += 1
        if state[0] > state[1]:
            raise Budget()
        avail = mask & ~pm
        for u in bits_of(adj[lo] & avail):
            stack.append((pm | (1 << u), u, hi))
        for u in bits_of(adj[hi] & avail):
            stack.append((pm | (1 << u), lo, u))
    return list(out)


def greedy_path_cover(adj: list[int], n: int) -> tuple[int, list[list[int]]]:
    """Верхняя оценка p: жадно берём самый длинный путь из жадных ростах от каждой вершины."""
    rest = full_mask(n)
    paths: list[list[int]] = []
    while rest:
        best: list[int] | None = None
        for s in bits_of(rest):
            path = [s]
            used = 1 << s
            cur = s
            while True:
                cand = [u for u in bits_of(adj[cur] & rest & ~used)]
                if not cand:
                    break
                cur = min(cand, key=lambda x: (adj[x] & rest & ~used & ~(1 << cur)).bit_count())
                path.append(cur)
                used |= 1 << cur
            if best is None or len(path) > len(best):
                best = path
        m = 0
        for v in best or []:
            m |= 1 << v
        rest &= ~m
        paths.append(best or [])
    return len(paths), paths


def has_hamiltonian_path(adj: list[int], mask: int) -> bool:
    """Есть ли в G[mask] гамильтонов путь (Held-Karp: end[S] = битмаска концов)."""
    verts = list(bits_of(mask))
    m = len(verts)
    if m <= 1:
        return True
    idx = {v: i for i, v in enumerate(verts)}
    local = [0] * m
    for i, v in enumerate(verts):
        mv = 0
        for u in bits_of(adj[v] & mask):
            mv |= 1 << idx[u]
        local[i] = mv
    size = 1 << m
    end = [0] * size
    for i in range(m):
        end[1 << i] = 1 << i
    for S in range(1, size):
        e = end[S]
        while e:
            b = e & -e
            i = b.bit_length() - 1
            e ^= b
            cand = local[i] & ~S
            while cand:
                u = cand & -cand
                end[S | u] |= u
                cand ^= u
    return end[size - 1] != 0


def path_cover_exact(adj: list[int], n: int, budget_nodes: int = 400000) -> tuple[int, bool]:
    """Точное p(G): IDA снизу вверх. Возвращает (p, exact)."""
    if n == 0:
        return 0, True
    full = full_mask(n)
    lb = lower_bound_p(adj, n)
    memo: dict[tuple[int, int], bool] = {}
    state = [0, budget_nodes]

    def coverable(mask: int, k: int) -> bool:
        if mask == 0:
            return True
        if k <= 0:
            return False
        if pc(mask) <= k:
            return True                       # одиночные вершины — тоже пути
        comps = components(adj, mask)
        if len(comps) > k:
            return False                       # путь целиком внутри одной компоненты
        key = (mask, k)
        if key in memo:
            return memo[key]
        if k == 1:
            ok = len(comps) == 1 and has_hamiltonian_path(adj, mask)
            memo[key] = ok
            return ok
        # ветвимся по вершине с минимальной степенью внутри mask: меньше всего путей
        best_h, best_d = 0, 1 << 30
        for v in bits_of(mask):
            d = (adj[v] & mask).bit_count()
            if d < best_d:
                best_d, best_h = d, v
                if d <= 1:
                    break
        cands = paths_through(adj, mask, best_h, state)
        cands.sort(key=lambda m: -pc(m))
        for pm in cands:
            if coverable(mask & ~pm, k - 1):
                memo[key] = True
                return True
        memo[key] = False
        return False

    try:
        for k in range(lb, n + 1):
            if coverable(full, k):
                return k, True
        return n, True
    except Budget:
        return greedy_path_cover(adj, n)[0], False


# ============================================================ эталоны перебором (n <= 9)


def brute_forest(adj: list[int], n: int) -> int:
    best = 0
    for mask in range(1, 1 << n):
        if pc(mask) <= best:
            continue
        if two_core(adj, mask) == 0:
            best = pc(mask)
    return best


def brute_bipartite(adj: list[int], n: int) -> int:
    best = 0
    for mask in range(1, 1 << n):
        if pc(mask) <= best:
            continue
        if nonbip_component(adj, mask) == 0:
            best = pc(mask)
    return best


def brute_path_cover(adj: list[int], n: int) -> int:
    """Независимая реализация p: Held-Karp (множества путей) + DP по разбиениям."""
    size = 1 << n
    end = [[0] * size for _ in range(n)]      # end[v][mask] — есть путь на mask, конч. в v
    ham = [False] * size
    for v in range(n):
        end[v][1 << v] = 1
        ham[1 << v] = True
    for mask in range(1, size):
        for v in bits_of(mask):
            if not end[v][mask]:
                continue
            for u in bits_of(adj[v] & ~mask):
                end[u][mask | (1 << u)] = 1
                ham[mask | (1 << u)] = True
    dp = [0] * size
    for mask in range(1, size):
        h = mask & -mask
        best = pc(mask)
        sub = mask
        while sub:
            if (sub & h) and ham[sub]:
                cand = 1 + dp[mask & ~sub]
                if cand < best:
                    best = cand
            sub = (sub - 1) & mask
        dp[mask] = best
    return dp[size - 1]


# ============================================================ evaluate + кэш


_EVAL_CACHE: dict[tuple, dict] = {}


def evaluate(adj: list[int], n: int, exact_p: bool = True, budget_nodes: int = 300000) -> dict:
    """Полный точный паспорт графа.

    При наличии C-ядра (work/fast_invariants.so) f, b, p берутся оттуда: там нет
    искусственного бюджета, поэтому exact=True всегда (inexact = 0 на n <= 20).
    Без .so возвращаемся на Python-калькуляторы с budget_nodes — там перерасход
    честным образом помечается exact=False (но заглушки f=0 больше нет: f/b/p
    считаются добитыми значениями, а не нулём-артефактом).
    """
    adj = [a & full_mask(n) & ~(1 << i) for i, a in enumerate(adj)]
    key = (n, tuple(adj))
    hit = _EVAL_CACHE.get(key)
    if hit is not None:
        return hit
    ds = degrees(adj)
    conn = is_connected(adj, n)
    fl = fastlib()
    tri = fl.tri(n, adj) if (fl and exact_p) else None
    if tri is not None:
        f, b, p = tri
        f_exact = b_exact = p_exact = True
    else:
        try:
            f = largest_induced_forest(adj, n, budget_nodes)
            f_exact = True
        except Budget:
            # заглушки f=0 больше нет: считаем столько, сколько удалось, и честно
            # помечаем неточность (вверх по лемме: любое найденное множество — нижняя
            # оценка f, так что D остаётся верхней оценкой нарушения).
            f, f_exact = forest_bound_any(adj, n), False
        try:
            b = largest_induced_bipartite(adj, n, budget_nodes)
            b_exact = True
        except Budget:
            b, b_exact = bipartite_bound_any(adj, n), False
        if exact_p:
            p, p_exact = path_cover_exact(adj, n, budget_nodes)
        else:
            p, p_exact = greedy_path_cover(adj, n)[0], False
    d = p + b + 1 - 2 * f
    inv = {
        "n": n,
        "adj": adj,
        "edges": sum(ds) // 2,
        "degrees": ds,
        "connected": conn,
        "f": f, "f_exact": f_exact,
        "b": b, "b_exact": b_exact,
        "p": p, "p_exact": p_exact,
        "deficiency": d,
        "lhs": (p + b + 2) // 2,
        "exact": f_exact and b_exact and p_exact,
        "engine": "C" if (tri is not None) else "py",
        "violates": bool(conn and n >= 2 and d > 0 and f_exact and b_exact and p_exact),
        # цель поиска по умолчанию = точный дефицит; в режиме маяка оверлей
        # ниже заменяет её на синтетический градиент D_syn
        "score": float(d) if conn else -999.0,
        "hit": False,
        "planted": None,
    }
    pl = planted()
    if pl is not None and pl.n == n and conn:
        pl.overlay(adj, inv)
    if len(_EVAL_CACHE) > 400000:
        _EVAL_CACHE.clear()
    _EVAL_CACHE[key] = inv
    return inv


def canonical(adj: list[int], n: int) -> tuple:
    ds = degrees(adj)
    order = sorted(range(n), key=lambda v: (-ds[v], v))
    label = {v: i for i, v in enumerate(order)}
    out = [0] * n
    for v in range(n):
        m = 0
        for u in bits_of(adj[v]):
            m |= 1 << label[u]
        out[label[v]] = m
    return tuple(out)


# ============================================================ именованные графы


def graph_complete(n: int) -> list[int]:
    return [full_mask(n) ^ (1 << v) for v in range(n)]


def graph_cycle(n: int) -> list[int]:
    return [(1 << ((v + 1) % n)) | (1 << ((v - 1) % n)) for v in range(n)]


def graph_path(n: int) -> list[int]:
    a = [0] * n
    for v in range(n - 1):
        a[v] |= 1 << (v + 1)
        a[v + 1] |= 1 << v
    return a


def graph_star(k: int) -> list[int]:
    n = k + 1
    a = [0] * n
    for v in range(1, n):
        a[0] |= 1 << v
        a[v] |= 1
    return a


def graph_petersen() -> list[int]:
    a = [0] * 10
    def add(u, v):
        a[u] |= 1 << v
        a[v] |= 1 << u
    for i in range(5):
        add(i, (i + 1) % 5)
        add(i + 5, ((i + 2) % 5) + 5)
        add(i, i + 5)
    return a


def graph_multipartite(sizes: list[int]) -> list[int]:
    n = sum(sizes)
    part = []
    for i, s in enumerate(sizes):
        part += [i] * s
    a = [0] * n
    for u in range(n):
        for v in range(u + 1, n):
            if part[u] != part[v]:
                a[u] |= 1 << v
                a[v] |= 1 << u
    return a


def graph_wheel(n: int) -> list[int]:
    """Колесо W_n: цикл на n-1 ободе + центральная вершина n-1."""
    a = graph_cycle(n - 1) + [0]
    for v in range(n - 1):
        a[v] |= 1 << (n - 1)
        a[n - 1] |= 1 << v
    return a


def graph_friendship(k: int) -> list[int]:
    n = 2 * k + 1
    a = [0] * n
    for t in range(k):
        u, v = 1 + 2 * t, 2 + 2 * t
        for x, y in ((0, u), (0, v), (u, v)):
            a[x] |= 1 << y
            a[y] |= 1 << x
    return a


def graph_windmill(sizes: list[int]) -> list[int]:
    """Клики размеров sizes, склеенные в одной общей вершине 0."""
    a = [0] * (1 + sum(s - 1 for s in sizes))
    cur = 1
    for s in sizes:
        verts = [0] + list(range(cur, cur + s - 1))
        cur += s - 1
        for i in verts:
            for j in verts:
                if i != j:
                    a[i] |= 1 << j
    return a


def graph_bipartite_dense(n: int, split: int, rng: random.Random, p: float) -> list[int]:
    a = [0] * n
    for u in range(split):
        for v in range(split, n):
            if rng.random() < p:
                a[u] |= 1 << v
                a[v] |= 1 << u
    for u in range(1, split):
        a[u] |= 1 << (u - 1)
        a[u - 1] |= 1 << u
    for u in range(split, n - 1):
        a[u] |= 1 << (u + 1)
        a[u + 1] |= 1 << u
    return a


def graph_complete_plus_universal(n: int) -> list[int]:
    a = graph_complete(n - 1) + [0]
    for v in range(n - 1):
        a[v] |= 1 << (n - 1)
        a[n - 1] |= 1 << v
    return a


NAMED_GRAPHS: dict[str, tuple[int, object]] = {
    "K5": (5, lambda: graph_complete(5)),
    "K8": (8, lambda: graph_complete(8)),
    "C5": (5, lambda: graph_cycle(5)),
    "C8": (8, lambda: graph_cycle(8)),
    "P7": (7, lambda: graph_path(7)),
    "K1,7": (8, lambda: graph_star(7)),
    "K3,3": (6, lambda: graph_multipartite([3, 3])),
    "K2,2,2": (6, lambda: graph_multipartite([2, 2, 2])),
    "K4,4": (8, lambda: graph_multipartite([4, 4])),
    "K6,3": (9, lambda: graph_multipartite([6, 3])),
    "wheel8": (8, lambda: graph_wheel(8)),
    # разрезные вершины + несколько не двудольных компонент сразу — ровно тот класс,
    # на котором ломался прежний upper bound в min_oct
    "wm(4,5)": (8, lambda: graph_windmill([4, 5])),
    "K4+K4|cut": (7, lambda: graph_windmill([4, 4])),
    "K6,K7|cut": (12, lambda: graph_windmill([6, 7])),
    "K4,K9|cut": (12, lambda: graph_windmill([4, 9])),

    "friendship4": (9, lambda: graph_friendship(4)),
    "windmill(3,3,3)": (7, lambda: graph_windmill([3, 3, 3])),
    "petersen": (10, lambda: graph_petersen()),
}

# Независимые якоря (выведены вручную, см. отчёт). None — не заякорено.
NAMED_EXPECT = {
    "K5": dict(f=2, b=2, p=1),
    "K8": dict(f=2, b=2, p=1),
    "C5": dict(f=4, b=4, p=1),
    "C8": dict(f=7, b=8, p=1),
    "P7": dict(f=7, b=7, p=1),
    # K1,7: центр попадает ровно в ОДИН путь (<=2 листа), остальные 5 листьев изолированы
    # в оставшемся индуцированном подграфе -> p = 1 + 5 = 6 (перепровержено 3 методами)
    "K1,7": dict(f=8, b=8, p=6),
    "K3,3": dict(f=4, b=6, p=1),
    "K2,2,2": dict(f=3, b=4, p=1),
    "K4,4": dict(f=5, b=8, p=1),
    "K6,3": dict(f=7, b=9, p=3),
    # W8 = C7 + центр: без центра P7 (f=6, b=6); с центром только независимое множество C7 (1+3)
    "wheel8": dict(f=6, b=6, p=1),
    "friendship4": dict(f=8, b=8, p=3),
    "windmill(3,3,3)": dict(f=6, b=6, p=2),
    # K_a v K_b через разрезную вершину: в клике можно взять не больше 2 вершин в лес
    # и не больше 2 в двудольный, а гамильтонов путь есть -> p=1, D=-2.
    # (перепроверено независимым полным перебором, work/tmp/wm_anchor.py)
    "wm(4,5)": dict(f=4, b=4, p=1),
    "K4+K4|cut": dict(f=4, b=4, p=1),
    "K6,K7|cut": dict(f=4, b=4, p=1),
    "K4,K9|cut": dict(f=4, b=4, p=1),
    "petersen": dict(f=7, b=None, p=None),
}


# ============================================================ QUBO + qbsolve


class Qubo:
    def __init__(self):
        self.terms: dict[tuple[int, int], float] = {}

    def add(self, i: int, j: int, w: float):
        k = (i, j) if i <= j else (j, i)
        self.terms[k] = self.terms.get(k, 0.0) + w

    def penalty_square(self, vs: list[int], target: int, w: float):
        """w * (sum vs - target)^2 для бинарных переменных:
        (Σx - t)^2 = Σx + 2Σ_{i<j} x_i x_j - 2t Σx + t^2 ; константу отбрасываем."""
        for i in vs:
            self.add(i, i, w * (1 - 2 * target))
        for a in range(len(vs)):
            for b in range(a + 1, len(vs)):
                self.add(vs[a], vs[b], 2.0 * w)

    def as_list(self) -> list[list]:
        return [[u, v, float(w)] for (u, v), w in self.terms.items() if abs(w) > 1e-12]


def qbsolve_run(binary: str, nvars: int, terms, *, algo: str, budget_ms: int, seed: int,
               top_k: int, replicas: int, name: str) -> dict:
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
                          timeout=max(30, budget_ms // 100 + 90))
    if not proc.stdout:
        raise RuntimeError(f"qbsolve rc={proc.returncode}: {proc.stderr.decode()[:160]}")
    res = json.loads(proc.stdout.decode())
    if not res.get("ok", False):
        raise RuntimeError(f"qbsolve error: {res.get('error')} offset={res.get('error_offset')}")
    return res


def decode_bits(sol, nvars: int) -> list[int]:
    if isinstance(sol, str):
        return [1 if c in "1+" else 0 for c in sol.strip()][:nvars]
    if isinstance(sol, dict):
        for k in ("x", "bits", "state", "solution"):
            if k in sol:
                return decode_bits(sol[k], nvars)
        raise RuntimeError("в решении нет известных ключей")
    if isinstance(sol, list):
        return [1 if int(v) > 0 else 0 for v in sol][:nvars]
    raise RuntimeError(f"непонятный формат решения: {type(sol)}")


class EdgeLayout:
    """Переменные — рёбра: x_k = 1 <=> ребро (i,j) есть."""

    def __init__(self, n: int):
        self.n = n
        self.pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        self.index = {p: k for k, p in enumerate(self.pairs)}

    def var(self, i: int, j: int) -> int:
        if i > j:
            i, j = j, i
        return self.index[(i, j)]

    @property
    def nvars(self) -> int:
        return len(self.pairs)


def build_graph_qubo(n: int, part: list[int], side: list[int], *, target_deg: int,
                     w_intra: float, w_block: float, w_cross: float, w_deg: float,
                     rng: random.Random) -> tuple[Qubo, EdgeLayout]:
    """Энергия-предложение: внутри блока рёбра идут между половинами (двудольно),
    между блоками — дорого; степени прицелены в target_deg.

    Это НЕ кодирование контрпримера, а генератор области поиска: малое f требует
    плотных блоков, большое b — отсутствия нечётных циклов, а p остаётся на
    совести точного арбитра.
    """
    lay = EdgeLayout(n)
    q = Qubo()
    for i in range(n):
        for j in range(i + 1, n):
            a = lay.var(i, j)
            if part[i] == part[j]:
                q.add(a, a, -w_intra if side[i] != side[j] else w_block)
            else:
                q.add(a, a, w_cross)
            q.add(a, a, rng.choice([0.0, 0.0, 0.0, rng.uniform(-0.4, 0.4)]))
    for v in range(n):
        nb = [lay.var(min(v, u), max(v, u)) for u in range(n) if u != v]
        q.penalty_square(nb, target_deg, w_deg)
    return q, lay


def adj_from_bits(n: int, bits: list[int], lay: EdgeLayout) -> list[int]:
    a = [0] * n
    for (i, j), k in lay.index.items():
        if bits[k]:
            a[i] |= 1 << j
            a[j] |= 1 << i
    return a


# ============================================================ мутации, пул, охотник


def random_connected(n: int, rng: random.Random, extra: int = 0) -> list[int]:
    order = list(range(n))
    rng.shuffle(order)
    a = [0] * n
    for i in range(n - 1):
        u, v = order[i], order[i + 1]
        a[u] |= 1 << v
        a[v] |= 1 << u
    for _ in range(extra):
        u, v = rng.randrange(n), rng.randrange(n)
        if u != v:
            a[u] |= 1 << v
            a[v] |= 1 << u
    return a


def random_graph(n: int, rng: random.Random, p: float) -> list[int]:
    a = [0] * n
    for u in range(n):
        for v in range(u + 1, n):
            if rng.random() < p:
                a[u] |= 1 << v
                a[v] |= 1 << u
    return a


def mutate(adj: list[int], n: int, rng: random.Random, ops: int = 1) -> list[int]:
    a = list(adj)
    for _ in range(ops):
        u, v = rng.randrange(n), rng.randrange(n)
        if u == v:
            continue
        r = rng.random()
        has = bool(a[u] & (1 << v))
        if r < 0.4 or has:
            a[u] &= ~(1 << v)
            a[v] &= ~(1 << u)
        elif r < 0.8:
            a[u] |= 1 << v
            a[v] |= 1 << u
        else:
            w = rng.randrange(n)
            if w == v or w == u:
                continue
            a[u] &= ~(1 << v)
            a[v] &= ~(1 << u)
            a[u] |= 1 << w
            a[w] |= 1 << u
    return a


def repair_connected(adj: list[int], n: int) -> list[int]:
    a = list(adj)
    comps = components(a, full_mask(n))
    while len(comps) > 1:
        u, v = lsb(comps[0]), lsb(comps[1])
        a[u] |= 1 << v
        a[v] |= 1 << u
        comps = components(a, full_mask(n))
    return a


def seed_family(n: int, rng: random.Random) -> list[int]:
    """Конструкторы семейств, где гипотеза туговата: полные двудольные, ветряные
    мельницы, склейки клик, добавленная универсальная вершина."""
    kind = rng.randrange(7)
    if kind == 0:
        a = n // 2
        return graph_multipartite([a, n - a])
    if kind == 1:
        k = max(2, n // 3)
        return graph_multipartite([k] * (n // k) + [n % k] if n % k else [k] * (n // k))
    if kind == 2:
        return graph_windmill([3] * ((n - 1) // 2) + [2] * ((n - 1) % 2))
    if kind == 3:
        return graph_bipartite_dense(n, n // 2, rng, rng.choice([0.7, 0.85, 1.0]))
    if kind == 4:
        return graph_complete_plus_universal(n)
    if kind == 5:
        m = rng.choice([3, 4, 5])
        sizes = [m, n - m + 1]
        return graph_windmill(sizes)
    if kind == 6:
        t = rng.randrange(1, 4) + 1
        return graph_multipartite([n - t, 1, 1, 1, 1][: 1 + min(t, 4)] or [n])
    return random_connected(n, rng, extra=n)


def edge_pairs(adj: list[int], n: int) -> list[tuple[int, int]]:
    return [(u, v) for u in range(n) for v in bits_of(adj[u]) if u < v]


def isomorphic(a: list[int], b: list[int], n: int) -> bool:
    """ТОЧНАЯ проверка изоморфизма: бэктрекинг с pruning по степеням и соседям.

    Независима от эвристики выравнивания: используется и в оракуле маяка (чтобы
    D=+2 выдавался ровно на класс изоморфизма), и в selftest. Для разреженных
    графов n<=20 с нетривиальной степеньной последовательностью перебор
    отрабатывает за доли миллисекунды (pruning по степеням убивает ветки сразу).
    """
    da, db = degrees(a), degrees(b)
    if sorted(da) != sorted(db):
        return False
    bydeg: dict[int, list[int]] = {}
    for v in range(n):
        bydeg.setdefault(db[v], []).append(v)
    cand = [bydeg.get(da[v], []) for v in range(n)]
    if any(not c for c in cand):
        return False
    order = sorted(range(n), key=lambda v: -da[v])
    perm = [-1] * n

    def fits(v: int, img: int) -> bool:
        for i in range(v):
            u = order[i]
            if perm[u] < 0:
                continue
            if ((a[v] >> u) & 1) != ((b[img] >> perm[u]) & 1):
                return False
        return True

    def rec(i: int, used: int) -> bool:
        if i == n:
            return True
        v = order[i]
        for img in cand[v]:
            if ((used >> img) & 1) or not fits(v, img):
                continue
            perm[v] = img
            if rec(i + 1, used | (1 << img)):
                return True
            perm[v] = -1
        return False

    return rec(0, 0)


class PlantedBeacon:
    """Синтетический «скрытый маяк» — конкретный класс графа-исключения.

    Оракул (evaluate) в этом режиме отдаёт:
      * D_syn = +2.000  ровно для графов, изоморфных маяку (ТОЧНАЯ проверка
        isomorphic(), а не эвристикой выравнивания) — это и есть «нарушение»;
      * мягкий градиент D_syn = 2 * (общие рёбра / объединение рёбер) - 0.02*профиль
        для остальных: monotone по числу общих рёбер под лучшей перестановкой
        (число общих рёбер = max по перестановкам, считается жадным выравниванием
        по степеням + подъёмом по обменам) плюс близость инвариантов (рёбра,
        степеньный профиль, f, b, p).

    Сам маяк охотнику НЕ сообщается: ни в затравках, ни в пуле, ни в seed_family.
    В лог в начале пишется только sha256-обязательство на список рёбер.
    """

    def __init__(self, n: int, edges: int, seed: int):
        rng = random.Random(seed)
        self.n, self.m, self.seed = n, edges, seed
        a = random_connected(n, rng, extra=0)
        have = set(edge_pairs(a, n))
        guard = 0
        while len(have) < edges and guard < 20000:
            guard += 1
            u, v = rng.randrange(n), rng.randrange(n)
            if u != v:
                have.add((min(u, v), max(u, v)))
        self.adj = [0] * n
        for u, v in have:
            self.adj[u] |= 1 << v
            self.adj[v] |= 1 << u
        self.m = len(edge_pairs(self.adj, n))
        self.deg = degrees(self.adj)
        self.dsorted = sorted(self.deg)
        self.bmap = list(self.adj)
        self.nb = [list(bits_of(x)) for x in self.adj]
        self.digest = hashlib.sha256(
            ",".join(f"{u}{v}" for u, v in edge_pairs(self.adj, n)).encode()).hexdigest()[:16]
        self.calls = 0
        self.iso_checks = 0
        # реальные (честные) f, b, p маяка — для мягкого члена по инвариантам;
        # считаются ДО установки глобального оверлея, так что это не цикл
        fl = fastlib()
        tri = fl.tri(n, self.adj) if fl else None
        if tri is None:
            tri = (largest_induced_forest(self.adj, n, 300000),
                   largest_induced_bipartite(self.adj, n, 300000),
                   path_cover_exact(self.adj, n, 300000)[0])
        self.ref = {"f": tri[0], "b": tri[1], "p": tri[2],
                    "D": tri[2] + tri[1] + 1 - 2 * tri[0]}

    # --- число общих рёбер под лучшей перестановкой (аппроксимация max) ---
    def common(self, adj: list[int]) -> int:
        n, bmap = self.n, self.bmap
        pc = int.bit_count
        N = [list(bits_of(x)) for x in adj]
        dc = [len(x) for x in N]
        co = sorted(range(n), key=lambda v: (-dc[v], -sum(dc[w] for w in N[v]), v))
        cb = sorted(range(n), key=lambda v: (-self.deg[v],
                     -sum(self.deg[w] for w in self.nb[v]), v))
        perm = [0] * n
        for i, v in enumerate(co):
            perm[v] = cb[i]
        im = [0] * n
        for u in range(n):
            m = 0
            for w in N[u]:
                m |= 1 << perm[w]
            im[u] = m
        cur = sum(pc(bmap[perm[u]] & im[u]) for u in range(n)) // 2
        for _ in range(60):
            gain = 0
            bu = bv = -1
            for u in range(n):
                pu, iu = perm[u], im[u]
                for v in range(u + 1, n):
                    pv = perm[v]
                    A = iu & ~(1 << pv)
                    B = im[v] & ~(1 << pu)
                    d = (pc(bmap[pv] & A) - pc(bmap[pu] & A)
                         + pc(bmap[pu] & B) - pc(bmap[pv] & B))
                    if d > gain:
                        gain, bu, bv = d, u, v
            if gain <= 0:
                break
            u, v = bu, bv
            pu, pv = perm[u], perm[v]
            flip = (1 << pu) | (1 << pv)
            for w in N[u]:
                if ((im[w] >> pu) & 1) != ((im[w] >> pv) & 1):
                    im[w] ^= flip
            for w in N[v]:
                if ((im[w] >> pu) & 1) != ((im[w] >> pv) & 1):
                    im[w] ^= flip
            perm[u], perm[v] = pv, pu
            cur += gain
        return cur

    def profile_pen(self, inv: dict) -> float:
        """близость инвариантов в [0,1]: 0 = совпадают полностью."""
        if inv.get("planted_iso"):
            return 0.0
        m = max(1, self.m)
        dm = abs(inv["edges"] - self.m) / m
        ds = sum(abs(x - y) for x, y in zip(sorted(inv["degrees"]), self.dsorted)) / (2 * m)
        di = (abs(inv["f"] - self.ref["f"]) / max(1, self.ref["f"])
              + abs(inv["b"] - self.ref["b"]) / max(1, self.ref["b"])
              + abs(inv["p"] - self.ref["p"]) / max(1, self.ref["p"])) / 3.0
        return min(1.0, 0.4 * dm + 0.35 * ds + 0.25 * di)

    def probe(self, adj: list[int], inv: dict) -> dict:
        """Отклик оракула на граф: iso -> D=+2, иначе мягкий градиент."""
        self.calls += 1
        if inv["edges"] == self.m and sorted(inv["degrees"]) == self.dsorted:
            self.iso_checks += 1
            if isomorphic(list(adj), self.bmap, self.n):
                return {"iso": True, "common": self.m, "prox": 1.0, "prof": 0.0,
                        "d_syn": 2.0}
        c = self.common(list(adj))
        union = inv["edges"] + self.m - c
        prox = (c / union) if union > 0 else 0.0
        prof = self.profile_pen(inv)
        d = 2.0 * prox - 0.02 * prof
        if d > 1.999:
            d = 1.999          # +2 зарезервирован за точным изоморфизмом
        return {"iso": False, "common": c, "prox": prox, "prof": prof, "d_syn": d}

    def overlay(self, adj: list[int], inv: dict) -> None:
        r = self.probe(adj, inv)
        inv["planted"] = r
        inv["planted_iso"] = r["iso"]
        inv["hit"] = r["iso"]
        inv["score"] = r["d_syn"]


_PLANTED: PlantedBeacon | None = None


def planted() -> PlantedBeacon | None:
    return _PLANTED


def set_planted(pl: PlantedBeacon | None) -> None:
    global _PLANTED
    _PLANTED = pl
    _EVAL_CACHE.clear()


class Pool:
    """MAP-Elites: не более niche_cap графов на сигнатуру (f, b, p).

    Скоринг: базой является цель поиска inv["score"] (обычно точное D, а в
    режиме маяка — синтетическое D_syn). Поверх — ЛЁГКИЙ тай-брейкер за
    структурное разнообразие (< 1.0, поэтому порядок по D он никогда не ломает):
      * поощрение p >= 3 (большое число путей покрытия);
      * поощрение средней/малой плотности рёбер (клики K_n получают 0).
    При переполнении пула жертва выбирается по effective = score - w_crowd *
    (число соседей по density-бакету - 1): это не даёт одному бакету
    (например «rho > 0.9, почти полные графы») съесть весь пул.
    """

    def __init__(self, size: int = 60, niche_cap: int = 2, w_p: float = 0.4,
                 w_dens: float = 0.4, w_crowd: float = 0.3, dbuckets: int = 5):
        self.size = max(1, size)
        self.niche_cap = max(1, niche_cap)
        self.w_p, self.w_dens, self.w_crowd = w_p, w_dens, w_crowd
        self.dbuckets = max(1, dbuckets)
        self.items: list[tuple[float, tuple, dict, list[int]]] = []
        self.keys: set[tuple] = set()
        self.rejected = 0
        self.evicted = 0

    @staticmethod
    def signature(inv: dict) -> tuple:
        return (inv["f"], inv["b"], inv["p"])

    @staticmethod
    def density(inv: dict) -> float:
        n = inv["n"]
        mx = max(1, n * (n - 1) // 2)
        return inv["edges"] / mx

    def dbucket(self, inv: dict) -> int:
        return min(self.dbuckets - 1, int(self.density(inv) * self.dbuckets))

    def tiebreak(self, inv: dict) -> float:
        rho = self.density(inv)
        dens = max(0.0, min(1.0, (0.90 - rho) / 0.65))   # 1.0 при rho<=0.25, 0 при rho>=0.90
        p = inv["p"]
        pg = 1.0 if p >= 3 else (0.5 if p == 2 else 0.15)
        tb = self.w_p * pg + self.w_dens * dens
        return min(tb, self.w_p + self.w_dens)

    def score(self, inv: dict) -> float:
        if not inv["connected"]:
            return -999.0
        base = inv.get("score")
        if base is None:
            base = float(inv["deficiency"])
        return base + 0.95 * self.tiebreak(inv) / max(1.0, self.w_p + self.w_dens)

    def members(self, sig: tuple) -> list[int]:
        return [i for i, it in enumerate(self.items) if self.signature(it[2]) == sig]

    def eff(self, i: int) -> float:
        b = self.dbucket(self.items[i][2])
        cnt = sum(1 for it in self.items if self.dbucket(it[2]) == b)
        return self.items[i][0] - self.w_crowd * (cnt - 1)

    def _drop(self, i: int) -> None:
        self.keys.discard(self.items[i][1])
        self.items.pop(i)

    def offer(self, adj: list[int], n: int, inv: dict) -> None:
        key = (n,) + canonical(adj, n)
        if key in self.keys:
            return
        sc = self.score(inv)
        sig = self.signature(inv)
        mates = self.members(sig)
        if len(mates) >= self.niche_cap:
            # внутри ниши держим сильнейших; при равенстве — тех, кто даёт
            # отдельный density-бакет (иначе ниша выродится в два клона)
            worst = min(mates, key=lambda i: (self.items[i][0],
                                              -len({self.dbucket(self.items[j][2])
                                                   for j in mates} - {self.dbucket(inv)})))
            if sc <= self.items[worst][0] + 1e-12:
                self.rejected += 1
                return
            self._drop(worst)
        if len(self.items) >= self.size:
            victim = min(range(len(self.items)), key=self.eff)
            if sc - self.w_crowd * max(0, sum(1 for it in self.items
                                              if self.dbucket(it[2]) == self.dbucket(inv))) \
                    <= self.eff(victim):
                self.rejected += 1
                return
            self._drop(victim)
            self.evicted += 1
        self.keys.add(key)
        self.items.append((sc, key, inv, list(adj)))
        self.items.sort(key=lambda t: (-t[0], -t[2]["p"], t[2]["edges"]))

    # --- выборка (для разнообразия: равномерно по нишам, а не только top-k) ---
    def elites(self) -> list[int]:
        seen: set[tuple] = set()
        out = []
        for i, it in enumerate(self.items):
            sig = self.signature(it[2])
            if sig not in seen:
                seen.add(sig)
                out.append(i)
        return out

    def pick_niche(self, rng: random.Random) -> list[int] | None:
        if not self.items:
            return None
        el = self.elites()
        return list(self.items[rng.choice(el)][3])

    def pick_elite(self, rng: random.Random, top: int = 8) -> list[int] | None:
        if not self.items:
            return None
        return list(self.items[rng.randrange(min(top, len(self.items)))][3])

    def stats(self) -> dict:
        sigs = {}
        buck: dict[int, int] = {}
        ph: dict[int, int] = {}
        for _, _, inv, _ in self.items:
            sigs[self.signature(inv)] = sigs.get(self.signature(inv), 0) + 1
            buck[self.dbucket(inv)] = buck.get(self.dbucket(inv), 0) + 1
            ph[inv["p"]] = ph.get(inv["p"], 0) + 1
        e = [inv["edges"] for _, _, inv, _ in self.items]
        return {"items": len(self.items), "niches": len(sigs), "niche_cap": self.niche_cap,
                "max_per_niche": max(sigs.values()) if sigs else 0,
                "dens_buckets": dict(sorted(buck.items())), "p_hist": dict(sorted(ph.items())),
                "p_ge3": sum(v for k, v in ph.items() if k >= 3),
                "edges_min": min(e) if e else 0, "edges_max": max(e) if e else 0,
                "rejected": self.rejected, "evicted": self.evicted}




def confirm_counterexample(inv: dict, brute_p_max_n: int = 16):
    """Независимое подтверждение другим кодом: полный перебор вместо ветвления.

    Быстрые калькуляторы уже дважды давали систематическую ошибку в сторону
    ЛЖЕВОГО нарушения (paths_through требовал head концом пути; верхняя оценка
    pc(comp) в min_oct игнорировала прочие не-двудольные компоненты). Поэтому
    контрпример принимается только если значения совпадают с brute-эталонами.

    Для n > 12 brute берётся из C-ядра (fi_brute_*: перебор всех подмножеств для
    f/b, Held-Karp + DP по разбиениям для p) — тот же независимый алгоритм, но
    секунды вместо часов (Python brute_path_cover на n=20 — это 3^20 итераций).
    """
    n, adj = inv["n"], list(inv["adj"])
    if not is_connected(adj, n):
        return False, "граф не связный"
    if n < 12:
        return False, f"n={n} < 12"
    fl = fastlib()
    use_c = bool(fl and fl.usable(n) and n > 12)
    eng = "C-brute" if use_c else "py-brute"
    if use_c:
        fb, bb = fl.brute("f", n, adj), fl.brute("b", n, adj)
        if fb is None or bb is None:
            use_c, eng = False, "py-brute"
    if not use_c:
        fb, bb = brute_forest(adj, n), brute_bipartite(adj, n)
    if fb != inv["f"]:
        return False, f"f расходится: brute={fb} ({eng}) fast={inv['f']}"
    if bb != inv["b"]:
        return False, f"b расходится: brute={bb} ({eng}) fast={inv['b']}"
    peff = inv["p"]
    if n <= brute_p_max_n:
        pb = fl.brute("p", n, adj) if use_c else brute_path_cover(adj, n)
        if pb is None:
            pb = brute_path_cover(adj, n)
        if pb != inv["p"]:
            return False, f"p расходится: brute={pb} fast={inv['p']}"
        peff = pb
    if not (peff + bb + 1 > 2 * fb):
        return False, f"после проверки D<=0: p={peff} b={bb} f={fb}"
    return True, f"подтверждено независимо ({eng}): p={peff} b={bb} f={fb} D={peff+bb+1-2*fb}"


class Hunter:
    def __init__(self, args, log):
        self.a = args
        self.log = log
        self.rng = random.Random(args.seed + 101 * args.n)
        self.t0 = time.time()
        self.pool = Pool(args.pool, niche_cap=args.niche_cap,
                         w_p=args.w_p, w_dens=args.w_dens, w_crowd=args.w_crowd)
        self.planted_hit: dict | None = None
        self.niche_target = args.niche_target
        self.iters = 0
        self.qb_calls = 0
        self.qb_fail = 0
        self.inexact = 0
        self.false_pos = 0
        self.ev_calls = 0
        self.ev_ms = 0.0
        self.ev_worst = 0.0
        self.engine = "?"
        self.t_prog = self.t0
        self.counter: dict | None = None

    def elapsed(self) -> float:
        return time.time() - self.t0

    def out_of_time(self) -> bool:
        return self.elapsed() >= self.a.time

    def consider(self, adj: list[int], origin: str) -> dict | None:
        n = self.a.n
        t0 = time.perf_counter()
        inv = evaluate(adj, n, exact_p=True, budget_nodes=self.a.p_nodes)
        ms = (time.perf_counter() - t0) * 1000
        self.ev_calls += 1
        self.ev_ms += ms
        self.ev_worst = max(self.ev_worst, ms)
        self.engine = inv.get("engine", "?")
        if not inv["exact"]:
            self.inexact += 1
        self.pool.offer(adj, n, inv)
        if inv.get("hit") and planted() is not None:
            pl = planted()
            real = (inv["f"], inv["b"], inv["p"], inv["deficiency"])
            self.planted_hit = {"n": n, "adj": list(adj), "origin": origin,
                                "d_syn": inv["planted"]["d_syn"],
                                "real_fbpD": real, "evals": self.ev_calls,
                                "secs": round(self.elapsed(), 2),
                                "beacon_digest": pl.digest}
            self.log(f"!!! МАЯК n={n} ({origin}): изоморфизм подтверждён, "
                     f"D_syn=+{inv['planted']['d_syn']:.0f} за {self.elapsed():.1f}s "
                     f"(честные значения: f={real[0]} b={real[1]} p={real[2]} D={real[3]})")
            return inv
        if inv["violates"] and n >= self.a.min_n:
            cand = dict(inv)
            cand["origin"] = origin
            cand["adj"] = list(adj)
            good, why = confirm_counterexample(cand, self.a.brute_p_max_n)
            if good:
                self.counter = cand
                self.log(f"!!! КОНТРПРИМЕР n={n} ({origin}): p={inv['p']} b={inv['b']}"
                        f" f={inv['f']} D={inv['deficiency']} -> {why}")
            else:
                self.false_pos += 1
                self.log(f"  лже-нарушение снято: n={n} ({origin}) -> {why}")
        return inv

    def run_qbsolve(self, n: int) -> list[list[int]]:
        lay0 = EdgeLayout(n)
        k = self.rng.choice([1, 2, 2, 3, 4])
        part = [self.rng.randrange(k) for _ in range(n)]
        side = [self.rng.randrange(2) for _ in range(n)]
        q, lay = build_graph_qubo(
            n, part, side,
            target_deg=self.rng.choice([2, 3, 3, 4, 4, 5, 6]),
            w_intra=self.rng.uniform(0.6, 2.0),
            w_block=self.rng.uniform(0.2, 1.0),
            w_cross=self.rng.uniform(0.6, 2.5),
            w_deg=self.rng.uniform(0.4, 1.5),
            rng=self.rng)
        try:
            res = qbsolve_run(self.a.binary, lay.nvars, q.as_list(),
                              algo=self.rng.choice(["tabu", "tabu", "pt"]),
                              budget_ms=self.a.budget_ms,
                              seed=self.rng.randrange(1 << 30),
                              top_k=self.a.top_k, replicas=1, name=f"wow40-n{n}")
        except Exception as e:
            self.qb_fail += 1
            if self.qb_fail <= 2:
                self.log(f"qbsolve недоступен ({str(e)[:120]}); продолжаем локально")
            return []
        self.qb_calls += 1
        out = []
        sols = res.get("solutions") or res.get("results") or []
        for sol in sols:
            try:
                bits = decode_bits(sol.get("x", sol) if isinstance(sol, dict) else sol,
                                   lay.nvars)
            except Exception:
                continue
            if len(bits) != lay.nvars:
                continue
            out.append(repair_connected(adj_from_bits(n, bits, lay), n))
        return out

    def local_climb(self, adj: list[int], origin: str, depth: int = 12) -> list[int]:
        """Подъём по точному D с сохранением связности; возвращает вершину подъёма."""
        cur = list(adj)
        best = self.consider(cur, origin)
        if best is None:
            return cur
        bs = best["score"] if best["connected"] else -999.0
        for _ in range(depth):
            if self.out_of_time() or (planted() is not None and self.planted_hit):
                break
            cand = self.pick_mutant(cur, bs)
            if cand is None:
                break
            inv = self.consider(cand, origin + "+mut")
            if inv and inv["connected"] and inv["score"] > bs:
                cur, bs = cand, inv["score"]
        return cur

    def pick_mutant(self, adj: list[int], cur_score: float) -> list[int] | None:
        c = None
        for _ in range(6):
            c = repair_connected(mutate(adj, self.a.n, self.rng,
                                        self.rng.choice([1, 1, 1, 2, 3])), self.a.n)
            inv = self.consider(c, "mut")
            # в режиме маяка плато широкое: пускаем и боковые ходы (>=), иначе
            # подъём застревает на «маяк + лишнее ребро»
            tol = 1e-9 if planted() is not None else 1.0
            if inv and inv["connected"] and inv["score"] >= cur_score - tol:
                return c
        return None

    def flip_scan(self, cur: list[int], bs: float) -> tuple[list[int], float] | None:
        """best-improvement по всему 1-flip окрестности (add/remove ребра).

        Это «последняя миля» градиента маяка: с плато prox=30/31 (= маяк плюс
        лишнее ребро) только один конкретный remove приводит к точному
        изоморфизму, и полный скан находит его детерминированно.
        """
        n = self.a.n
        best_c, best_s = None, bs
        for u in range(n):
            for v in range(u + 1, n):
                c = list(cur)
                if (c[u] >> v) & 1:
                    c[u] &= ~(1 << v)
                    c[v] &= ~(1 << u)
                else:
                    c[u] |= 1 << v
                    c[v] |= 1 << u
                if not is_connected(c, n):
                    continue
                inv = self.consider(c, "flip")
                if self.planted_hit:
                    return None
                if inv and inv["connected"] and inv["score"] > best_s + 1e-12:
                    best_c, best_s = c, inv["score"]
                if self.out_of_time():
                    break
        return (best_c, best_s) if best_c is not None else None

    def hunt_planted(self) -> None:
        """Итеративный локальный подъём к скрытому маяку (без подсказок о нём).

        Отличия от обычной охоты: старты из разреженной/средней зоны, боковые
        ходы принимаются (у градиента общие рёбра широкие плато), и при prox>=0.8
        включается детерминированный best-improvement скан всей 1-flip окрестности
        («последняя миля» до точного изоморфизма).
        """
        n, pl = self.a.n, planted()
        self.log(f"РЕЖИМ МАЯКА: n={n}, рёбер у маяка {pl.m}, обязательство "
                 f"sha256={pl.digest} (сам маяк охотнику не сообщается), бюджет {self.a.time}s")
        for i in range(self.a.seeds):
            if self.out_of_time():
                return
            p = 0.10 + 0.08 * (i % 7)
            g = random_graph(n, self.rng, p)
            if not is_connected(g, n):
                g = repair_connected(g, n)
            self.consider(g, "seed-sparse")
            if self.planted_hit:
                return
        while not self.out_of_time():
            self.iters += 1
            if getattr(self.a, "progress_secs", 0) > 0 \
                    and time.time() - self.t_prog >= self.a.progress_secs:
                self.t_prog = time.time()
                best = self.pool.items[0] if self.pool.items else None
                self.log(f"  прогресс: оценок {self.ev_calls}, ниш {self.pool.stats()['niches']}"
                         f"/{self.pool.size}, лучший D_syn="
                         f"{best[0] if best else '—'}, цепочек {self.iters}")
            base = self.pool.pick_niche(self.rng)
            if base is None:
                base = random_connected(n, self.rng, extra=self.rng.randrange(4, 3 * n))
            cur = list(base)
            inv = self.consider(cur, "ils-seed")
            if inv is None:
                continue
            bs = inv["score"]
            for step in range(self.a.chain):
                if self.out_of_time() or self.planted_hit:
                    break
                if bs >= self.a.flip_at and step % 8 == 0:
                    got = self.flip_scan(cur, bs)
                    if got:
                        cur, bs = got
                    if self.planted_hit:
                        return
                cand = repair_connected(mutate(cur, n, self.rng,
                                               self.rng.choice([1, 1, 1, 1, 2, 3])), n)
                got = self.consider(cand, "ils")
                if got is None or not got["connected"]:
                    continue
                if got["score"] >= bs - 0.005:
                    cur, bs = cand, got["score"]
            if self.planted_hit:
                return

    def hunt(self) -> None:
        n = self.a.n
        if planted() is not None:
            if planted().n != n:
                self.log(f"маяк задан на n={planted().n}, а охота идёт на n={n}: "
                         f"оракул в этом размере не модифицирован")
            return self.hunt_planted()
        self.log(f"старт n={n}: бюджет {self.a.time}s, seed {self.a.seed}, "
                 f"qbsolve {'OK' if os.path.exists(self.a.binary) else 'НЕ НАЙДЕН'}")
        # 1) затравка из семейств
        for _ in range(self.a.seeds):
            if self.out_of_time():
                return
            g = seed_family(n, self.rng)
            self.consider(g, "family")
            if self.counter and self.a.stop_on_found:
                return
        while not self.out_of_time():
            self.iters += 1
            if getattr(self.a, "progress_secs", 0) > 0 \
                    and time.time() - self.t_prog >= self.a.progress_secs:
                self.t_prog = time.time()
                k = max(1, self.ev_calls)
                self.log(f"  прогресс n={n}: оценок {k}, движок {self.engine}, "
                         f"{self.ev_ms / k:.1f} мс/граф (худший {self.ev_worst:.0f} мс), "
                         f"неточных {self.inexact}, qbsolve {self.qb_calls}, итераций {self.iters}")
            r = self.rng.random()
            if (r < self.a.qb_share and os.path.exists(self.a.binary)
                    and self.qb_calls < self.a.max_qb):
                for adj in self.run_qbsolve(n):
                    self.consider(adj, "qbsolve")
                    if self.counter and self.a.stop_on_found:
                        return
            elif not self.pool.items:
                self.consider(random_connected(n, self.rng,
                                               extra=self.rng.randrange(0, 3 * n)), "random")
            elif self.pool.stats()["niches"] < self.niche_target and r < 0.45:
                # пул ещё не набрал ниш — качаем разнообразие свежими классами,
                # в том числе разреженной/средней зоной (иначе снова выродится в K_n)
                if r < 0.2:
                    g = random_graph(n, self.rng, self.rng.choice([0.15, 0.25, 0.35, 0.45]))
                    self.consider(repair_connected(g, n), "sparse")
                else:
                    self.consider(seed_family(n, self.rng), "family")
            elif r < self.a.qb_share + 0.25:
                # подъём от элиты, но НИШИ выбранной равномерно, а не из top-5:
                # top-5 при D=0 — это клоны одной почти-клики
                self.local_climb(self.pool.pick_niche(self.rng) or self.pool.pick_elite(self.rng),
                                 "elite")
            elif r < self.a.qb_share + 0.4:
                self.consider(seed_family(n, self.rng), "family")
            else:
                base = self.pool.pick_niche(self.rng) or self.pool.pick_elite(self.rng)
                if base is not None:
                    self.consider(repair_connected(mutate(base, n, self.rng,
                                        self.rng.choice([1, 1, 2, 2, 3, 4])), n), "local")
            if self.counter and self.a.stop_on_found:
                return
            if self.a.iters_max and self.iters >= self.a.iters_max:
                return

    def report(self) -> dict:
        top = []
        for s, key, inv, adj in self.pool.items[:self.a.pool_print]:
            rho = round(Pool.density(inv), 3)
            top.append({"score": round(s, 3), "n": inv["n"], "edges": inv["edges"],
                        "rho": rho, "f": inv["f"], "b": inv["b"], "p": inv["p"],
                        "sig": list(Pool.signature(inv)),
                        "p_exact": inv["p_exact"], "exact": inv["exact"],
                        "deficiency": inv["deficiency"], "degrees": inv["degrees"],
                        "planted": inv.get("planted"), "adj": adj})
        pl = planted()
        return {"planted": (None if pl is None else
                            {"digest": pl.digest, "beacon_edges": pl.m,
                             "beacon_real_fbpD": [pl.ref["f"], pl.ref["b"], pl.ref["p"],
                                                  pl.ref["D"]],
                             "oracle_calls": pl.calls, "iso_checks": pl.iso_checks,
                             "revealed_adj": pl.adj,
                             "found": self.planted_hit}),
                "pool_stats": self.pool.stats(),
                "niche_cap": self.pool.niche_cap,
                "n": self.a.n, "seconds": round(self.elapsed(), 2),
                "iterations": self.iters, "qbsolve_calls": self.qb_calls,
                "qbsolve_failures": self.qb_fail, "inexact": self.inexact,
                "engine": self.engine,
                "eval_calls": self.ev_calls,
                "eval_ms_avg": round(self.ev_ms / max(1, self.ev_calls), 2),
                "eval_ms_worst": round(self.ev_worst, 1),
                "pool_size": len(self.items) if hasattr(self, "items") else len(self.pool.items),
                "best": top[0] if top else None, "pool": top,
                "counterexample": self.counter}


# ============================================================ Lean 4


def lean_list(adj: list[int]) -> str:
    return "[" + ", ".join(str(int(x)) for x in adj) + "]"


def render_lean_checks(samples: list[tuple[int, list[int], dict]]) -> str:
    L: list[str] = []
    add = L.append
    add("/-")
    add("  LeanLab/Wow40Checks.lean — СГЕНЕРИРОВАН hunt_wow40.py "
        + time.strftime("%Y-%m-%d %H:%M:%S") + ". Не править руками.")
    add("")
    add("  Независимое подтверждение точности калькуляторов WOWII #40:")
    add("  для каждого образца значения f(G), b(G), p(G), посчитанные Python,")
    add("  доказаны в ядре Lean командой `decide` (полный перебор подмножеств).")
    add("  `sorry` в файле нет; список аксиом — в конце файла.")
    add("-/")
    add("")
    add("import LeanLab.Wow40")
    add("")
    # f/b/p разворачиваются в ядре как fuel-рекурсия по подмножествам: для n=6
    # глубина рекурсии и число heartbeats сильно больше дефолта 512/200000, `decide` падает
    # с "maximum recursion depth" (а упавшая теорема в recovery выводятся как sorryAx).
    add("set_option maxRecDepth 4000000")
    add("set_option maxHeartbeats 400000000")
    add("set_option Elab.async false")
    add("")
    add("namespace Wow40Checks")
    add("open Wow40")
    add("")
    for idx, (n, adj, inv) in enumerate(samples):
        tag = f"g{idx}"
        add(f"/-- n = {n}, |E| = {inv['edges']}, f = {inv['f']}, b = {inv['b']}, "
            f"p = {inv['p']}, D = {inv['deficiency']}, степени {inv['degrees']} -/")
        add(f"def {tag} : BitGraph where")
        add(f"  n := {n}")
        add(f"  adj := {lean_list(adj)}")
        add("")
        add(f"theorem {tag}_deg : degrees {tag} = {lean_list(inv['degrees'])} := by decide")
        add("")
        add(f"theorem {tag}_connected : connected {tag} = "
            f"{'true' if inv['connected'] else 'false'} := by decide")
        add("")
        add(f"theorem {tag}_f : f {tag} = {inv['f']} := by decide")
        add("")
        add(f"theorem {tag}_b : b {tag} = {inv['b']} := by decide")
        add("")
        add(f"theorem {tag}_p : p {tag} = {inv['p']} := by decide")
        add("")
        add(f"theorem {tag}_no_violate : violates {tag} = false := by decide")
        add("")
    for idx in range(len(samples)):
        add(f"#print axioms g{idx}_f")
        add(f"#print axioms g{idx}_b")
        add(f"#print axioms g{idx}_p")
        add(f"#print axioms g{idx}_no_violate")
    add("")
    add("end Wow40Checks")
    return "\n".join(L) + "\n"


def render_lean_counterexample(inv: dict) -> str:
    n, adj = inv["n"], inv["adj"]
    L: list[str] = []
    add = L.append
    add("/-")
    add("  LeanLab/Wow40Counterexample.lean — СГЕНЕРИРОВАН hunt_wow40.py "
        + time.strftime("%Y-%m-%d %H:%M:%S") + ".")
    add("")
    add("  Гипотеза WOWII Conjecture 40 (formal-conjectures,")
    add("  WrittenOnTheWallII/GraphConjecture40.lean, статус `research open`):")
    add("     связный G, 1 < |V|  =>  ceil((p(G) + b(G) + 1)/2) <= f(G)")
    add("")
    add(f"  Контрпример: n = {n}, |E| = {inv['edges']}, p = {inv['p']}, b = {inv['b']}, "
        f"f = {inv['f']},")
    add(f"     ceil((p+b+1)/2) = {inv['lhs']} > {inv['f']}, дефицит D = {inv['deficiency']}.")
    add(f"  Источник кандидата: {inv.get('origin')}.")
    add("")
    add("  Каждое утверждение — замкнутое вычисление над битовыми масками, доказано")
    add("  `decide` в ядре Lean (без `sorry`); аксиомы перечислены в конце файла.")
    add("-/")
    add("")
    add("import LeanLab.Wow40")
    add("")
    # Без этого `decide` на n>=6 падает в "maximum recursion depth has been reached",
    # а Lean в error-recovery заводит константу с sorryAx (тихая подделка доказательства).
    add("set_option maxRecDepth 8000000")
    add("set_option maxHeartbeats 1000000000")
    add("set_option Elab.async false")
    add("")
    add("namespace Wow40Counterexample")
    add("open Wow40")
    add("")
    add("def G : BitGraph where")
    add(f"  n := {n}")
    add(f"  adj := {lean_list(adj)}")
    add("")
    add(f"theorem G_card : G.n = {n} := by decide")
    add("")
    add(f"theorem G_degrees : degrees G = {lean_list(inv['degrees'])} := by decide")
    add("")
    add("theorem G_connected : connected G = true := by decide")
    add("")
    add(f"theorem G_f : f G = {inv['f']} := by decide")
    add("")
    add(f"theorem G_b : b G = {inv['b']} := by decide")
    add("")
    add(f"theorem G_p : p G = {inv['p']} := by decide")
    add("")
    add(f"theorem G_lhs : ceil2 (p G + b G + 1) = {inv['lhs']} := by decide")
    add("")
    add("theorem G_violates : ceil2 (p G + b G + 1) > f G := by decide")
    add("")
    add("theorem G_counterexample : violates G = true := by decide")
    add("")
    add("#print axioms G_violates")
    add("#print axioms G_counterexample")
    add("")
    add("end Wow40Counterexample")
    return "\n".join(L) + "\n"


def ensure_root_import(modules: list[str]) -> None:
    lines: list[str] = []
    if os.path.exists(LEAN_ROOT):
        with open(LEAN_ROOT) as f:
            lines = [l.strip() for l in f if l.strip()]
    changed = False
    for m in modules:
        imp = "import LeanLab." + m
        if imp not in lines:
            lines.append(imp)
            changed = True
    if changed:
        with open(LEAN_ROOT, "w") as f:
            f.write("\n".join(dict.fromkeys(lines)) + "\n")


def lake_build(modules: list[str], timeout: int = 1800) -> tuple[bool, str]:
    env = dict(os.environ)
    env["PATH"] = ELAN_BIN + os.pathsep + env.get("PATH", "")
    env["CC"] = "clang"
    env["CXX"] = "clang++"
    p = subprocess.run(["lake", "build"] + ["LeanLab." + m for m in modules],
                       cwd=HERE, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, timeout=timeout)
    txt = p.stdout.decode(errors="replace")
    ok = p.returncode == 0 and "error" not in txt.lower()
    return ok, txt


def strip_comments_strings(src: str) -> str:
    out: list[str] = []
    i, n, depth = 0, len(src), 0
    while i < n:
        if depth:
            if src.startswith("-/", i):
                depth -= 1
                i += 2
            elif src.startswith("/-", i):
                depth += 1
                i += 2
            else:
                i += 1
            continue
        if src.startswith("/-", i):
            depth = 1
            i += 2
            continue
        if src.startswith("--", i):
            while i < n and src[i] != "\n":
                i += 1
            continue
        if src[i] == '"':
            i += 1
            while i < n and src[i] != '"':
                i += 2 if src[i] == "\\" else 1
            i += 1
            continue
        out.append(src[i])
        i += 1
    return "".join(out)


def sorry_free(path: str) -> bool:
    with open(path) as f:
        return "sorry" not in strip_comments_strings(f.read())


def has_axiom(path: str, needle: str) -> bool:
    with open(path) as f:
        return needle in f.read()


# ============================================================ команды


# ============================================================ C vs Python: сверка


def _mixed_graphs(n: int, rng: random.Random) -> list[tuple[str, list[int]]]:
    """Разнообразные графы размера n: случайные, плотные, двудольные, склейки клик,
    деревья/циклы, мутанты — именно такой набор ловит систематические ошибки."""
    out: list[tuple[str, list[int]]] = []

    def push(tag: str, a: list[int]):
        if len(a) == n and is_connected(a, n):
            out.append((tag, a))

    for p in (0.2, 0.35, 0.5, 0.65, 0.8, 0.95):
        push(f"rand(p={p})", random_graph(n, rng, p))
    for e in (0, n // 2, n, 2 * n, 4 * n):
        push(f"conn(extra={e})", random_connected(n, rng, extra=e))
    push("cycle", graph_cycle(n))
    push("star", graph_star(n - 1))
    push("path", graph_path(n))
    if n >= 4:
        push("complete", graph_complete(n))
        a = graph_multipartite([n // 2, n - n // 2])
        push("bipart", a)
        push("wheel", graph_wheel(n))
    if n >= 6:
        push("windmill", graph_windmill([3, n - 3]))
        push("wm3", graph_windmill([3, 3, n - 5]))
    if n >= 8:
        push("K+univ", graph_complete_plus_universal(n))
        push("friend", graph_friendship(max(2, (n - 1) // 2)))
    for i in range(3):
        base = random_connected(n, rng, extra=2 * n)
        push(f"mut{i}", repair_connected(mutate(base, n, rng, ops=n // 2), n))
    return out


def crosscheck_c(args, log) -> int:
    """Сверка C-ядра с эталонным Python-кодом + замер скорости.

    Проверяется побитовое равенство (f, b, p) на:
      * малых n (5..8) против полного перебора Python (brute_*),
      * args.cross_graphs случайных графах n = cross_nmin..cross_nmax,
      * сложных графах из сохранённого state (те, где Python ставил заглушку).
    """
    fl = fastlib()
    if not fl:
        log("== C-ядо НЕ загружено (.so отсутствует) — сверка пропущена, фоллбэк на Python ==")
        return 0
    log(f"== C-ядро: {fl.version} (max_n={fl.max_n}) ==")
    ok = True
    rng = random.Random(args.seed ^ 0x5EED)
    ref_limit = max(args.p_nodes, args.cross_ref_nodes)

    # --- 1) малые n: C vs полный перебор Python + C-brute ---
    log("== C vs Python-brute (n=5..8) ==")
    bad = 0
    tot = 0
    for n in range(5, 9):
        for tag, adj in _mixed_graphs(n, rng)[: args.cross_small_per_n]:
            f, b, p = fl.tri(n, adj)
            fb, bb, pb = brute_forest(adj, n), brute_bipartite(adj, n), brute_path_cover(adj, n)
            cb = fl.brute_all(n, adj) if hasattr(fl, "brute_all") else None
            tot += 1
            if (f, b, p) != (fb, bb, pb) or (cb is not None and tuple(cb) != (fb, bb, pb)):
                bad += 1
                ok = False
                log(f"  РАСХОЖДЕНИЕ n={n} {tag}: C=({f},{b},{p}) py-brute=({fb},{bb},{pb}) "
                    f"c-brute={cb}")
    log(f"  графов {tot}, расхождений {bad}")

    # --- 2) средние n: C vs точный Python-эталон (без заглушек) ---
    log(f"== C vs Python-эталон: {args.cross_graphs} случайных графов, "
        f"n={args.cross_nmin}..{args.cross_nmax} ==")
    ns = list(range(args.cross_nmin, args.cross_nmax + 1))
    per = max(1, args.cross_graphs // max(1, len(ns)))
    mism = ref_skip = 0
    t_c = t_py = 0.0
    worst_c = worst_py = 0.0
    checked = 0
    for n in ns:
        graphs: list[tuple[str, list[int]]] = []
        round_id = 0
        while len(graphs) < per:
            got = _mixed_graphs(n, rng)
            if not got:
                break
            round_id += 1
            graphs.extend((f"{tag}#{round_id}", a) for tag, a in got)
        graphs = graphs[:per]
        for tag, adj in graphs:
            t1 = time.perf_counter()
            tri = fl.tri(n, adj)
            t_c += time.perf_counter() - t1
            worst_c = max(worst_c, (time.perf_counter() - t1) * 1000)
            if tri is None:
                ok = False
                mism += 1
                log(f"  ОШИБКА C-ядро вернуло None: n={n} {tag}")
                continue
            t2 = time.perf_counter()
            try:
                fp = largest_induced_forest(adj, n, ref_limit)
                bp = largest_induced_bipartite(adj, n, ref_limit)
                pp, pex = path_cover_exact(adj, n, ref_limit)
            except Budget:
                pp, pex = None, False
            t_py += time.perf_counter() - t2
            worst_py = max(worst_py, (time.perf_counter() - t2) * 1000)
            if pp is None or not pex:
                # эталон не успел: сверяем f/b с Python, p — с независимым C-brute
                checked += 1
                if (tri[0], tri[1]) != (fp, bp):
                    mism += 1
                    ok = False
                    log(f"  РАСХОЖДЕНИЕ f/b n={n} {tag}: C={(tri[0],tri[1])} py={(fp,bp)}")
                if n <= args.cross_brute_p_max_n:
                    cb = fl.brute("p", n, adj)
                    if cb is not None and cb != tri[2]:
                        mism += 1
                        ok = False
                        log(f"  РАСХОЖДЕНИЕ p n={n} {tag}: C-fast={tri[2]} C-brute={cb}")
                else:
                    ref_skip += 1
                continue
            checked += 1
            if tri != (fp, bp, pp):
                mism += 1
                ok = False
                log(f"  РАСХОЖДЕНИЕ n={n} {tag}: C={tri} py=({fp},{bp},{pp})")
        if checked >= args.cross_graphs:
            break
    speed = (t_py / t_c) if t_c > 0 else 0.0
    log(f"  сверено {checked} графов (эталон не успел по p: {ref_skip}), расхождений {mism}")
    log(f"  время: Python {t_py:.2f}s, C {t_c:.3f}s -> ускорение x{speed:.1f}; "
        f"худший граф: py {worst_py:.1f} мс, C {worst_c:.1f} мс")

    # --- 3) сложные графы из сохранённого state ---
    state_path = args.cross_state
    if state_path and os.path.exists(state_path):
        log(f"== C vs Python-эталон: сложные графы из {os.path.basename(state_path)} ==")
        try:
            with open(state_path) as fh:
                st = json.load(fh)
        except (OSError, ValueError) as e:
            log(f"  state не читается: {e}")
            st = None
        if st:
            pool = list(st.get("pool") or [])
            if st.get("best"):
                pool.append(st["best"])
            seen = set()
            nbad = nskip = 0
            tc = tp = 0.0
            for item in pool:
                adj = [int(x) for x in item.get("adj") or []]
                n = int(item.get("n") or len(adj))
                key = (n, tuple(adj))
                if not adj or len(adj) != n or key in seen or not fl.usable(n):
                    continue
                seen.add(key)
                t1 = time.perf_counter()
                tri = fl.tri(n, adj)
                tc += time.perf_counter() - t1
                t2 = time.perf_counter()
                try:
                    fp = largest_induced_forest(adj, n, ref_limit)
                    bp = largest_induced_bipartite(adj, n, ref_limit)
                    pp, pex = path_cover_exact(adj, n, ref_limit)
                except Budget:
                    fp = bp = None
                    pp, pex = None, False
                tp += time.perf_counter() - t2
                old = (item.get("f"), item.get("b"), item.get("p"), item.get("exact"))
                if pp is None or not pex:
                    # эталон на этом графе не успел (именно он и давал заглушку):
                    # сверяем C-fast с независимым C-brute
                    cb = fl.brute_all(n, adj) if hasattr(fl, "brute_all") else None
                    if cb is not None and tri is not None and tuple(cb) != tri:
                        nbad += 1
                        ok = False
                        log(f"  РАСХОЖДЕНИЕ n={n}: C-fast={tri} C-brute={cb}")
                    nskip += 1
                    log(f"  n={n} py-ref не успел (p_exact={pex}); state f,b,p={old[:3]} "
                        f"exact={old[3]} -> C={tri} "
                        + (f"brute={tuple(cb) if cb else '—'}"))
                    continue
                if tri != (fp, bp, pp):
                    nbad += 1
                    ok = False
                    log(f"  РАСХОЖДЕНИЕ n={n}: C={tri} py=({fp},{bp},{pp}) state={old}")
                else:
                    log(f"  n={n} совпало: C={tri} py-ref=(уже exact) state_old={old}")
            log(f"  графов из state: {len(seen)} (py-ref не успел: {nskip}), "
                f"расхождений {nbad}; время C {tc*1000:.0f} мс vs py {tp:.2f}с")

    # --- 4) inexact=0 и замер на n=20 ---
    log("== замер скорости на n=20 (C vs Python, точность 100%) ==")
    n = 20
    sample = _mixed_graphs(n, rng)[: args.cross_time_graphs]
    tot_c = tot_py = 0.0
    inexact = 0
    for tag, adj in sample:
        t1 = time.perf_counter()
        tri = fl.tri(n, adj)
        ms_c = (time.perf_counter() - t1) * 1000
        tot_c += ms_c
        t2 = time.perf_counter()
        try:
            fp = largest_induced_forest(adj, n, ref_limit)
            bp = largest_induced_bipartite(adj, n, ref_limit)
            pp, pex = path_cover_exact(adj, n, ref_limit)
            pyok = pex and (tri == (fp, bp, pp))
        except Budget:
            fp = bp = pp = None
            pyok = False
        ms_py = (time.perf_counter() - t2) * 1000
        tot_py += ms_py
        inv = evaluate(adj, n, exact_p=True, budget_nodes=args.p_nodes)
        if not inv["exact"]:
            inexact += 1
        if tri and pp is not None and not pyok:
            ok = False
            log(f"  РАСХОЖДЕНИЕ n=20 {tag}: C={tri} py=({fp},{bp},{pp})")
    k = max(1, len(sample))
    log(f"  n=20: C {tot_c / k:.2f} мс/граф, Python-эталон {tot_py / k:.1f} мс/граф, "
        f"ускорение x{(tot_py / tot_c) if tot_c else 0:.1f}; inexact={inexact} из {k}")
    if inexact:
        ok = False
        log("  ОШИБКА: остались неточные оценки на n=20")
    return 0 if ok else 1


def selftest(args, log) -> int:
    ok = True
    log("== самоверификация калькуляторов f, b, p (быстро vs полный перебор) ==")
    for n in range(5, 9):
        t0 = time.time()
        rng = random.Random(1000 + n)
        graphs: list[tuple[str, list[int]]] = []
        for name, (k, fn) in NAMED_GRAPHS.items():
            if k == n:
                graphs.append((name, list(fn())))
        while len(graphs) < args.selftest_graphs:
            p = rng.choice([0.18, 0.3, 0.45, 0.6, 0.75, 0.9])
            g = random_graph(n, rng, p)
            if is_connected(g, n):
                graphs.append((f"rand(p={p})", g))
        worst = 0.0
        for tag, adj in graphs:
            t1 = time.time()
            f_fast = largest_induced_forest(adj, n, args.p_nodes)
            b_fast = largest_induced_bipartite(adj, n, args.p_nodes)
            p_fast, exact = path_cover_exact(adj, n, args.p_nodes)
            worst = max(worst, time.time() - t1)
            f_ref, b_ref, p_ref = (brute_forest(adj, n), brute_bipartite(adj, n),
                                   brute_path_cover(adj, n))
            if (f_fast, b_fast, p_fast, exact) != (f_ref, b_ref, p_ref, True):
                ok = False
                log(f"  РАСХОЖДЕНИЕ n={n} {tag}: fast=({f_fast},{b_fast},{p_fast},{exact}) "
                    f"ref=({f_ref},{b_ref},{p_ref})")
        log(f"  n={n}: графов {len(graphs)}, худшее время {worst*1000:.1f} мс, "
            f"всего {time.time()-t0:.2f}s")
    log("== якоря на именованных графах ==")
    for name, (k, fn) in NAMED_GRAPHS.items():
        adj = list(fn())
        inv = evaluate(adj, k)
        exp = NAMED_EXPECT[name]
        got = (inv["f"], inv["b"], inv["p"])
        mark = "ok"
        for w, g in zip((exp["f"], exp["b"], exp["p"]), got):
            if w is not None and w != g:
                mark, ok = "ОШИБКА (ожидалось %s)" % str((exp["f"], exp["b"], exp["p"])), False
        log(f"  {name:16s} n={k:2d} f={got[0]:2d} b={got[1]:2d} p={got[2]:2d} "
            f"D={inv['deficiency']:3d} ceil={inv['lhs']:2d} связный={inv['connected']} {mark}")
    log("== гипотеза: перебор ВСЕХ связных графов n<=6 ==")
    t0 = time.time()
    total = viol = 0
    for n in range(2, 7):
        m = n * (n - 1) // 2
        for code in range(1 << m):
            adj = [0] * n
            k = code
            for i in range(n):
                for j in range(i + 1, n):
                    if k & 1:
                        adj[i] |= 1 << j
                        adj[j] |= 1 << i
                    k >>= 1
            if not is_connected(adj, n):
                continue
            total += 1
            inv = evaluate(adj, n)
            if inv["violates"]:
                viol += 1
                log(f"  НАРУШЕНИЕ n={n}: {adj}")
    log(f"  связных графов {total}, нарушений {viol}, {time.time()-t0:.1f}s")
    ok = ok and viol == 0

    # ---------- MAP-Elites: нишевание пула ----------
    log("== пул: нишевание (f, b, p) + тай-брейкер за разнообразие ==")
    rng2 = random.Random(4242)
    pn = 10
    pool = Pool(60, niche_cap=2)
    kclone = graph_complete(pn)
    offered = 0
    for i in range(pn * (pn - 1) // 2):        # почти-клики: одна и та же ниша
        a = list(kclone)
        u, v = divmod(i, pn - 1)
        u = u + 1
        if v >= pn - 1 - u:
            continue
        a[u] &= ~(1 << v)
        a[v] &= ~(1 << u)
        inv = evaluate(a, pn)
        pool.offer(a, pn, inv)
        offered += 1
    for _ in range(140):                        # разреженная/средняя зона
        p = rng2.choice([0.15, 0.25, 0.35, 0.5, 0.65])
        g = repair_connected(random_graph(pn, rng2, p), pn)
        pool.offer(g, pn, evaluate(g, pn))
        offered += 1
    st = pool.stats()
    log(f"  предложено {offered}, в пуле {st['items']} записей / {st['niches']} ниш, "
        f"макс в нише {st['max_per_niche']} (cap 2), p>=3 у {st['p_ge3']}, "
        f"рёбра {st['edges_min']}..{st['edges_max']}, бакеты {st['dens_buckets']}, "
        f"отклонено {st['rejected']}, вытеснено {st['evicted']}")
    if st["max_per_niche"] > 2:
        ok = False
        log("  ОШИБКА: нишевый лимит (f,b,p) нарушен")
    if st["items"] < 30 or st["niches"] < 25:
        ok = False
        log("  ОШИБКА: пул не набрал ниши (нет разнообразия классов)")
    # тай-брейкер: при равном D выигрывает разреженный граф с большим p
    a_dense = graph_multipartite([5, 5])
    a_sparse = graph_path(pn)
    i_dense = {"n": pn, "edges": sum(degrees(a_dense)) // 2, "connected": True,
               "f": 5, "b": 10, "p": 1, "deficiency": 0, "score": 0.0}
    i_sparse = {"n": pn, "edges": pn - 1, "connected": True,
                "f": 9, "b": 10, "p": 4, "deficiency": 0, "score": 0.0}
    if not pool.score(i_sparse) > pool.score(i_dense):
        ok = False
        log(f"  ОШИБКА: тай-брейкер не поощряет разреженные с p>=3 "
            f"(sparse={pool.score(i_sparse):.3f} dense={pool.score(i_dense):.3f})")
    else:
        log(f"  тай-брейкер при равном D: sparse(p=4,rho={(pn-1)/45:.2f}) "
            f"{pool.score(i_sparse):.3f} > clique-like(p=1,rho={10/45:.2f}) {pool.score(i_dense):.3f}")

    # ---------- оракул «скрытого маяка» ----------
    log("== оракул маяка: iso => D=+2, мягкий градиент монотонен ==")
    bcon = PlantedBeacon(10, 14, 20261130)
    set_planted(bcon)
    inv_b = evaluate(list(bcon.adj), 10)
    log(f"  маяк n=10 рёбер {bcon.m}: честные f={bcon.ref['f']} b={bcon.ref['b']} "
        f"p={bcon.ref['p']} D={bcon.ref['D']} | оракул D_syn={inv_b['planted']['d_syn']:.3f} "
        f"hit={inv_b['hit']} sha256={bcon.digest}")
    if not (inv_b["hit"] and abs(inv_b["planted"]["d_syn"] - 2.0) < 1e-12):
        ok = False
        log("  ОШИБКА: маяк не даёт D_syn=+2")
    permb = list(range(10))
    random.Random(9).shuffle(permb)
    rel = [0] * 10
    for u, v in edge_pairs(bcon.adj, 10):
        rel[permb[u]] |= 1 << permb[v]
        rel[permb[v]] |= 1 << permb[u]
    inv_r = evaluate(rel, 10)
    if not inv_r["hit"]:
        ok = False
        log("  ОШИБКА: перемаркированная копия маяка не опознана (iso-гейт сломан)")
    else:
        log(f"  перемаркированная копия: D_syn={inv_r['planted']['d_syn']:.3f} hit=True (ok)")
    over = list(bcon.adj)
    for u in range(10):
        for v in range(u + 1, 10):
            if not (over[u] >> v) & 1:
                over[u] |= 1 << v
                over[v] |= 1 << u
                break
        else:
            continue
        break
    inv_o = evaluate(over, 10)
    if inv_o["hit"] or not (inv_o["planted"]["d_syn"] < 2.0):
        ok = False
        log("  ОШИБКА: маяк+ребро не штрафует (<+2)")
    else:
        log(f"  маяк+1 ребро: D_syn={inv_o['planted']['d_syn']:.3f} < 2 (ok)")
    # свойство пика: D_syn >= 2  <=>  граф изоморфен маяку (независимая проверка);
    # в т.ч. на 1-flip соседях — там встречаются РЕБРО-ПОВОРОТЫ, дающие тот же класс
    bad = 0
    hi = 0.0
    iso_nb = 0
    for t in range(40):
        r = random.Random(1500 + t)
        g = repair_connected(mutate(list(bcon.adj), 10, r, 1), 10)
        iv = evaluate(g, 10)
        iso = isomorphic(g, bcon.adj, 10)
        iso_nb += 1 if iso else 0
        if iv["hit"] != iso or (iv["planted"]["d_syn"] >= 2.0 - 1e-9) != iso:
            bad += 1
        if not iso:
            hi = max(hi, iv["planted"]["d_syn"])
    if bad:
        ok = False
        log(f"  ОШИБКА: пик оракула не совпадает с классом изоморфизма ({bad}/40)")
    else:
        log(f"  40 одношаговых соседей: {iso_nb} изоморфны маяку (им и положено D=+2), "
            f"у остальных максимум D_syn={hi:.3f} < 2 (ok)")
    # мягкий градиент: среднее D_syn убывает с числом удалённых рёбер
    def mean_at(k, trials=20):
        vals = []
        for t in range(trials):
            r = random.Random(31 * k + t)
            a = list(bcon.adj)
            e = edge_pairs(a, 10)
            r.shuffle(e)
            rem = 0
            for (u, v) in e:
                a[u] &= ~(1 << v)
                a[v] &= ~(1 << u)
                if not is_connected(a, 10):
                    a[u] |= 1 << v
                    a[v] |= 1 << u
                    continue
                rem += 1
                if rem == k:
                    break
            vals.append(evaluate(a, 10)["planted"]["d_syn"])
        return sum(vals) / len(vals)
    g1, g2, g4, g6 = mean_at(1), mean_at(2), mean_at(4), mean_at(6)
    mono = g1 > g2 > g4 > g6
    log(f"  градиент по расстоянию (маяк минус k рёбер, среднее по 20): "
        f"k=1 {g1:.3f} > k=2 {g2:.3f} > k=4 {g4:.3f} > k=6 {g6:.3f} "
        + ("— ok" if mono else "— НАРУШЕН"))
    ok = ok and mono
    rng3 = random.Random(5)
    rnd = evaluate(repair_connected(random_graph(10, rng3, 0.3), 10), 10)
    if not (rnd["planted"]["d_syn"] < g1):
        ok = False
        log("  ОШИБКА: случайный граф не ниже ближайшей оболочки маяка")
    if rnd["planted"]["d_syn"] >= 1.4:
        ok = False
        log("  ОШИБКА: случайный разреженный граф получает слишком высокий D_syn")
    else:
        log(f"  случайный разреженный (p=0.3): D_syn={rnd['planted']['d_syn']:.3f} (низкий, ok)")
    # smoke: оракул не ломает обычный скор (D остаётся в отдельном поле)
    set_planted(None)
    log("  маяк снят: evaluate(K8) score="
        f"{evaluate(graph_complete(8), 8)['score']:.3f} (равен реальному D)")
    log("ИТОГ selftest: " + ("ПРОЙДЕН" if ok else "ЕСТЬ РАСХОЖДЕНИЯ"))
    return 0 if ok else 1


def lean_check(args, log, max_n: int = 6) -> int:
    rng = random.Random(args.seed + 7)
    samples: list[tuple[int, list[int], dict]] = []
    for n in range(5, max_n + 1):
        picks: list[list[int]] = []
        for tag, (k, fn) in NAMED_GRAPHS.items():
            if k == n and len(picks) < 2:
                picks.append(list(fn()))
        while len(picks) < 3:
            g = random_connected(n, rng, extra=rng.randrange(1, n))
            if is_connected(g, n):
                picks.append(g)
        for g in picks:
            inv = evaluate(g, n)
            if inv["exact"]:
                samples.append((n, list(g), inv))
    src = render_lean_checks(samples)
    path = os.path.join(LEAN_DIR, "Wow40Checks.lean")
    with open(path, "w") as f:
        f.write(src)
    ensure_root_import(["Wow40", "Wow40Checks"])
    log(f"сгенерирован {os.path.basename(path)} ({len(samples)} графов, n<=8); "
        f"CC=clang lake build ...")
    t0 = time.time()
    try:
        ok, out = lake_build(["Wow40", "Wow40Checks"], timeout=args.lean_timeout)
    except subprocess.TimeoutExpired:
        log(f"сборка превысила {args.lean_timeout}s — уменьшить число/размер графов")
        return 1
    log(f"сборка {'УСПЕШНА' if ok else 'УПАЛА'} за {time.time()-t0:.1f}s")
    for line in out.splitlines():
        low = line.lower()
        if "error" in low or "axiom" in low or "warning" in low:
            log("  " + line[:220])
    log("sorry в сгенерированном файле: " + ("ЕСТЬ" if not sorry_free(path) else "нет"))
    if "sorryAx" in out:
        log("ВНИМАНИЕ: выведен sorryAx")
    return 0 if ok else 1


def save_counterexample(inv: dict) -> str:
    os.makedirs(RESEARCH, exist_ok=True)
    path = os.path.join(RESEARCH, "wow40_counterexample.json")
    payload = {
        "conjecture": "WOWII Conjecture 40 (WrittenOnTheWallII/GraphConjecture40.lean)",
        "statement": "connected G, 1 < |V|  =>  ceil((p+b+1)/2) <= f",
        "violated_as": "p + b + 1 > 2*f",
        "found_at": time.strftime("%Y-%m-%dT%H:%M:%S%z"),
        "origin": inv.get("origin"),
        "n": inv["n"],
        "edges": inv["edges"],
        "adjacency_masks": [int(x) for x in inv["adj"]],
        "degrees": inv["degrees"],
        "f": inv["f"], "b": inv["b"], "p": inv["p"],
        "lhs_ceil": inv["lhs"], "deficiency": inv["deficiency"],
        "all_exact": inv["exact"],
    }
    with open(path, "w") as f:
        json.dump(payload, f, indent=2)
    return path


def render_pool(rep: dict, log, limit: int = 0) -> None:
    """Таблица пула: видно, что ниши (f, b, p) и плотность рёбер разные."""
    pool = rep.get("pool") or []
    st = rep.get("pool_stats") or {}
    if limit:
        pool = pool[:limit]
    log(f"  пул: записей {st.get('items', len(pool))}, ниш (f,b,p) {st.get('niches')}, "
        f"макс в нише {st.get('max_per_niche')} (cap {st.get('niche_cap')}), "
        f"p>=3 у {st.get('p_ge3')}, рёбра {st.get('edges_min')}..{st.get('edges_max')}, "
        f"density-бакеты {st.get('dens_buckets')}, отклонено {st.get('rejected')}, "
        f"вытеснено {st.get('evicted')}")
    log("  #  n  рёбра  rho    f   b   p    D  score   ниша(f,b,p)")
    for i, e in enumerate(pool):
        log(f"  {i + 1:2d} {e['n']:2d} {e['edges']:5d} {e['rho']:5.3f} {e['f']:3d} "
            f"{e['b']:3d} {e['p']:3d} {e['deficiency']:4d} {e['score']:7.3f}  "
            f"({e['sig'][0]},{e['sig'][1]},{e['sig'][2]})"
            + (f"  МАЯК D_syn=+{e['planted']['d_syn']:.0f}"
               if (e.get("planted") or {}).get("iso") else ""))


def parse_ns(spec: str) -> list[int]:
    if "-" in spec:
        lo, hi = spec.split("-")
        return list(range(int(lo), int(hi) + 1))
    return [int(spec)]


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description="ночной охотник за контрпримером к WOWII #40")
    ap.add_argument("--n", default="12-16", help="размер или диапазон, напр. 12-16")
    ap.add_argument("--time", type=float, default=30.0, help="бюджет секунд на каждый размер")
    ap.add_argument("--seed", type=int, default=20261129)
    ap.add_argument("--binary", default=QBSOLVE_DEFAULT)
    ap.add_argument("--budget-ms", type=int, default=600, dest="budget_ms")
    ap.add_argument("--top-k", type=int, default=6)
    ap.add_argument("--qb-share", type=float, default=0.4)
    ap.add_argument("--max-qb", type=int, default=1000000, dest="max_qb")
    ap.add_argument("--pool", type=int, default=60)
    # --- MAP-Elites (нишевание пула) ---
    ap.add_argument("--niche-cap", type=int, default=2, dest="niche_cap",
                    help="максимум графов с одинаковой сигнатурой (f, b, p) в пуле")
    ap.add_argument("--w-p", type=float, default=0.4, dest="w_p",
                    help="вес тай-брейкера за большое p (p>=3)")
    ap.add_argument("--w-dens", type=float, default=0.4, dest="w_dens",
                    help="вес тай-брейкера за среднюю/малую плотность рёбер")
    ap.add_argument("--w-crowd", type=float, default=0.3, dest="w_crowd",
                    help="штраф за скученность density-бакета при вытеснении из пула")
    ap.add_argument("--niche-target", type=int, default=30, dest="niche_target",
                    help="сколько разных ниш (f,b,p) считаем достаточным для разнообразия")
    ap.add_argument("--pool-print", type=int, default=40, dest="pool_print",
                    help="сколько графов пула кладём в отчёт/таблицу")
    # --- «Скрытый маяк» ---
    ap.add_argument("--planted-test", action="store_true", dest="planted_test",
                    help="подмешать в оракул синтетический граф-исключение (D=+2) и проверить, что охота находит его с нуля")
    ap.add_argument("--planted-n", type=int, default=16, dest="planted_n")
    ap.add_argument("--planted-edges", type=int, default=0, dest="planted_edges",
                    help="рёбер у маяка (0 = случайно из 25..35)")
    ap.add_argument("--planted-seed", type=int, default=-1, dest="planted_seed",
                    help="seed построения маяка (-1 = свежий случайный; в лог идёт только sha256-обязательство)")
    ap.add_argument("--planted-time", type=float, default=60.0, dest="planted_time")
    ap.add_argument("--chain", type=int, default=400,
                    help="длина одной подъёмной цепочки в режиме маяка (оценок)")
    ap.add_argument("--flip-at", type=float, default=1.55, dest="flip_at",
                    help="при каком D_syn включать полный 1-flip скан окрестности")
    ap.add_argument("--seeds", type=int, default=24)
    ap.add_argument("--p-nodes", type=int, default=300000, dest="p_nodes")
    ap.add_argument("--progress-secs", type=float, default=300.0, dest="progress_secs",
                    help="как часто писать строку прогресса с замером скорости (0 = выкл)")
    ap.add_argument("--iters-max", type=int, default=0, dest="iters_max")
    ap.add_argument("--min-n", type=int, default=12, dest="min_n")
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--selftest-graphs", type=int, default=30, dest="selftest_graphs")
    ap.add_argument("--crosscheck", action="store_true", default=None, dest="crosscheck",
                    help="только сверка C-ядра с Python-эталоном + замер скорости")
    ap.add_argument("--no-crosscheck", action="store_false", dest="crosscheck",
                    help="пропустить сверку C/Python внутри --selftest")
    ap.add_argument("--cross-graphs", type=int, default=500, dest="cross_graphs",
                    help="сколько случайных графов сверить (запрошено 500)")
    ap.add_argument("--cross-nmin", type=int, default=10, dest="cross_nmin")
    ap.add_argument("--cross-nmax", type=int, default=18, dest="cross_nmax")
    ap.add_argument("--cross-small-per-n", type=int, default=8, dest="cross_small_per_n",
                    help="графов на каждый малый n (5..8) против полного перебора")
    ap.add_argument("--cross-ref-nodes", type=int, default=4000000, dest="cross_ref_nodes",
                    help="узловой бюджет эталонного Python-калькулятора")
    ap.add_argument("--cross-brute-p-max-n", type=int, default=18, dest="cross_brute_p_max_n")
    ap.add_argument("--cross-state", default=os.path.join(RESEARCH, "wow40_state_17_20.json"),
                    dest="cross_state", help="state со «сложными» графами для сверки")
    ap.add_argument("--cross-time-graphs", type=int, default=12, dest="cross_time_graphs",
                    help="графов на n=20 для замера скорости")
    ap.add_argument("--no-fastlib", action="store_true", dest="no_fastlib",
                    help="принудительно только Python-калькуляторы")
    ap.add_argument("--lean-check", type=int, default=0, metavar="N")
    ap.add_argument("--brute-p-max-n", type=int, default=16,
                    help="до какого n сверять p с полным Held-Karp")
    ap.add_argument("--lean-timeout", type=int, default=1500, dest="lean_timeout")
    ap.add_argument("--ce-lean-timeout", type=int, default=7200, dest="ce_lean_timeout",
                    help="таймаут сборки Wow40Counterexample.lean (ядро, n>=12)")
    ap.add_argument("--no-lean", action="store_true", dest="no_lean")
    ap.add_argument("--stop-on-found", action="store_true", default=True, dest="stop_on_found")
    ap.add_argument("--continue-after-found", action="store_false", dest="stop_on_found")
    ap.add_argument("--state", default=os.path.join(RESEARCH, "wow40_state.json"))
    ap.add_argument("--log", default=os.path.join(WORK, "log_hunt_wow40.txt"))
    ap.add_argument("--no-logfile", action="store_true", dest="no_logfile")
    args = ap.parse_args(argv)

    raw = list(sys.argv[1:]) if argv is None else list(argv)
    if args.planted_test:
        ps = args.planted_seed
        if ps < 0:
            ps = (int(time.time() * 1000) ^ os.getpid()) % 1000003
        pe = args.planted_edges or random.Random(ps).choice([25, 27, 29, 31, 33, 35])
        if not (20 <= pe <= 45):
            pe = 30
        pl = PlantedBeacon(args.planted_n, pe, ps)
        set_planted(pl)
        args.n = str(args.planted_n)
        if "--time" not in raw:
            args.time = args.planted_time
        args.stop_on_found = True
    ns = parse_ns(args.n)
    os.makedirs(WORK, exist_ok=True)
    os.makedirs(RESEARCH, exist_ok=True)
    if args.no_fastlib:
        set_fastlib_off()
    # по умолчанию сверка C/Python идёт внутри --selftest; --crosscheck запускает
    # её отдельно, --no-crosscheck выключает (например для быстрого smoke-прогона)
    do_cross = bool(args.selftest) if args.crosscheck is None else bool(args.crosscheck)
    logf = None if args.no_logfile else open(args.log, "a", buffering=1)

    def log(msg: str) -> None:
        line = f"[{time.strftime('%Y-%m-%d %H:%M:%S')}] {msg}"
        print(line, flush=True)
        if logf:
            logf.write(line + "\n")

    rc = 0
    try:
        if args.selftest:
            rc = selftest(args, log)
            if do_cross:
                rc |= crosscheck_c(args, log)
            if args.lean_check:
                rc |= lean_check(args, log, args.lean_check)
            return rc
        if do_cross:
            rc = crosscheck_c(args, log)
            if args.lean_check:
                rc |= lean_check(args, log, args.lean_check)
            return rc
        if args.lean_check and not args.no_lean:
            rc |= lean_check(args, log, args.lean_check)
        for n in ns:
            args.n = n
            h = Hunter(args, log)
            h.hunt()
            rep = h.report()
            b = rep["best"]
            log(f"n={n}: проверено графов {len(_EVAL_CACHE)} (итераций {rep['iterations']}, "
                f"qbsolve {rep['qbsolve_calls']}/{rep['qbsolve_failures']} отказов, "
                f"неточных {rep['inexact']}), "
                f"движок {rep['engine']}, {rep['eval_ms_avg']} мс/оценку "
                f"(худший {rep['eval_ms_worst']} мс), лучший D = {b['deficiency'] if b else '—'} "
                + (f"(f={b['f']}, b={b['b']}, p={b['p']}, рёбер {b['edges']})" if b else ""))
            if planted() is not None:
                pl = planted()
                hit = h.planted_hit
                log(f"n={n} маяк: {'НАЙДЕН' if hit else 'НЕ найден'} за "
                    + (f"{hit['secs']}s ({hit['evals']} оценок, origin {hit['origin']})"
                       if hit else f"{rep['seconds']}s ({rep['eval_calls']} оценок)"))
                if hit:
                    log(f"  маяк: обязательность sha256 {pl.digest} "
                        f"{'СОВПАЛА' if isomorphic(list(hit['adj']), pl.adj, n) else 'НЕ совпала!'}"
                        f"; честные значения найденного графа f,b,p,D = {tuple(hit['real_fbpD'])}")
                    log(f"  revealed beacon: edges={pl.m} f={pl.ref['f']} b={pl.ref['b']} "
                        f"p={pl.ref['p']} D={pl.ref['D']} (оракул даёт ему D_syn=+2, а не реальное D)")
                render_pool(rep, log)
            rep["counterexample"] = h.counter
            if rep.get("planted") is not None:
                rep["planted"]["found"] = h.planted_hit
            else:
                render_pool(rep, log)
            if args.planted_test:
                with open(args.state, "w") as f:
                    json.dump(rep, f, indent=2, default=str)
                log(f"состояние: {args.state}")
                return 0 if h.planted_hit else 1
            with open(args.state, "w") as f:
                json.dump(rep, f, indent=2, default=str)
            if h.counter:
                p = save_counterexample(h.counter)
                log(f"контрпример сохранён: {p}")
                if not args.no_lean:
                    src = render_lean_counterexample(h.counter)
                    lp = os.path.join(LEAN_DIR, "Wow40Counterexample.lean")
                    with open(lp, "w") as f:
                        f.write(src)
                    ensure_root_import(["Wow40", "Wow40Counterexample"])
                    # ядро на n>=12 считает f/b/p полным перебором подмножеств,
                    # это на порядки дороже чем n<=8: отдельный щедрый таймаут
                    ok, out = lake_build(["Wow40", "Wow40Counterexample"],
                                         timeout=args.ce_lean_timeout)
                    log("lean build: " + ("OK" if ok else "ОШИБКА"))
                    if not ok:
                        for l in out.splitlines()[-30:]:
                            log("  " + l[:250])
                    elif not sorry_free(lp):
                        log("ВНИМАНИЕ: в файле обнаружен sorry")
                return 0
        log("контрпример не найден в рамках бюджета (это ожидаемо: гипотеза "
            "подтверждена перебором до n=11; фронт n>=12 исследовался эвристически)")
        return rc
    finally:
        if logf:
            logf.close()


if __name__ == "__main__":
    sys.exit(main())
