#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
fi_reference.py — независимые ЭТАЛОННЫЕ реализации инвариантов для сверки
с work/fast_invariants.so.

Принципы:
  * код пишется «в лоб»: перечисление подмножеств / combinations / полный перебор
    последовательностей — никакой общей логики с C-версией;
  * семантика взята из FormalConjecturesForMathlib (path = наибольший индуцированный
    путь, distEven = ЧИСЛО вершин на чётном расстоянии, secondSmallestDegree — вторая
    по возрастанию степень, vertexConnectivity, triangleCover/Packing, burningNumber,
    totalChromaticNumber, cliqueNum, chromaticNumber, degree, Walk.IsHamiltonian);
  * там, где наивный перебор невозможен (alpha / omega / matching на n > 16),
    используются ДРУГИЕ точные методы: Брон–Кербосх и ранжирование матрицы Татта
    над конечным полем (алгебраический метод — совершенно независимый от blossom).

Все графы — списки битовых масок adj[v] (int), n = len(adj) <= 22.
"""

from __future__ import annotations

import itertools
import random

NEG_INF = -10**9


# ------------------------------------------------------------------ утилиты
def bits(m: int):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b


def mask_of(vs) -> int:
    m = 0
    for v in vs:
        m |= 1 << v
    return m


def full_mask(n: int) -> int:
    return (1 << n) - 1


def degrees(adj, n):
    return [adj[v].bit_count() for v in range(n)]


def comps(adj, mask: int) -> int:
    """число компонент связности в G[mask]"""
    c, rest = 0, mask
    while rest:
        c += 1
        fr = rest & -rest
        rest ^= fr
        while fr:
            nb = 0
            for v in bits(fr):
                nb |= adj[v]
            nb &= rest
            rest ^= nb
            fr = nb
    return c


def edges_in(adj, mask: int) -> int:
    s = 0
    for v in bits(mask):
        s += (adj[v] & mask).bit_count()
    return s // 2


def connected(adj, n) -> bool:
    if n <= 1:
        return True
    return comps(adj, full_mask(n)) == 1


# --------------------------------------------------------- 1. степени/радиусы
def bfs(adj, n, s):
    d = [-1] * n
    d[s] = 0
    q = [s]
    i = 0
    while i < len(q):
        v = q[i]
        i += 1
        for u in bits(adj[v]):
            if d[u] < 0:
                d[u] = d[v] + 1
                q.append(u)
    return d


def dist_stats(adj, n):
    """rad, diam, even_max, ecc_sum, unreachable (bool)"""
    ds = degrees(adj, n)
    sd = sorted(ds)
    out = {
        "min_deg": sd[0] if n else 0,
        "max_deg": sd[-1] if n else 0,
        "sec_deg": sd[1] if n >= 2 else 0,
    }
    rad, diam, emax, esum, bad = 10**9, 0, 0, 0, False
    for v in range(n):
        d = bfs(adj, n, v)
        if any(x < 0 for x in d):
            bad = True
        ecc = max(d)
        if ecc < rad:
            rad = ecc
        if ecc > diam:
            diam = ecc
        esum += ecc
        even = sum(1 for x in d if x >= 0 and x % 2 == 0)
        if even > emax:
            emax = even
    out["rad"] = rad if n else 0
    out["diam"] = diam
    out["even_max"] = emax
    out["ecc_sum"] = esum
    out["unreachable"] = bad
    return out


def has_c4(adj, n) -> bool:
    """есть ли 4-цикл как подграф (не обязательно индуцированный)"""
    for a, b, c, d in itertools.combinations(range(n), 4):
        for p, q, r, s in [
            (a, b, c, d), (a, b, d, c), (a, c, b, d)
        ]:
            if (adj[p] >> q) & 1 and (adj[q] >> r) & 1 and (adj[r] >> s) & 1 and (adj[s] >> p) & 1:
                return True
    return False


# ------------------------------------------------------ 2. независимость/клики
def _bron_kerbosch(adj, n, order_hint=None):
    """точное кликовое число (Брон–Кербосх с пивотом)"""
    best = [0]
    R, P, X = 0, full_mask(n), 0

    def expand(R, P, X):
        if P == 0 and X == 0:
            if R.bit_count() > best[0]:
                best[0] = R.bit_count()
            return
        # пивот: вершина из P|X с максимумом соседей в P
        px = P | X
        piv, pivn = -1, -1
        for v in bits(px):
            c = (adj[v] & P).bit_count()
            if c > pivn:
                piv, pivn = v, c
        cand = P & ~adj[piv] if piv >= 0 else P
        for v in bits(cand):
            expand(R | (1 << v), P & adj[v], X & adj[v])
            P &= ~(1 << v)
            X |= 1 << v

    expand(R, P, X)
    return best[0]


def alpha(adj, n) -> int:
    comp = [full_mask(n) ^ adj[v] ^ (1 << v) for v in range(n)]
    return _bron_kerbosch(comp, n)


def omega(adj, n) -> int:
    return _bron_kerbosch(adj, n)


def subgraph(adj, verts):
    """индуцированный подграф на verts: (sadj, k) с новой нумерацией 0..k-1"""
    idx = {v: i for i, v in enumerate(verts)}
    k = len(verts)
    sadj = [0] * k
    for i, v in enumerate(verts):
        for u in bits(adj[v]):
            if u in idx:
                sadj[i] |= 1 << idx[u]
    return sadj, k


def neigh_alpha(adj, n):
    """(sum_v alpha(G[N(v)]), max_v ...) — для WOWII #133 (l(G) = сумма/n)"""
    s = mx = 0
    for v in range(n):
        sadj, k = subgraph(adj, list(bits(adj[v])))
        a = alpha(sadj, k) if k else 0
        s += a
        if a > mx:
            mx = a
    return s, mx


# ------------------------------------------------------------- 3. паросочетание
def matching_dp(adj, n) -> int:
    """точный перебор по подмножествам (n <= 18)"""
    from functools import lru_cache

    @lru_cache(maxsize=None)
    def go(m):
        if m == 0:
            return 0
        v = (m & -m).bit_length() - 1
        rest = m ^ (1 << v)
        best = go(rest)
        cand = adj[v] & rest
        for u in bits(cand):
            val = 1 + go(rest & ~(1 << u))
            if val > best:
                best = val
        return best

    return go(full_mask(n))


def matching_tutte(adj, n, trials=4, rng=None) -> int:
    """алгебраический эталон: rang(косой матрицы Татта) = 2 * nu(G)"""
    rng = rng or random.Random(0xC0FFEE)
    P = (1 << 61) - 1
    res = []
    for _ in range(trials):
        M = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in bits(adj[i]):
                if j > i:
                    w = rng.randrange(1, P)
                    M[i][j] = w
                    M[j][i] = (-w) % P
        # Гаусс над GF(P)
        A = [row[:] for row in M]
        rank = 0
        for col in range(n):
            piv = -1
            for r in range(rank, n):
                if A[r][col] % P:
                    piv = r
                    break
            if piv < 0:
                continue
            A[rank], A[piv] = A[piv], A[rank]
            inv = pow(A[rank][col], P - 2, P)
            A[rank] = [(x * inv) % P for x in A[rank]]
            for r in range(n):
                if r != rank and A[r][col]:
                    f = A[r][col]
                    A[r] = [(a - f * b) % P for a, b in zip(A[r], A[rank])]
            rank += 1
        res.append(rank // 2)
    return max(set(res), key=res.count) if len(set(res)) > 1 else res[0]


def matching(adj, n) -> int:
    return matching_dp(adj, n) if n <= 18 else matching_tutte(adj, n)


# --------------------------------- 4. наибольшие индуцированные путь / дерево
def _induced_ok(adj, vs, path_mode) -> bool:
    k = len(vs)
    if k == 0:
        return False
    m = mask_of(vs)
    if edges_in(adj, m) != k - 1:
        return False
    if comps(adj, m) != 1:
        return False
    if path_mode:
        for v in vs:
            if (adj[v] & m).bit_count() > 2:
                return False
    return True


def induced_max(adj, n, path_mode, cap=4_000_000):
    """наибольшее |S|, где G[S] — путь (path_mode) / дерево"""
    work = 0
    for k in range(n, 0, -1):
        for vs in itertools.combinations(range(n), k):
            work += 1
            if work > cap:
                return None
            if _induced_ok(adj, vs, path_mode):
                return k
    return 0


def induced_path(adj, n):
    return induced_max(adj, n, True)


def induced_tree(adj, n):
    return induced_max(adj, n, False)


# ------------------------------------------------------- 5. вершинная связность
def vertex_connectivity(adj, n, cap=6_000_000):
    if n <= 1:
        return 0
    if comps(adj, full_mask(n)) > 1:
        return 0
    work = 0
    for s in range(0, n):
        if s == n - 1:
            return s
        for S in itertools.combinations(range(n), s):
            work += 1
            if work > cap:
                return None
            R = full_mask(n) ^ mask_of(S)
            if R.bit_count() >= 2 and comps(adj, R) > 1:
                return s
    return n - 1


# ------------------------------------------------------- 6. Гам. путь и циклы
def ham_path(adj, n) -> bool:
    """существует ли гамильтонов путь (DFS с рубкой)"""
    if n <= 1:
        return True
    seen = set()

    def go(v, m):
        if m == full_mask(n):
            return True
        key = (v, m)
        if key in seen:
            return False
        seen.add(key)
        for u in bits(adj[v] & ~m):
            if go(u, m | (1 << u)):
                return True
        return False

    for s in range(n):
        if go(s, 1 << s):
            return True
    return False


def hc_count(adj, n, cap=8) -> int:
    """число различных (по множеству рёбер) гамильтоновых циклов.

    Каждый цикл проходит вершину 0 и учитывается дважды (два обхода), поэтому
    искомое число = найденных обходов // 2. Возвращает cap+1 как маркер
    «больше cap» (точные значения выше cap не нужны)."""
    if n < 3:
        return 0
    cnt = [0]
    stop = 2 * (cap + 1)

    def go(v, m, length):
        if cnt[0] >= stop:
            return
        if length == n:
            if adj[v] & 1:
                cnt[0] += 1
            return
        for u in bits(adj[v] & ~m):
            go(u, m | (1 << u), length + 1)
            if cnt[0] >= stop:
                return

    for u in bits(adj[0]):
        go(u, 1 | (1 << u), 2)
    return cnt[0] // 2


# ------------------------------------------------------- 7. раскраски
def chromatic(adj, n) -> int:
    """точное хроматическое число: канонический возвратный поиск k-раскраски"""
    order = sorted(range(n), key=lambda v: -adj[v].bit_count())

    def k_colorable(k):
        col = [-1] * n

        def go(i, used):
            if i == n:
                return True
            v = order[i]
            forb = 0
            for u in bits(adj[v]):
                if col[u] >= 0:
                    forb |= 1 << col[u]
            hi = min(used, k - 1)
            for c in range(hi + 1):
                if (forb >> c) & 1:
                    continue
                col[v] = c
                if go(i + 1, min(k, used + 1)):
                    return True
                col[v] = -1
            return False

        return go(0, 1)

    k = 1
    while k <= n:
        if k_colorable(k):
            return k
        k += 1
    return n


def total_graph(adj, n):
    """T(G): вершины = V ∪ E, рёбра = смежность/инцидентность/пересечение"""
    eds = [(i, j) for i in range(n) for j in bits(adj[i]) if j > i]
    items = list(range(n)) + [n + e for e in range(len(eds))]
    tadj = [0] * len(items)

    def conflict(a, b):
        if a == b:
            return False
        an, bn = a < n, b < n
        if an and bn:
            return bool((adj[a] >> b) & 1)
        if an and not bn:
            u, v = eds[b - n]
            return a == u or a == v
        if bn and not an:
            u, v = eds[a - n]
            return b == u or b == v
        ea, eb = eds[a - n], eds[b - n]
        return bool({ea[0], ea[1]} & {eb[0], eb[1]})

    for a in range(len(items)):
        for b in range(a + 1, len(items)):
            if conflict(a, b):
                tadj[a] |= 1 << b
                tadj[b] |= 1 << a
    return tadj, len(items)


def total_chromatic(adj, n) -> int:
    tadj, k = total_graph(adj, n)
    if k == 0:
        return 0
    return chromatic(tadj, k)


# ------------------------------------------------------------- 8. треугольники
def triangles(adj, n):
    tri = []
    for i in range(n):
        for j in bits(adj[i]):
            if j <= i:
                continue
            common = adj[i] & adj[j] & ~((1 << (i + 1)) - 1)
            for k in bits(common):
                tri.append((i, j, k))
    return tri


def tau3(adj, n, cap=8_000_000):
    """минимум рёбер, встречающих каждый треугольник"""
    tri = triangles(adj, n)
    if not tri:
        return 0
    edge_id = {}
    for t in tri:
        for a, b in ((t[0], t[1]), (t[1], t[2]), (t[0], t[2])):
            e = (min(a, b), max(a, b))
            edge_id.setdefault(e, len(edge_id))
    tsets = []
    for t in tri:
        tsets.append(mask_of([edge_id[(min(a, b), max(a, b))]
                             for a, b in ((t[0], t[1]), (t[1], t[2]), (t[0], t[2]))]))
    ne = len(edge_id)
    uncovered = full_mask(len(tri))

    best = [ne]
    work = [0]

    def go2(chosen, unm):
        """перебор: первое ещё не покрытое множество треугольников, ветка по его 3 рёбрам"""
        if unm == 0:
            best[0] = min(best[0], chosen)
            return
        if chosen >= best[0]:
            return
        work[0] += 1
        if work[0] > cap:
            return
        t = (unm & -unm).bit_length() - 1
        for e in bits(tsets[t]):
            covered_by_e = mask_of([u for u in range(len(tri)) if (tsets[u] >> e) & 1])
            go2(chosen + 1, unm & ~covered_by_e)

    go2(0, uncovered)
    return best[0] if best[0] <= ne else None


def nu3(adj, n):
    """максимум попарно рёберно-непересекающихся треугольников"""
    tri = triangles(adj, n)
    if not tri:
        return 0
    emask = []
    for t in tri:
        em = 0
        for idx, (a, b) in enumerate(((t[0], t[1]), (t[1], t[2]), (t[0], t[2]))):
            e = (min(a, b), max(a, b))
            em |= 1 << e[0] * n + e[1]
        emask.append(em)
    best = [0]

    def go(i, used, cnt):
        if cnt + (len(tri) - i) <= best[0]:
            return
        if i == len(tri):
            if cnt > best[0]:
                best[0] = cnt
            return
        if emask[i] & used:
            go(i + 1, used, cnt)
        else:
            go(i + 1, used | emask[i], cnt + 1)
            go(i + 1, used, cnt)

    go(0, 0, 0)
    return best[0]


# ------------------------------------------------------------- 9. число сжигания
def ball(adj, n, s, r):
    m = 1 << s
    fr = m
    for _ in range(r):
        nb = 0
        for v in bits(fr):
            nb |= adj[v]
        nb &= ~m
        m |= nb
        fr = nb
    return m


def burning_number(adj, n, cap=2_000_000):
    """точный burningNumber(G): минимум k, где последовательность из k вершин сжигает G"""
    if n == 0:
        return 0
    for k in range(1, n + 1):
        work = 0
        for seq in itertools.permutations(range(n), k):
            work += 1
            if work > cap:
                return None
            cov = 0
            for i, v in enumerate(seq):
                cov |= ball(adj, n, v, k - 1 - i)
                if cov == full_mask(n):
                    return k
        # permutations(n,k) < n^k; добавим «повторные» ходы — они доминируются,
        # поэтому перебор инъективных последовательностей точен
    return n


# ---------------------------------------------------- 10. циклы кратной длины
def cycle_lengths(adj, n, cap=300_000):
    # cap ~ 1s чистого Python: перебор всех простых циклов экспоненциален,
    # при исчерпании возвращаем None (значит «не проверяли», а не «не совпало»).
    # C-оракул на тех же графах сам выставляет exact=0, так что покрытие не теряется.
    """множество длин простых циклов (канонизация: минимальная вершина цикла)"""
    lens = set()
    work = [0]

    def go(s, v, m, length):
        work[0] += 1
        if work[0] > cap:
            return False
        # замыкание v -> s даёт простой цикл длины `length` (s уже в пути);
        # length == 2 — это не цикл, а тот же ребро туда-обратно
        if length >= 3 and (adj[v] >> s) & 1:
            lens.add(length)
        for u in bits(adj[v] & ~m):
            if u <= s:
                continue
            if not go(s, u, m | (1 << u), length + 1):
                return False
        return True

    for s in range(n):
        if not go(s, s, 1 << s, 1):
            return None
    return lens


def cycle_div_k(adj, n, k):
    lens = cycle_lengths(adj, n)
    if lens is None:
        return None
    return 1 if any(L % k == 0 for L in lens) else 0


# ------------------------------------------------- 11. f / b / p (WOWII #40)
def bipartite(adj, mask) -> bool:
    col = {}
    rest = mask
    while rest:
        st = rest & -rest
        root = st.bit_length() - 1
        rest ^= st
        col[root] = 0
        q = [root]
        i = 0
        while i < len(q):
            v = q[i]
            i += 1
            for u in bits(adj[v] & mask):
                if u not in col:
                    col[u] = col[v] ^ 1
                    rest &= ~(1 << u)
                    q.append(u)
                elif col[u] == col[v]:
                    return False
    return True


def f_b(adj, n):
    """наибольший индуцированный лес и наибольший индуцированный двудольный подграф"""
    if n == 0:
        return 0, 0
    best_f = best_b = 1
    for k in range(n, 1, -1):
        if k <= best_f and k <= best_b:
            break
        for vs in itertools.combinations(range(n), k):
            m = mask_of(vs)
            e = edges_in(adj, m)
            if k > best_f and e == k - comps(adj, m):
                best_f = k
            if k > best_b and bipartite(adj, m):
                best_b = k
            if k <= best_f and k <= best_b:
                break
    return best_f, best_b


def p_cover(adj, n):
    """pathCoverNumber: минимум вершинно-непересекающихся путей, накрывающих V"""
    if n == 0:
        return 0
    N = 1 << n
    ham = [False] * N
    for m in range(1, N):
        # есть ли в G[m] гамильтонов путь
        memo = {}

        def go(v, rest):
            if rest == 0:
                return True
            key = (v, rest)
            r = memo.get(key)
            if r is not None:
                return r
            ok = any(go(u, rest & ~(1 << u)) for u in bits(adj[v] & rest))
            memo[key] = ok
            return ok

        mm = m
        ham[m] = any(go(v, m & ~(1 << v)) for v in bits(mm))
    dp = [NEG_INF] * N
    dp[0] = 0
    for m in range(1, N):
        lo = m & -m
        sub = m
        best = n
        # перебираем подмножества, содержащие минимальную вершину (каждое покрытие
        # можно упорядочить так, что часть с min-вершиной идёт первой)
        while sub:
            if (sub & lo) and ham[sub]:
                v = dp[m ^ sub] + 1
                if v < best:
                    best = v
            sub = (sub - 1) & m
        dp[m] = best
    return dp[N - 1]


# ------------------------------------------------------- генераторы графов
def rand_graph(n, rng, p=0.4):
    adj = [0] * n
    for i in range(n):
        for j in range(i + 1, n):
            if rng.random() < p:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    return adj


def rand_connected(n, rng, p=0.35):
    """случайный связный граф: случайное остовное дерево + случайные рёбра сверху"""
    adj = [0] * n
    for v in range(1, n):
        u = rng.randrange(v)
        adj[v] |= 1 << u
        adj[u] |= 1 << v
    for i in range(n):
        for j in range(i + 1, n):
            if (adj[i] >> j) & 1:
                continue
            if rng.random() < p:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    return adj


def canonical_graphs():
    """структурные графы с известными значениями — дополнительный контроль"""
    out = {}

    def add(name, edges, n):
        adj = [0] * n
        for a, b in edges:
            adj[a] |= 1 << b
            adj[b] |= 1 << a
        out[name] = (n, adj)

    add("K1", [], 1)
    add("K2", [(0, 1)], 2)
    add("K4", [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], 4)
    add("K5", [(i, j) for i in range(5) for j in range(i + 1, 5)], 5)
    add("C5", [(i, (i + 1) % 5) for i in range(5)], 5)
    add("C6", [(i, (i + 1) % 6) for i in range(6)], 6)
    add("P4", [(0, 1), (1, 2), (2, 3)], 4)
    add("star6", [(0, i) for i in range(1, 6)], 6)
    add("K33", [(i, 3 + j) for i in range(3) for j in range(3)], 6)
    add(" Petersen".strip(),
        [(i, (i + 1) % 5) for i in range(5)]
        + [(i, i + 5) for i in range(5)]
        + [(5 + i, 5 + (i + 2) % 5) for i in range(5)], 10)
    add("C4", [(i, (i + 1) % 4) for i in range(4)], 4)
    add("K6", [(i, j) for i in range(6) for j in range(i + 1, 6)], 6)
    add("two_triangles", [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (2, 3)], 6)
    add("diamond", [(0, 1), (1, 2), (2, 0), (1, 3), (3, 2)], 4)
    add("paw", [(0, 1), (1, 2), (2, 0), (2, 3)], 4)
    return out


# ============================ v6: доминирование / zero forcing / насыщение ====
class RefTimeout(Exception):
    pass


class Budget:
    """жёсткий счётчик узлов для эталонного Python-перебора"""

    def __init__(self, limit=6_000_000):
        self.left = limit

    def tick(self, k=1):
        self.left -= k
        if self.left <= 0:
            raise RefTimeout()


def closed_nb(adj, n):
    return [adj[v] | (1 << v) for v in range(n)]


def domination(adj, n, bud=None):
    """gamma(G) — минимум множеств доминирования по возрастанию размера."""
    if n == 0:
        return 0
    N = (1 << n) - 1
    cl = closed_nb(adj, n)
    for k in range(1, n + 1):
        for comb in itertools.combinations(range(n), k):
            if bud:
                bud.tick()
            m = 0
            for v in comb:
                m |= cl[v]
            if m == N:
                return k
    return n


def total_domination(adj, n, bud=None):
    """gamma_t(G); None, если есть изолированная вершина."""
    if n == 0:
        return 0
    if any(adj[v] == 0 for v in range(n)):
        return None
    N = (1 << n) - 1
    for k in range(1, n + 1):
        for comb in itertools.combinations(range(n), k):
            if bud:
                bud.tick()
            m = 0
            for v in comb:
                m |= adj[v]
            if m == N:
                return k
    return n


def indep_domination(adj, n, bud=None):
    """i(G) = минимум максимального независимого множества."""
    if n == 0:
        return 0
    N = (1 << n) - 1
    cl = closed_nb(adj, n)
    for k in range(1, n + 1):
        for comb in itertools.combinations(range(n), k):
            if bud:
                bud.tick()
            m = 0
            for v in comb:
                m |= 1 << v
            indep = all(not (adj[a] >> b) & 1 for a in comb for b in comb if a < b)
            if not indep:
                continue
            cov = 0
            for v in comb:
                cov |= cl[v]
            if cov == N:
                return k
    return n


def zf_closure(adj, n, black):
    """итерации color-change до неподвижной точки"""
    while True:
        prev = black
        white = ((1 << n) - 1) ^ black
        for v in range(n):
            if (black >> v) & 1:
                w = adj[v] & white
                if w and (w & (w - 1)) == 0:
                    black |= w
        if black == prev:
            return black


def zero_forcing(adj, n, bud=None):
    """Z(G) — минимум zero-forcing-множеств по возрастанию размера."""
    if n == 0:
        return 0
    N = (1 << n) - 1
    if not any(adj[v] for v in range(n)):
        return n
    for k in range(1, n + 1):
        for comb in itertools.combinations(range(n), k):
            if bud:
                bud.tick()
            m = 0
            for v in comb:
                m |= 1 << v
            if zf_closure(adj, n, m) == N:
                return k
    return n


def saturation(adj, n, bud=None):
    """s(G) — минимум максимальных паросочетаний (перебором рёберных множеств)."""
    edges = [(i, j) for i in range(n) for j in range(i + 1, n) if (adj[i] >> j) & 1]
    if not edges:
        return 0
    em = [((1 << i) | (1 << j)) for (i, j) in edges]
    for k in range(1, len(edges) + 1):
        for comb in itertools.combinations(range(len(edges)), k):
            if bud:
                bud.tick()
            vm = 0
            ok = True
            for e in comb:
                if vm & em[e]:
                    ok = False
                    break
                vm |= em[e]
            if not ok:
                continue
            # максимальность: каждое ребро пересекает выбранные
            for e in range(len(edges)):
                if not (em[e] & vm):
                    ok = False
                    break
            if ok:
                return k
    return len(edges)


def toughness(adj, n, bud=None):
    """t(G) = min |S| / c(G-S) по всем разрезающим S; None для K1/пустого."""
    if n <= 1:
        return None
    N = (1 << n) - 1
    best = None
    for s in range(N + 1):
        if bud:
            bud.tick()
        rest = N ^ s
        if rest == 0:
            continue
        c = comps(adj, rest)
        if c < 2:
            continue
        k = bin(s).count("1")
        if best is None or k * best[1] < best[0] * c:
            best = (k, c)
    if best is None:
        return None  # клика: t = inf
    from fractions import Fraction
    return Fraction(best[0], best[1])


V6_FUNCS = {
    "dom": domination,
    "tdom": total_domination,
    "iidom": indep_domination,
    "zf": zero_forcing,
    "sat": saturation,
}


def saturation_v2(adj, n, bud=None):
    """s(G) через независимое множество непокрытых вершин:
       M максимально <=> U=V\\V(M) независимо;  s(G) = (n - max|U|)/2.
       Совершённое паросочетание в G-U проверяется рангом матрицы Татта —
       совершенно другой метод, чем ветвление в C-версии."""
    if n == 0:
        return 0
    full = (1 << n) - 1
    for k in range(n, -1, -1):
        if (n - k) & 1:
            continue
        for comb in itertools.combinations(range(n), k):
            if bud:
                bud.tick()
            um = 0
            for v in comb:
                um |= 1 << v
            if any((adj[a] >> b) & 1 for a in comb for b in comb if a < b):
                continue
            rest = full ^ um
            if not rest:
                return 0
            sub = [(adj[v] & rest) if (rest >> v) & 1 else 0 for v in range(n)]
            if matching_tutte(sub, n, trials=3) * 2 != bin(rest).count("1"):
                continue
            return (n - k) // 2
    return n // 2
