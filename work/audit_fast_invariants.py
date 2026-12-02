#!/usr/bin/env python3
"""Независимый аудит work/fast_invariants.c / .so.

Этот файл НЕ использует калькуляторы из hunt_wow40.py. Эталонные f, b, p
реализованы заново, другими алгоритмами:

  f(G) = max |S|, где G[S] — лес, критерий: |E(S)| == |S| - k(S)
       (число рёбер = вершины минус компоненты). Никакого 2-ядра.
  b(G) = max |S|, где G[S] двудольный, критерий: BFS-раскраска в 2 цвета.
  p(G) = min числа вершинно-непересекающихся простых путей, покрывающих V.
       Критерий «есть ли в G[S] гамильтонов путь» — свой recursive memo-DP,
       семантика заякорена полным перебором перестановок для n <= 8.

Запуски:
  --stage edge   краевые случаи/сдвиги/память (быстро)
  --stage cross  1000 случайных графов n=8..16 против Python-эталона
  --stage state  графы из wow40_state_17_20.json + замер времени n=17..20
"""
import argparse
import ctypes
import json
import os
import random
import sys
import time
from multiprocessing import Pool

ROOT = "/home/c2412/projects/lean-lab"
SO = os.path.join(ROOT, "work", "fast_invariants.so")

# ============================================================ C-обёртка

_lib = None


def lib():
    global _lib
    if _lib is None:
        l = ctypes.CDLL(SO)
        l.fi_max_n.restype = ctypes.c_int
        l.fi_version.restype = ctypes.c_char_p
        for nm in ("fi_all", "fi_f", "fi_b", "fi_p", "fi_connected",
                   "fi_brute_all", "fi_brute_f", "fi_brute_b", "fi_brute_p",
                   "fi_free"):
            getattr(l, nm).restype = ctypes.c_int
        _lib = l
    return _lib


def cbuf(adj, n):
    return (ctypes.c_uint32 * max(n, 1))(*[int(a) & 0xFFFFFFFF for a in adj[:n]])


def c_tri(adj, n):
    """(f,b,p) из fi_all с node_limit=0 — ровно как вызывает hunt_wow40."""
    L = lib()
    f, b, p = ctypes.c_int(-9), ctypes.c_int(-9), ctypes.c_int(-9)
    rc = L.fi_all(n, cbuf(adj, n), ctypes.c_longlong(0),
                  ctypes.byref(f), ctypes.byref(b), ctypes.byref(p))
    return rc, f.value, b.value, p.value


def c_brute_tri(adj, n):
    L = lib()
    f, b, p = ctypes.c_int(-9), ctypes.c_int(-9), ctypes.c_int(-9)
    rc = L.fi_brute_all(n, cbuf(adj, n),
                        ctypes.byref(f), ctypes.byref(b), ctypes.byref(p))
    return rc, f.value, b.value, p.value


# ============================================================ свой эталон

def comps(adj, mask):
    """число компонент G[mask] — чистый битовый BFS"""
    c, rest = 0, mask
    while rest:
        c += 1
        fr = rest & -rest
        rest ^= fr
        while fr:
            nb = 0
            r = fr
            while r:
                b = r & -r
                nb |= adj[b.bit_length() - 1]
                r ^= b
            nb &= rest
            rest &= ~nb
            fr = nb
    return c


def edge_count_dp(adj, n):
    """ec[mask] = число рёбер в G[mask] (инкрементально по младшему биту)"""
    size = 1 << n
    ec = [0] * size
    for m in range(1, size):
        b = m & -m
        v = b.bit_length() - 1
        rest = m ^ b
        ec[m] = ec[rest] + (adj[v] & rest).bit_count()
    return ec


def ref_f_b(adj, n):
    """max индукцированный лес / двудольный — перебором всех подмножеств."""
    if n == 0:
        return 0, 0
    size = 1 << n
    ec = edge_count_dp(adj, n)
    best_f = best_b = 1
    for m in range(1, size):
        s = m.bit_count()
        if s <= best_f and s <= best_b:
            continue
        if s > best_f and ec[m] == s - comps(adj, m):
            best_f = s
        if s > best_b and bipartite(adj, m):
            best_b = s
    return best_f, best_b


def bipartite(adj, mask):
    """2-раскраска BFS очередью (свои массивы, не битовые слои)."""
    color = {}
    un = mask
    while un:
        st = un & -un
        root = st.bit_length() - 1
        un ^= st
        color[root] = 0
        q = [root]
        while q:
            v = q.pop(0)
            r = adj[v] & mask
            while r:
                b = r & -r
                u = b.bit_length() - 1
                r ^= b
                if u not in color:
                    color[u] = color[v] ^ 1
                    un &= ~b
                    q.append(u)
                elif color[u] == color[v]:
                    return False
    return True


def hamiltonian_path_sets(adj, n):
    """ham[S]=1 iff в G[S] есть гамильтонов путь. Recursive memo-DP
    hp(mask, v) = «есть путь, начинающийся в v и покрывающий ровно mask»."""
    memo = {}

    def hp(mask, v):
        key = (mask, v)
        got = memo.get(key)
        if got is not None:
            return got
        if mask == (1 << v):
            memo[key] = True
            return True
        rest = mask & ~(1 << v)
        r = adj[v] & rest
        ans = False
        while r:
            b = r & -r
            if hp(rest, b.bit_length() - 1):
                ans = True
                break
            r ^= b
        memo[key] = ans
        return ans

    ham = [False] * (1 << n)
    for m in range(1, 1 << n):
        r = m
        while r:
            b = r & -r
            if hp(m, b.bit_length() - 1):
                ham[m] = True
                break
            r ^= b
    return ham


def ref_p(adj, n, ham=None):
    """p = min разбиений V на множества с гам. путём; DP по подмножествам."""
    if n == 0:
        return 0
    if ham is None:
        ham = hamiltonian_path_sets(adj, n)
    dp = [0] * (1 << n)
    for m in range(1, 1 << n):
        if ham[m]:
            dp[m] = 1
            continue
        h = m & -m
        best = m.bit_count()
        sub = m
        while sub:
            if (sub & h) and ham[sub]:
                cand = 1 + dp[m ^ sub]
                if cand < best:
                    best = cand
                    if best == 2:
                        break
            sub = (sub - 1) & m
        dp[m] = best
    return dp[(1 << n) - 1]


def ref_p_perm(adj, n):
    """Чистейший перебор: все наборы вершин путей — это образы перестановок
    подмножеств; затем точное покрытие минимальным числом. Только n<=9."""
    from itertools import permutations, combinations
    good = set()
    for k in range(1, n + 1):
        for S in combinations(range(n), k):
            if k == 1:
                good.add(S)
                continue
            for perm in permutations(S):
                ok = True
                for i in range(k - 1):
                    if not (adj[perm[i]] >> perm[i + 1]) & 1:
                        ok = False
                        break
                if ok:
                    good.add(S)
                    break
    full = frozenset(range(n))
    good = [frozenset(S) for S in good]
    from functools import lru_cache

    @lru_cache(maxsize=None)
    def rec(rest):
        if not rest:
            return 0
        lo = min(rest)
        best = len(rest)
        for S in good:
            if lo not in S:
                continue
            if not S <= rest:
                continue
            cand = 1 + rec(rest - S)
            if cand < best:
                best = cand
        return best
    return rec(full)


# ============================================================ графы

def rand_graph(n, rng, dens=None):
    d = dens if dens is not None else rng.choice(
        [0.05, 0.1, 0.15, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.85, 0.95, 1.0])
    adj = [0] * n
    for i in range(n):
        for j in range(i + 1, n):
            if rng.random() < d:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    return adj


def rand_connected(n, rng):
    """связный: сначала случайное остовное дерево, затем случайные рёбра"""
    adj = [0] * n
    for v in range(1, n):
        u = rng.randrange(v)
        adj[v] |= 1 << u
        adj[u] |= 1 << v
    extra = rng.randrange(0, 3 * n)
    for _ in range(extra):
        i, j = rng.randrange(n), rng.randrange(n)
        if i != j:
            adj[i] |= 1 << j
            adj[j] |= 1 << i
    if rng.random() < 0.5:  # и иногда удаляем, для разной плотности
        for _ in range(rng.randrange(0, n // 2)):
            i = rng.randrange(n)
            if adj[i]:
                r = adj[i] & -adj[i]
                j = r.bit_length() - 1
                adj[i] &= ~r
                adj[j] &= ~(1 << i)
    return adj


def plan_counts(total=1000):
    """n=8..16; на тяжёлые n меньше графов, всего ровно total."""
    w = {8: 170, 9: 170, 10: 170, 11: 150, 12: 130, 13: 100, 14: 60, 15: 40, 16: 10}
    s = sum(w.values())
    out = {}
    for n, c in w.items():
        out[n] = max(1, round(c * total / s))
    d = total - sum(out.values())
    out[9] += d
    return out


# ============================================================ стадии

def rss_kib():
    with open("/proc/self/status") as f:
        for l in f:
            if l.startswith("VmRSS"):
                return int(l.split()[1])
    return -1


def stage_edge():
    print("== STAGE edge: краевые случаи, сдвиги, rc, память ==")
    L = lib()
    print(f"  version: {L.fi_version().decode()}")
    print(f"  fi_max_n = {L.fi_max_n()}")
    bad = []
    # n за пределами uint32-масок: обязан вернуть -1, а не UB
    for n in (23, 31, 32, 40, -1):
        buf = (ctypes.c_uint32 * 40)(*([0xFFFFFFFF] * 40))
        f, b, p = ctypes.c_int(-9), ctypes.c_int(-9), ctypes.c_int(-9)
        rc = L.fi_all(n, buf, ctypes.c_longlong(0),
                      ctypes.byref(f), ctypes.byref(b), ctypes.byref(p))
        exp = -1 if (n < 0 or n > L.fi_max_n()) else 0
        tag = "ok" if rc == exp else "FAIL"
        print(f"  n={n:3d} rc={rc} (ожидал {exp}) {tag}")
        if rc != exp:
            bad.append(f"n={n} rc={rc}")
    # n=0 и пустой граф
    print(f"  n=0 tri={c_tri([], 0)} (ожидаем rc=0 и f=b=p=0)")
    if c_tri([], 0) != (0, 0, 0, 0):
        bad.append("n=0")
    # мусор в битах >= n и петли -> sanitize обязан обрезать/симметризовать
    a = [(1 << 31) | 1 | 2, (1 << 25) | 1 | 4, 0]
    tri = c_tri(a, 3)
    print(f"  мусор/петли adj={a} -> {tri}; rc==0 и f==3 (лес из 2 рёбер? нет: "
          f"петля срезана)")
    if tri[0] != 0:
        bad.append("garbage bits rc")
    # асимметричная маска = то же ребро
    asy = [0b010, 0b000, 0b000]
    sym = [0b010, 0b001, 0b000]
    print(f"  асимм {c_tri(asy,3)[1:]} vs симм {c_tri(sym,3)[1:]}")
    if c_tri(asy, 3)[1:] != c_tri(sym, 3)[1:]:
        bad.append("asymmetric mismatch")
    # предельные n
    for n in (1, 2, 22):
        adj = [(0 if i == j else 1) for j in range(n) for i in range(n)]
        adj = [0] * n
        for i in range(n):
            for j in range(i + 1, n):
                adj[i] |= 1 << j
                adj[j] |= 1 << i
        tri = c_tri(adj, n)
        exp_f = 2 if n > 1 else 1
        print(f"  K{n}: tri={tri} (ожидаем f={exp_f}, b={2 if n>2 else n}, "
              f"p={n-1 if n>2 else 1})")
        if tri[0] != 0 or tri[1] != exp_f:
            bad.append(f"K{n}")
        br = c_brute_tri(adj, n)
        if br != tri:
            bad.append(f"K{n} fast!=brute {tri} {br}")
    # много вызовов с разными n -> нет роста RSS (утечка Буферов)
    r0 = rss_kib()
    rng = random.Random(7)
    for i in range(400):
        n = 8 + (i % 15)
        c_tri(rand_graph(n, rng), n)
    lib().fi_free()
    r1 = rss_kib()
    for i in range(400):
        n = 8 + (i % 15)
        c_brute_tri(rand_graph(n, rng), n)
    r2 = rss_kib()
    print(f"  RSS: старт {r0} KiB -> после 400 fi_all {r1} KiB -> после 400 "
          f"fi_brute_all {r2} KiB (delta {r2-r0})")
    if r2 - r0 > 120000:
        bad.append(f"RSS рост {r2-r0} KiB — подозрение на утечку")
    print(f"== STAGE edge: {'ЧИСТО' if not bad else 'ПРОБЛЕМЫ: ' + repr(bad)} ==")
    return 0 if not bad else 1


def one_graph(args):
    seed, n, connected = args
    rng = random.Random(seed)
    adj = rand_connected(n, rng) if connected else rand_graph(n, rng)
    rc, f, b, p = c_tri(adj, n)
    if rc != 0:
        return (seed, n, "rc", rc, None, None, adj)
    rf, rb = ref_f_b(adj, n)
    rp = ref_p(adj, n)
    mism = []
    if (f, b, p) != (rf, rb, rp):
        mism = [("f", f, rf), ("b", b, rb), ("p", p, rp)]
    # третья сверка: независимый brute-путь внутри C
    brc, bf, bb, bp = c_brute_tri(adj, n)
    cbs = [] if brc == 0 and (bf, bb, bp) == (rf, rb, rp) else [("cbrute", (bf, bb, bp), (rf, rb, rp))]
    return (seed, n, "ok" if not mism and not cbs else "MISMATCH",
            (f, b, p), (rf, rb, rp), cbs, adj if (mism or cbs) else None)


def stage_cross(total):
    print(f"== STAGE cross: {total} случайных графов n=8..16, свой Python-эталон ==")
    counts = plan_counts(total)
    jobs = []
    s = 1000
    for n, c in sorted(counts.items()):
        for k in range(c):
            jobs.append((s, n, k % 2 == 0))   # чередуем связные/несвязные
            s += 1
    print(f"  план по размерам: {counts}, всего {len(jobs)}")
    t0 = time.time()
    mism = []
    done = 0
    with Pool(6) as pool:
        for res in pool.imap_unordered(one_graph, jobs, chunksize=1):
            done += 1
            if res[2] != "ok":
                mism.append(res)
            if done % 100 == 0:
                print(f"    {done}/{len(jobs)} ({time.time()-t0:.0f}s), "
                      f"расхождений {len(mism)}", flush=True)
    dt = time.time() - t0
    conn = sum(1 for j in jobs if j[2])
    print(f"  готово: {len(jobs)} графов за {dt:.1f}s "
          f"({dt/len(jobs)*1000:.1f} мс/граф эталон+C)")
    print(f"  связных {conn}, несвязных {len(jobs)-conn}")
    print(f"  РАСХОЖДЕНИЙ: {len(mism)}")
    for m in mism[:20]:
        print("   ", m)
    return 0 if not mism else 1


def stage_state(path):
    print(f"== STAGE state: графы из {os.path.basename(path)} ==")
    d = json.load(open(path))
    pool_graphs = d.get("pool") or []
    seen = set()
    graphs = []
    for g in pool_graphs:
        key = (g["n"], tuple(g["adj"]))
        if key not in seen:
            seen.add(key)
            graphs.append(g)
    print(f"  в стейте {len(pool_graphs)} записей, уникальных графов {len(graphs)}, "
          f"распределение по n: "
          f"{sorted({g['n'] for g in graphs})}")
    ns_in = sorted({g['n'] for g in graphs})
    print(f"  внимание: state перезаписывался на каждый размер -> "
          f"множество n в файле = {ns_in}")
    bad = []
    tot_ms = {}
    print("  --- C-ядро vs свой Python-эталон (f,b; p для n<=16) ---")
    for g in graphs:
        n, adj = g["n"], list(g["adj"])
        t0 = time.perf_counter()
        rc, f, b, p = c_tri(adj, n)
        ms = (time.perf_counter() - t0) * 1000
        tot_ms.setdefault(n, []).append(ms)
        brc, bf, bb, bp = c_brute_tri(adj, n)
        rf, rb = ref_f_b(adj, n)
        rp = ref_p(adj, n) if n <= 16 else None
        line = (f"  n={n} e={g['edges']:3d} C=({f},{b},{p}) "
                f"Cbrute=({bf},{bb},{bp}) py=({rf},{rb},{rp}) "
                f"старый_стейт=({g['f']},{g['b']},{g['p']},exact={g['exact']}) "
                f"{ms:.2f}мс")
        if rc or f != rf or b != rb or (f, b, p) != (bf, bb, bp):
            bad.append(line)
            line += "  <<< РАСХОЖДЕНИЕ"
        if rp is not None and p != rp:
            bad.append(line + "  <<< p расходится с py")
        if f < 2:
            bad.append(line + "  <<< f < 2")
        print(line + ("" if not bad else ""), flush=True)
    # замер средней скорости на n=17..20: графы стейта + генерация той же сложности
    print("  --- средний ход времени по размерам (только fi_all, без эталона) ---")
    rng = random.Random(4242)
    timing = {}
    for n in (17, 18, 19, 20):
        samples = [list(g["adj"]) for g in graphs if g["n"] == n]
        # добавляем плотные/сложные графы того же n, чтобы выборка была репрезентативна
        while len(samples) < 12:
            samples.append(rand_connected(n, rng))
        ms = []
        for adj in samples:
            t0 = time.perf_counter()
            rc, f, b, p = c_tri(adj, n)
            ms.append((time.perf_counter() - t0) * 1000)
            if rc or f != ref_f_b(adj, n)[0]:
                bad.append(f"timing n={n} rc/f mismatch {rc} {f}")
        timing[n] = ms
        print(f"  n={n}: {len(ms)} графов, среднее {sum(ms)/len(ms):.2f} мс/граф, "
              f"медиана {sorted(ms)[len(ms)//2]:.2f}, max {max(ms):.2f}")
    print(f"== STAGE state: расхождений/нарушений {len(bad)} ==")
    for x in bad[:20]:
        print("  !!", x)
    json.dump({"per_graph_ms": {str(k): v for k, v in timing.items()},
               "bad": bad}, open(os.path.join(ROOT, "work", "tmp",
               "audit_state_timing.json"), "w"), indent=1)
    return 0 if not bad else 1


def stage_anchor():
    """заякорить семантику p: перестановочный полный перебор vs мой DP vs C"""
    print("== STAGE anchor: p перестановками (n<=8) vs C ==")
    rng = random.Random(11)
    bad = 0
    for n in range(1, 9):
        for k in range(12):
            adj = rand_graph(n, rng, dens=rng.choice([0.2, 0.4, 0.7, 1.0]))
            rc, f, b, p = c_tri(adj, n)
            pp = ref_p_perm(adj, n)
            pdp = ref_p(adj, n)
            if (p, pdp) != (pp, pp):
                bad += 1
                print(f"  РАСХОЖДЕНИЕ n={n} #{k}: C={p} myDP={pdp} perm={pp}")
    print(f"== anchor: расхождений {bad} (96 графов n=1..8) ==")
    return 0 if bad == 0 else 1


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--stage", default="edge")
    ap.add_argument("--total", type=int, default=1000)
    ap.add_argument("--state", default=os.path.join(
        ROOT, "work", "research", "wow40_state_17_20.json"))
    a = ap.parse_args()
    if a.stage == "edge":
        return stage_edge()
    if a.stage == "anchor":
        return stage_anchor()
    if a.stage == "cross":
        return stage_cross(a.total)
    if a.stage == "state":
        return stage_state(a.state)
    return 2


if __name__ == "__main__":
    sys.exit(main())
