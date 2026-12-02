#!/usr/bin/env python3
"""Поверка fi_in2ec (v12): ребро лежит в МИНИМАЛЬНОМ 2-рёберном разрезе
<=> e не мост G и существует f != e, тоже не мост, с G-{e,f} несвязен."""
import ctypes, random, sys

LIB = sys.argv[1] if len(sys.argv) > 1 else 'work/tmp/build/fi_v12.so'
KRI_WORDS = 4
NOEDGE = -999999


def pair_idx(n, u, v):
    if u > v:
        u, v = v, u
    return u * n - u * (u + 1) // 2 + (v - u) - 1


lib = ctypes.CDLL(LIB)
lib.fi_multi_version.restype = ctypes.c_int
lib.fi_in2ec.argtypes = [ctypes.c_int, ctypes.POINTER(ctypes.c_uint32),
                         ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
                         ctypes.POINTER(ctypes.c_uint64)]
lib.fi_in2ec.restype = ctypes.c_int


def c_in2ec(n, adj):
    A = (ctypes.c_uint32 * 22)(*adj)
    m = ctypes.c_int()
    c = ctypes.c_int()
    cov = (ctypes.c_uint64 * KRI_WORDS)()
    if lib.fi_in2ec(n, A, ctypes.byref(m), ctypes.byref(c), cov) != 0:
        return None
    edges = [(u, v) for u in range(n) for v in range(u + 1, n) if (adj[u] >> v) & 1]
    out = set()
    for (u, v) in edges:
        p = pair_idx(n, u, v)
        if (cov[p >> 6] >> (p & 63)) & 1:
            out.add((u, v))
    return m.value, c.value, out


def edges_of(n, adj):
    return [(u, v) for u in range(n) for v in range(u + 1, n) if (adj[u] >> v) & 1]


def comps(n, a, mask):
    seen = 0
    c = 0
    r = mask
    while r:
        lb = r & -r
        v = lb.bit_length() - 1
        if not (seen >> v) & 1:
            c += 1
            st = lb
            seen |= lb
            while st:
                b = st & -st
                st ^= b
                u = b.bit_length() - 1
                nb = a[u] & mask & ~seen
                seen |= nb
                st |= nb
        r &= (r - 1)
    return c


def ref(n, adj):
    # Честное (работает и для несвязных G) определение:
    # e лежит в минимальном 2-рёберном разрезе <=> e не мост и есть не-мост f,
    # увеличивающий число компонент: c(G-{e,f}) > c(G).
    full = (1 << n) - 1
    es = edges_of(n, adj)
    c0 = comps(n, adj, full)
    bridges = set()
    for (u, v) in es:
        a = list(adj)
        a[u] &= ~(1 << v)
        a[v] &= ~(1 << u)
        if comps(n, a, full) > c0:
            bridges.add((u, v))
    out = set()
    for (u, v) in es:
        if (u, v) in bridges:
            continue
        for (x, y) in es:
            if (x, y) == (u, v) or (x, y) in bridges:
                continue
            a = list(adj)
            a[u] &= ~(1 << v)
            a[v] &= ~(1 << u)
            a[x] &= ~(1 << y)
            a[y] &= ~(1 << x)
            if comps(n, a, full) > c0:
                out.add((u, v))
                break
    return out


def main():
    rng = random.Random(20261202)
    cases = []
    for n in range(1, 6):
        tot = n * (n - 1) // 2
        for mask in range(1 << tot):
            adj = [0] * n
            i = 0
            for u in range(n):
                for v in range(u + 1, n):
                    if (mask >> i) & 1:
                        adj[u] |= 1 << v
                        adj[v] |= 1 << u
                    i += 1
            cases.append((n, adj))
    for _ in range(1500):
        n = rng.randint(5, 9)
        p = rng.choice([0.2, 0.3, 0.45, 0.7])
        adj = [0] * n
        for u in range(n):
            for v in range(u + 1, n):
                if rng.random() < p:
                    adj[u] |= 1 << v
                    adj[v] |= 1 << u
        cases.append((n, adj))
    bad = 0
    for (n, adj) in cases:
        r = c_in2ec(n, adj)
        if r is None:
            bad += 1
            continue
        m, c, out = r
        ref_set = ref(n, adj)
        if out != ref_set or c != len(out):
            bad += 1
            if bad < 6:
                print('!!', n, adj, sorted(out), sorted(ref_set), c)
    print('версия', lib.fi_multi_version(), '| сверено', len(cases), '| расхождений', bad)
    # структурные контрольные значения
    n = 10
    adj = [0] * n
    for i in range(n):
        adj[i] |= 1 << ((i + 1) % n)
        adj[i] |= 1 << ((i - 1) % n)
    print('C10 ->', c_in2ec(n, adj)[:2], '(ожидаем cnt=10)')
    adj4 = [7 ^ (1 << i) for i in range(4)]
    print('K4  ->', c_in2ec(4, adj4)[:2], '(ожидаем cnt=0)')
    return 0 if bad == 0 else 1


if __name__ == '__main__':
    sys.exit(main())
