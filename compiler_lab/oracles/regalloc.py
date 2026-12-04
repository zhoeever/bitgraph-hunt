"""ctypes bridge to compiler_lab/oracles/chordal_regalloc.so.

Single place that knows the C ABI: struct layouts, signatures, adjacency
packing.  Theorem scripts and tests import this and never touch ctypes.

Auto-builds the shared object when it is missing or older than the source, so a
fresh clone needs only `python3 compiler_lab/theorems/t01_...py`.

    cc -O3 -march=native -std=c11 -fPIC -shared -o chordal_regalloc.so chordal_regalloc.c
"""

from __future__ import annotations

import ctypes
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(HERE, "chordal_regalloc.c")
# CR_ORACLE_SO points the bridge at an alternative build (e.g. the ASan/UBSan
# object produced by oracles/build_sanitized.sh); the default stays the plain -O3 .so.
LIB = os.environ.get("CR_ORACLE_SO") or os.path.join(HERE, "chordal_regalloc.so")

CR_MAXN = 20
MODE_EXHAUSTIVE = 0
MODE_CONSTRUCTIVE = 1
TASK_T01 = 1
TASK_T02 = 2
TASK_T01B = 3
SPILL = -1000

_BUILD = ["cc", "-O3", "-march=native", "-std=c11", "-fPIC", "-shared",
          "-Wall", "-Wextra", "-o", LIB, SRC]


def ensure_built(verbose: bool = False) -> str:
    """Compile the oracle if needed.  Returns the path to the .so."""
    if os.path.exists(LIB) and os.path.getmtime(LIB) >= os.path.getmtime(SRC):
        return LIB
    if verbose:
        print("[build] " + " ".join(_BUILD), file=sys.stderr)
    r = subprocess.run(_BUILD, capture_output=True, text=True)
    if r.returncode != 0:
        raise RuntimeError("oracle build failed:\n" + r.stdout + r.stderr)
    return LIB


class CrWitness(ctypes.Structure):
    _fields_ = [
        ("n", ctypes.c_int), ("u", ctypes.c_int), ("v", ctypes.c_int),
        ("k", ctypes.c_int),
        ("chi_g", ctypes.c_int), ("chi_c", ctypes.c_int),
        ("om_g", ctypes.c_int), ("om_c", ctypes.c_int),
        ("deg_union", ctypes.c_int), ("deg_u", ctypes.c_int), ("deg_v", ctypes.c_int),
        ("chord_g", ctypes.c_int), ("chord_c", ctypes.c_int),
        ("briggs_g", ctypes.c_int), ("george_g", ctypes.c_int),
        ("slack", ctypes.c_int), ("strict", ctypes.c_int),
        ("breaks_chordal", ctypes.c_int),
        ("edges", ctypes.c_int),
        ("adj", ctypes.c_uint32 * CR_MAXN),
    ]


class CrStats(ctypes.Structure):
    _fields_ = [
        ("graphs", ctypes.c_longlong), ("chordals", ctypes.c_longlong),
        ("pairs", ctypes.c_longlong), ("chi_calls", ctypes.c_longlong),
        ("constructions", ctypes.c_longlong), ("witnesses", ctypes.c_longlong),
        ("conservative", ctypes.c_longlong),
        ("breaks_chordal", ctypes.c_longlong),
        ("not_chordal", ctypes.c_longlong), ("time_limit_hit", ctypes.c_long),
        ("complete", ctypes.c_int), ("secs", ctypes.c_double),
    ]


class CrCert(ctypes.Structure):
    _fields_ = [
        ("exh_graphs", ctypes.c_longlong), ("exh_chordal", ctypes.c_longlong),
        ("con_leaves", ctypes.c_longlong), ("con_not_chordal", ctypes.c_longlong),
        ("exh_classes", ctypes.c_longlong), ("con_classes", ctypes.c_longlong),
        ("shared_classes", ctypes.c_longlong), ("missed_classes", ctypes.c_longlong),
        ("extra_classes", ctypes.c_longlong),
        ("complete", ctypes.c_int), ("secs", ctypes.c_double),
    ]


_U32P = ctypes.POINTER(ctypes.c_uint32)
_IP = ctypes.POINTER(ctypes.c_int)
_LL = ctypes.c_longlong
_D = ctypes.c_double


def masks(edges, n):
    """list of (u,v) pairs -> uint32 adjacency row list"""
    a = [0] * n
    for u, v in edges:
        if u == v:
            raise ValueError("loop")
        a[u] |= 1 << v
        a[v] |= 1 << u
    return a


def to_list(adj, n):
    return [int(adj[i]) for i in range(n)]


def edges_of(adj, n):
    e = []
    for i in range(n):
        m = adj[i]
        while m:
            b = (m & -m).bit_length() - 1
            if b > i:
                e.append((i, b))
            m &= m - 1
    return e


class Oracle:
    """Thin, typed wrapper.  Every method mirrors one exported C function."""

    def __init__(self, path: str | None = None):
        ensure_built()
        self.lib = ctypes.CDLL(path or LIB)
        L = self.lib
        L.cr_version.restype = ctypes.c_char_p
        L.cr_version.argtypes = []
        L.cr_max_n.restype = ctypes.c_int
        L.cr_max_n.argtypes = []
        for name, res, args in [
            ("cr_check", ctypes.c_int, [_U32P, ctypes.c_int]),
            ("cr_edge_count", ctypes.c_int, [_U32P, ctypes.c_int]),
            ("cr_is_connected", ctypes.c_int, [_U32P, ctypes.c_int]),
            ("cr_degeneracy", ctypes.c_int, [_U32P, ctypes.c_int]),
            ("cr_chordal", ctypes.c_int, [_U32P, ctypes.c_int, _IP]),
            ("cr_is_peo", ctypes.c_int, [_U32P, ctypes.c_int, _IP]),
            ("cr_is_peo_identity", ctypes.c_int, [_U32P, ctypes.c_int]),
            ("cr_lexbsf", ctypes.c_int, [_U32P, ctypes.c_int, _IP]),
            ("cr_maxclique", ctypes.c_int, [_U32P, ctypes.c_int]),
            ("cr_chi", ctypes.c_int, [_U32P, ctypes.c_int, ctypes.POINTER(_LL)]),
            ("cr_chi_leq", ctypes.c_int, [_U32P, ctypes.c_int, ctypes.c_int,
                                          ctypes.POINTER(_LL)]),
            ("cr_color_exact", ctypes.c_int, [_U32P, ctypes.c_int, _IP]),
            ("cr_greedy_ord", ctypes.c_int, [_U32P, ctypes.c_int, _IP, _IP]),
            ("cr_greedy_peo", ctypes.c_int, [_U32P, ctypes.c_int, _IP, _IP]),
            ("cr_contract", ctypes.c_int, [_U32P, ctypes.c_int, ctypes.c_int,
                                           ctypes.c_int, _U32P]),
            ("cr_deg_union", ctypes.c_int, [_U32P, ctypes.c_int, ctypes.c_int,
                                            ctypes.c_int]),
            ("cr_briggs_ok", ctypes.c_int, [_U32P, ctypes.c_int, ctypes.c_int,
                                            ctypes.c_int, ctypes.c_int]),
            ("cr_george_ok", ctypes.c_int, [_U32P, ctypes.c_int, ctypes.c_int,
                                            ctypes.c_int, ctypes.c_int]),
            ("cr_min_spill", ctypes.c_int, [_U32P, ctypes.c_int, ctypes.c_int,
                                            _D, _U32P, ctypes.POINTER(_LL)]),
            ("cr_spill_greedy", ctypes.c_int, [_U32P, ctypes.c_int, ctypes.c_int,
                                               _IP, _IP]),
            ("cr_canon64", ctypes.c_int, [_U32P, ctypes.c_int,
                                          ctypes.POINTER(ctypes.c_uint64)]),
            ("cr_canon_pair64", ctypes.c_int, [_U32P, ctypes.c_int, ctypes.c_int,
                                               ctypes.c_int,
                                               ctypes.POINTER(ctypes.c_uint64)]),
            ("cr_verdict", ctypes.c_int, [_U32P, ctypes.c_int, ctypes.c_int,
                                          ctypes.c_int, ctypes.c_int, ctypes.c_int,
                                          ctypes.POINTER(CrWitness),
                                          ctypes.POINTER(_LL)]),
            ("cr_scan", ctypes.c_int, [ctypes.c_int, ctypes.c_int, ctypes.c_int,
                                       ctypes.c_int, ctypes.c_int, ctypes.c_int,
                                       ctypes.c_int, _D, ctypes.POINTER(CrWitness),
                                       ctypes.POINTER(CrStats)]),
            ("cr_gen_certify", ctypes.c_int, [ctypes.c_int, _U32P, _U32P,
                                              ctypes.c_int, ctypes.POINTER(CrCert)]),
        ]:
            f = getattr(L, name)
            f.restype = res
            f.argtypes = args
        self._arr = (ctypes.c_uint32 * CR_MAXN)

    # ---------------------------------------------------------- packing
    def A(self, adj, n=None):
        """python list of masks -> C array.

        The buffer is CR_MAXN wide by contract; an oversized n is still passed
        through so that the C-side range check, not Python, rejects it.
        """
        n = n or len(adj)
        a = self._arr()
        for i in range(min(n, CR_MAXN)):
            a[i] = adj[i]
        return a

    def O(self, n):
        return self._arr()

    # ------------------------------------------------------------ calls
    def version(self):
        return self.lib.cr_version().decode()

    def check(self, adj, n=None):
        return self.lib.cr_check(self.A(adj, n), n or len(adj))

    def chordal(self, adj, n=None):
        n = n or len(adj)
        return self.lib.cr_chordal(self.A(adj, n), n, None)

    def peo(self, adj, n=None):
        """(is_chordal, order) - order valid only when is_chordal == 1"""
        n = n or len(adj)
        o = (ctypes.c_int * CR_MAXN)()
        r = self.lib.cr_chordal(self.A(adj, n), n, o)
        return r, ([o[i] for i in range(n)] if r == 1 else [])

    def maxclique(self, adj, n=None):
        n = n or len(adj)
        return self.lib.cr_maxclique(self.A(adj, n), n)

    def chi(self, adj, n=None):
        n = n or len(adj)
        calls = _LL(0)
        return self.lib.cr_chi(self.A(adj, n), n, ctypes.byref(calls)), calls.value

    def chi_leq(self, adj, k, n=None):
        n = n or len(adj)
        calls = _LL(0)
        return self.lib.cr_chi_leq(self.A(adj, n), n, k, ctypes.byref(calls))

    def color_exact(self, adj, n=None):
        n = n or len(adj)
        c = (ctypes.c_int * n)()
        k = self.lib.cr_color_exact(self.A(adj, n), n, c)
        return k, [c[i] for i in range(n)]

    def greedy(self, adj, order, n=None):
        n = n or len(adj)
        o = (ctypes.c_int * n)(*order)
        c = (ctypes.c_int * n)()
        used = self.lib.cr_greedy_ord(self.A(adj, n), n, o, c)
        return used, [c[i] for i in range(n)]

    def greedy_peo(self, adj, n=None):
        n = n or len(adj)
        ch, order = self.peo(adj, n)
        if ch != 1:
            raise ValueError("not chordal")
        c = (ctypes.c_int * n)()
        used = self.lib.cr_greedy_peo(self.A(adj, n), n,
                                      (ctypes.c_int * n)(*order), c)
        return used, [c[i] for i in range(n)]

    def contract(self, adj, u, v, n=None):
        n = n or len(adj)
        out = self.O(n)
        r = self.lib.cr_contract(self.A(adj, n), n, u, v, out)
        if r < 0:
            return r, None
        return r, to_list(out, r)

    def deg_union(self, adj, u, v, n=None):
        n = n or len(adj)
        return self.lib.cr_deg_union(self.A(adj, n), n, u, v)

    def briggs(self, adj, u, v, k, n=None):
        n = n or len(adj)
        return self.lib.cr_briggs_ok(self.A(adj, n), n, u, v, k)

    def george(self, adj, u, v, k, n=None):
        n = n or len(adj)
        return self.lib.cr_george_ok(self.A(adj, n), n, u, v, k)

    def min_spill(self, adj, k, tlimit=0.0, n=None):
        n = n or len(adj)
        mask = ctypes.c_uint32(0)
        calls = _LL(0)
        r = self.lib.cr_min_spill(self.A(adj, n), n, k, _D(tlimit),
                                  ctypes.byref(mask), ctypes.byref(calls))
        return r, mask.value, calls.value

    def spill_greedy(self, adj, k, order, n=None):
        n = n or len(adj)
        c = (ctypes.c_int * n)(*(-1 for _ in range(n)))
        o = (ctypes.c_int * n)(*order)
        s = self.lib.cr_spill_greedy(self.A(adj, n), n, k, o, c)
        return s, [c[i] for i in range(n)]

    def canon(self, adj, n=None):
        n = n or len(adj)
        k = ctypes.c_uint64(0)
        r = self.lib.cr_canon64(self.A(adj, n), n, ctypes.byref(k))
        return r, k.value

    def canon_pair(self, adj, u, v, n=None):
        """exact isomorphism key of the marked graph (G, {u,v}); n <= 8"""
        n = n or len(adj)
        k = ctypes.c_uint64(0)
        r = self.lib.cr_canon_pair64(self.A(adj, n), n, u, v, ctypes.byref(k))
        return r, k.value

    def degeneracy(self, adj, n=None):
        n = n or len(adj)
        return self.lib.cr_degeneracy(self.A(adj, n), n)

    def is_connected(self, adj, n=None):
        n = n or len(adj)
        return self.lib.cr_is_connected(self.A(adj, n), n)

    def verdict(self, adj, u, v, task, kfix=0, n=None):
        n = n or len(adj)
        w = CrWitness()
        calls = _LL(0)
        r = self.lib.cr_verdict(self.A(adj, n), n, u, v, task, kfix,
                                ctypes.byref(w), ctypes.byref(calls))
        return r, w

    def scan(self, mode, n, task, kmin=0, kmax=0, strict_only=0, cap=64,
             time_limit=0.0):
        arr = (CrWitness * cap)() if cap > 0 else None
        st = CrStats()
        r = self.lib.cr_scan(mode, n, task, kmin, kmax, strict_only, cap,
                             _D(time_limit), arr, ctypes.byref(st))
        hits = [arr[i] for i in range(min(cap, st.witnesses))] if arr else []
        return r, st, hits

    def certify(self, n):
        m = n * (n - 1) // 2
        bits = 1 << m
        words = max(1, bits // 32)
        a = (ctypes.c_uint32 * words)()
        b = (ctypes.c_uint32 * words)()
        out = CrCert()
        r = self.lib.cr_gen_certify(n, a, b, words, ctypes.byref(out))
        return r, out


if __name__ == "__main__":
    o = Oracle()
    print(o.version(), "| max n =", o.lib.cr_max_n())
    p4 = masks([(0, 1), (1, 2), (2, 3)], 4)
    print("P4 chordal:", o.chordal(p4), "chi:", o.chi(p4), "canon:", o.canon(p4)[1])
    print("P4 coalesce(0,2):", o.contract(p4, 0, 2))
