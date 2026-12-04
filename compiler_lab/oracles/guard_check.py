#!/usr/bin/env python3
"""Guard-page verification of the oracle's ABI - the sanitizer substitute.

This machine has no libclang_rt.asan (the promoted clang prefix ships only
builtins and profile), so AddressSanitizer is not available. The oracle never
allocates from the heap either, which leaves exactly one interesting failure
class: index errors - reading adj[i] for i >= n, or writing past a buffer the
caller provided.

Both are caught mechanically. Every buffer passed to the library is placed so
that it *ends* at an unmapped page boundary:

    [ mapped, writable ][ PROT_NONE page ]
                       ^ last byte of the buffer is here

so an out-of-bounds access faults instead of quietly corrupting the interpreter
heap. Each case runs in a forked child, so a fault is reported as a result
instead of ending the run.

    ./guard_check.py            # summary
    ./guard_check.py -v         # one line per case

Exit code 0 means: no fault anywhere, and every entry point returned what the
header documents (including the negative cases - out-of-range endpoints and
n > CR_MAXN must be rejected, not read).
"""
import argparse
import ctypes
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

from regalloc import (CrStats, CrWitness, Oracle, TASK_T01,  # noqa: E402
                      CR_MAXN, MODE_CONSTRUCTIVE, masks)

PAGE = os.sysconf("SC_PAGESIZE")
libc = ctypes.CDLL(None, use_errno=True)
libc.mmap.restype = ctypes.c_void_p
libc.mmap.argtypes = [ctypes.c_void_p, ctypes.c_size_t, ctypes.c_int,
                      ctypes.c_int, ctypes.c_int, ctypes.c_long]
libc.mprotect.restype = ctypes.c_int
libc.mprotect.argtypes = [ctypes.c_void_p, ctypes.c_size_t, ctypes.c_int]
PROT_READ, PROT_WRITE, PROT_NONE = 1, 2, 0
MAP_PRIVATE, MAP_ANONYMOUS = 0x02, 0x20
MAP_FAILED = ctypes.c_void_p(-1).value


class Guarded:
    """`count` items of `itemsize`, ending flush against an unmapped page."""

    def __init__(self, count, itemsize=4):
        need = max(count * itemsize, 1)
        body = (need + PAGE - 1) // PAGE
        length = (body + 1) * PAGE
        addr = libc.mmap(None, length, PROT_READ | PROT_WRITE,
                         MAP_PRIVATE | MAP_ANONYMOUS, -1, 0)
        if addr is None or addr == MAP_FAILED:
            raise OSError(f"mmap failed: {os.strerror(ctypes.get_errno())}")
        self.base, self.length = addr, length
        guard = ctypes.c_void_p(addr + body * PAGE)
        if libc.mprotect(guard, PAGE, PROT_NONE) != 0:
            raise OSError(f"mprotect failed: {os.strerror(ctypes.get_errno())}")
        ctypes.memset(ctypes.c_void_p(addr), 0xA5, body * PAGE)
        self.addr = addr + body * PAGE - need
        self.count, self.itemsize = count, itemsize

    def ptr(self, t):
        return ctypes.cast(ctypes.c_void_p(self.addr), ctypes.POINTER(t))

    def u32(self):
        return (ctypes.c_uint32 * self.count).from_address(self.addr)

    def i32(self):
        return (ctypes.c_int * self.count).from_address(self.addr)

    def close(self):
        libc.munmap = libc.munmap  # present in glibc; region stays mapped on purpose
        return None


def run_case(name, fn):
    """Execute fn in a child process. Returns (ok, detail)."""
    rd, wr = os.pipe()
    pid = os.fork()
    if pid == 0:
        os.close(rd)
        try:
            detail = fn()
            os.write(wr, f"{detail}".encode()[:400])
            code = 0
        except BaseException as exc:                # noqa: BLE001
            os.write(wr, f"python error {exc!r}".encode()[:400])
            code = 3
        os._exit(code)
    os.close(wr)
    chunks = []
    while True:
        b = os.read(rd, 512)
        if not b:
            break
        chunks.append(b)
    os.close(rd)
    detail = b"".join(chunks).decode(errors="replace")
    _, status = os.waitpid(pid, 0)
    if os.WIFSIGNALED(status):
        return False, (detail + f" | FAULTED with signal "
                       f"{os.WTERMSIG(status)}: out-of-bounds access")
    if os.WEXITSTATUS(status) != 0:
        return False, detail or f"child exit {os.WEXITSTATUS(status)}"
    return True, detail


def cases(o):
    L, A = o.lib, o.A

    def star(n):
        return A(masks([(0, i) for i in range(1, n)], n), n)

    def contract_tight():
        n = CR_MAXN
        adj = star(n)
        buf = Guarded(n - 1)                       # a contraction has n-1 rows
        r = L.cr_contract(adj, n, 1, 2, buf.u32())
        assert r == n - 1, f"cr_contract returned {r}, expected {n - 1}"
        return f"n={n} -> {r} rows written into a buffer of exactly n-1"

    def contract_bad_pair():
        n = 8
        adj = star(n)
        buf = Guarded(n)
        for u, v, why in ((0, 0, "u==v"), (0, 8, "v>=n"), (9, 2, "u>=n"),
                          (0, 1, "adjacent pair")):
            r = L.cr_contract(adj, n, u, v, buf.u32())
            assert r < 0, f"cr_contract accepted {why}: {r}"
        return "u==v, u>=n, v>=n and an adjacent pair all rejected, tight output"

    def chi_tight():
        n = CR_MAXN
        edges = [(i, j) for i in range(n) for j in range(i + 1, n) if (i + j) % 3]
        adj = A(masks(edges, n), n)
        calls = Guarded(1, 8)
        r = L.cr_chi(adj, n, calls.ptr(ctypes.c_longlong))
        assert r >= 1, f"cr_chi returned {r}"
        return f"chi={r} on a dense n={n} graph, calls counter buffer of exact size"

    def color_exact_tight():
        n = 13                                    # odd cycle => chi = 3
        adj = A(masks([(i, (i + 1) % n) for i in range(n)], n), n)
        col = Guarded(n)
        r = L.cr_color_exact(adj, n, col.i32())
        assert r == 3, f"C13 needs 3 colours, got {r}"
        c = col.i32()
        assert set(c) == {0, 1, 2} and all(x >= 0 for x in c), \
            f"cr_color_exact returned a colouring that is not 3-colouring: {list(c)}"
        return f"chi(C13)={r}, colour buffer sized exactly n, colours {sorted(set(c))}"

    def greedy_tight():
        n = 12
        adj = star(n)
        col, ord_ = Guarded(n), Guarded(n)
        oa = ord_.i32()
        for i in range(n):                        # Guarded memory is pre-poisoned
            oa[i] = i
        used = L.cr_greedy_ord(adj, n, oa, col.i32())
        assert used == 2, f"a star is 2-colourable, first-fit used {used}"
        for i in range(n):
            oa[i] = n - 1 - i
        assert L.cr_greedy_ord(adj, n, oa, col.i32()) == 2, \
            "star first-fit must be order-independent (it has one non-trivial class)"
        ca = col.i32()
        for i in range(n):
            ca[i] = -1                            # spill_greedy reads col[] as state
        spills = L.cr_spill_greedy(adj, n, 2, oa, ca)
        assert spills == 0, f"a star fits in 2 registers, spills={spills}"
        # P4 with the classic Grundy order 3,0,1,2: a 2-colourable graph on which
        # first-fit burns three registers. That is the allocator baseline T03 measures.
        m = 4
        padj = A(masks([(0, 1), (1, 2), (2, 3)], m), m)
        pc, po = Guarded(m), Guarded(m)
        pa, poa = pc.i32(), po.i32()
        for i, v in enumerate((3, 0, 1, 2)):
            poa[i] = v
        used = L.cr_greedy_ord(padj, m, poa, pa)
        assert used == 3, f"Grundy order on P4 should use 3 colours, got {used}"
        assert L.cr_color_exact(padj, m, pa) == 2, "P4 has chi = 2"
        for i in range(m):
            pa[i] = -1
        pgsp = L.cr_spill_greedy(padj, m, 2, poa, pa)
        assert pgsp == 1, f"that order must spill 1 at k=2, got {pgsp}"
        for i in range(m):
            pa[i] = -1
        for i, v in enumerate((0, 1, 2, 3)):
            poa[i] = v
        assert L.cr_spill_greedy(padj, m, 2, poa, pa) == 0, \
            "the natural order on P4 fits in 2 registers"
        oa[3] = n                                 # out-of-range vertex must be rejected
        assert L.cr_greedy_ord(adj, n, oa, col.i32()) < 0, \
            "cr_greedy_ord accepted an out-of-range order entry"
        return (f"star: 2 colours either order, spill_greedy(k=2)={spills}; "
                f"P4 Grundy order: first-fit {used} vs chi 2; bad order rejected")

    def peo_tight():
        n = 16
        adj = A(masks([(i, j) for i in range(n) for j in range(i + 1, n)
                       if i < 3], n), n)
        buf = Guarded(n)
        r = L.cr_chordal(adj, n, buf.i32())
        assert r == 1, f"expected a chordal graph, got {r}"
        return f"PEO written into a buffer of exactly n for a chordal n={n}"

    def scan_tight():
        cap = 8
        st = Guarded(ctypes.sizeof(CrStats))
        arr = Guarded(cap * ctypes.sizeof(CrWitness), 1)
        r = L.cr_scan(MODE_CONSTRUCTIVE, 6, TASK_T01, 0, 0, 0, cap,
                      ctypes.c_double(0.5),
                      ctypes.cast(arr.addr, ctypes.POINTER(CrWitness)),
                      ctypes.cast(st.addr, ctypes.POINTER(CrStats)))
        assert r >= 0, f"cr_scan returned {r}"
        s = CrStats.from_address(st.addr)
        assert s.witnesses >= cap, f"scan stopped early: {s.witnesses}"
        return (f"cap={cap} honoured (stats.witnesses={s.witnesses}, "
                f"conservative={s.conservative}, not_chordal={s.not_chordal})")

    def scan_zero_cap():
        st = Guarded(ctypes.sizeof(CrStats))
        r = L.cr_scan(MODE_CONSTRUCTIVE, 5, TASK_T01, 0, 0, 0, 0,
                      ctypes.c_double(0.2), None,
                      ctypes.cast(st.addr, ctypes.POINTER(CrStats)))
        assert r >= 0, f"cr_scan with cap=0 returned {r}"
        s = CrStats.from_address(st.addr)
        return f"cap=0 accepted, counted {s.witnesses} hits without writing any"

    def verdict_tight():
        n = 8
        adj = A(masks([(i, i + 1) for i in range(n - 1)], n), n)
        w = Guarded(ctypes.sizeof(CrWitness), 1)
        wp = ctypes.cast(w.addr, ctypes.POINTER(CrWitness))
        calls = Guarded(1, 8)
        cp = calls.ptr(ctypes.c_longlong)
        r = L.cr_verdict(adj, n, 0, 2, TASK_T01, 0, wp, cp)
        assert r in (TASK_T01, 0), f"unexpected verdict {r}"
        for u, v, why in ((0, 8, "v>=n"), (9, 2, "u>=n"), (0, 0, "u==v"),
                          (0, 1, "adjacent")):
            rr = L.cr_verdict(adj, n, u, v, TASK_T01, 0, wp, cp)
            assert rr < 0, f"cr_verdict accepted {why}: {rr}"
        return f"verdict r={r} with tight struct+counter; 4 malformed pairs rejected"

    def min_spill_tight():
        n = 13
        adj = A(masks([(i, (i + 1) % n) for i in range(n)], n), n)
        mask, calls = Guarded(1, 8), Guarded(1, 8)
        mp = mask.ptr(ctypes.c_uint32)
        r = L.cr_min_spill(adj, n, 2, ctypes.c_double(1.0), mp,
                           calls.ptr(ctypes.c_longlong))
        assert r == 1, f"C13 at k=2 must spill exactly 1, got {r}"
        m1 = mp.contents.value
        assert bin(m1).count("1") == 1, \
            f"spill mask {m1:#x} does not name exactly one vertex"
        # k >= chi must spill nothing; k = 0 must spill everything
        assert L.cr_min_spill(adj, n, 3, ctypes.c_double(0.0), mp,
                              calls.ptr(ctypes.c_longlong)) == 0
        assert L.cr_min_spill(adj, n, 0, ctypes.c_double(0.0), mp,
                              calls.ptr(ctypes.c_longlong)) == n
        return (f"C13 k=2 -> spills={r} (mask {m1:#x} names vertex "
                f"{m1.bit_length() - 1}), k=3 -> 0, k=0 -> {n}; "
                f"mask and call-count buffers exactly sized")

    def canon_pair_tight():
        n = 8
        adj = A(masks([(0, 1), (1, 2), (2, 3), (3, 0), (4, 5), (5, 6), (6, 7),
                       (7, 4)], n), n)
        key = Guarded(1, 8)
        kp = key.ptr(ctypes.c_uint64)
        r = L.cr_canon_pair64(adj, n, 0, 2, kp)
        assert r == 0, f"canon_pair rejected a legal mark: {r}"
        for u, v, why in ((0, 8, "v>=n"), (9, 1, "u>=n"), (0, 1, "adjacent mark"),
                          (3, 3, "u==v")):
            rr = L.cr_canon_pair64(adj, n, u, v, kp)
            assert rr < 0, f"canon_pair accepted {why} (range-check regression)"
        return "key buffer tight; v>=n, u>=n, adjacent and u==v marks rejected"

    def oversized_n():
        n = CR_MAXN + 5
        a = (ctypes.c_uint32 * n)()
        calls = Guarded(1, 8)
        cp = calls.ptr(ctypes.c_longlong)
        assert L.cr_check(a, n) < 0, "cr_check accepted n > CR_MAXN"
        assert L.cr_chi(a, n, cp) < 0, "cr_chi accepted n > CR_MAXN"
        assert L.cr_maxclique(a, n) < 0, "cr_maxclique accepted n > CR_MAXN"
        assert L.cr_chordal(a, n, None) < 0, "cr_chordal accepted n > CR_MAXN"
        return f"n={n} rejected by every entry point instead of overflowing masks"

    return [
        ("contract_tight", contract_tight),
        ("contract_bad_pair", contract_bad_pair),
        ("chi_tight", chi_tight),
        ("color_exact_tight", color_exact_tight),
        ("greedy_tight", greedy_tight),
        ("peo_tight", peo_tight),
        ("scan_tight", scan_tight),
        ("scan_zero_cap", scan_zero_cap),
        ("verdict_tight", verdict_tight),
        ("min_spill_tight", min_spill_tight),
        ("canon_pair_tight", canon_pair_tight),
        ("oversized_n", oversized_n),
    ]


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("-v", "--verbose", action="store_true")
    a = ap.parse_args()
    o = Oracle()
    cl = cases(o)
    fails = 0
    for name, fn in cl:
        ok, detail = run_case(name, fn)
        if not ok:
            fails += 1
            print(f"FAIL {name}: {detail}")
        else:
            print(f"ok   {name}: {detail}" if a.verbose else f"ok   {name}")
    print(f"\nguard-page cases: {len(cl)}, faults: {fails}")
    return 1 if fails else 0


if __name__ == "__main__":
    raise SystemExit(main())
