#!/usr/bin/env bash
# Build the oracle with AddressSanitizer + UndefinedBehaviorSanitizer and run
# the differential test suite against it. The oracle is heap-free by design, so
# a clean run here means: no out-of-bounds bitmask writes, no signed overflow,
# no unaligned access, no leaks introduced by the ctypes bridge.
#
#   ./build_sanitized.sh [quick|full]
#
# The ordinary -O3 object is untouched; the sanitized one lands next to it and
# is only used when CR_ORACLE_SO points at it.
set -euo pipefail
cd "$(dirname "$0")"

LEVEL="${1:-quick}"
OUT=chordal_regalloc.asan.so
CC="${CC:-cc}"

echo "[asan] building $OUT"
"$CC" -std=c11 -O1 -g -fPIC -shared -Wall -Wextra \
    -fsanitize=address,undefined -fno-omit-frame-pointer \
    -o "$OUT" chordal_regalloc.c

ASAN_RT="$("$CC" -print-file-name=libclang_rt.asan-x86_64.so 2>/dev/null || true)"
if [[ -z "$ASAN_RT" || ! -e "$ASAN_RT" ]]; then
    echo "[asan] clang runtime not found; leaking detection will be limited"
    ASAN_RT=""
fi

export CR_ORACLE_SO="$PWD/$OUT"
export ASAN_OPTIONS="detect_leaks=1:abort_on_error=1:strict_string_checks=1"
export UBSAN_OPTIONS="print_stacktrace=1:halt_on_error=1"
export LD_PRELOAD="${ASAN_RT}${LD_PRELOAD:+ $LD_PRELOAD}"

echo "[asan] differential --level $LEVEL"
python3 test_regalloc.py --level "$LEVEL"

# and a direct hammering of the scan entry points, which the suite only grazes
echo "[asan] scan + verdict + min_spill hammering"
python3 - <<'PY'
import sys, os
sys.path.insert(0, ".")
from regalloc import (Oracle, masks, TASK_T01, TASK_T02, MODE_CONSTRUCTIVE,
                      MODE_EXHAUSTIVE)
o = Oracle()
print("  loaded:", os.path.basename(os.environ["CR_ORACLE_SO"]))
for mode in (MODE_CONSTRUCTIVE, MODE_EXHAUSTIVE):
    for n in range(1, 8):
        for task in (TASK_T01, TASK_T02):
            r, st, hits = o.scan(mode, n, task, 0, 0, 0, 16, 0.4)
            assert r >= 0, (mode, n, task, r)
            for w in hits:
                rr, _ = o.verdict(w.adj, w.u, w.v, task, 0, w.n)
                assert rr == task, (rr, task)
for n in (6, 7, 8, 9):
    for k in (1, 2, 3):
        adj = masks([(i, j) for i in range(n) for j in range(i + 1, n)
                     if (i * 7 + j * 3) % 5 < 2], n)
        sp, mask, calls = o.min_spill(adj, k, 0.3, n)
        assert sp >= -1 and mask >= 0
        o.chi(adj, n); o.maxclique(adj, n); o.degeneracy(adj, n)
        if n <= 8:
            o.canon(adj, n)
            for u in range(n):
                for v in range(u + 1, n):
                    if not (adj[u] >> v) & 1:
                        o.canon_pair(adj, u, v, n)
                        o.contract(adj, u, v, n)
                        break
print("  OK: no sanitizer report")
PY
echo "[asan] clean"
