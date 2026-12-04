/*
 * compiler_lab/oracles/oracle_census.c
 *
 * Exhaustive census of labelled chordal graphs driven through the PRODUCTION
 * oracle entry point, cr_chordal() from chordal_regalloc.so.
 *
 * This is the counterpart of chordal_census.c, which reimplements chordality
 * from the definitions and deliberately shares no code with the oracle.  The
 * two files together answer two different questions:
 *
 *   chordal_census.c  is the oracle's answer RIGHT, according to the definition?
 *   oracle_census.c   is the oracle's answer still the same after a change to
 *                     the oracle?  (oracle 1.4 replaced the cardinality labels
 *                     of cr_lexbsf with genuine LexBFS set labels; every
 *                     published artifact up to n = 8 was swept by 1.3, so this
 *                     is what licenses reusing them.)
 *
 * Reference sequence: OEIS A058862, labelled chordal graphs (connected or not),
 *   n = 1..9: 1, 2, 8, 61, 822, 18154, 617675, 30888596, 2192816760
 *
 * Build (from oracles/, which is also where the runtime looks):
 *   cc -O2 -std=c11 -o oracle_census oracle_census.c chordal_regalloc.so \
 *      -Wl,-rpath,'$ORIGIN'
 *
 * The library is named WITHOUT a "./" prefix on purpose.  chordal_regalloc.so is
 * built without a SONAME, so the linker copies the command-line spelling into
 * DT_NEEDED verbatim: with "./" the binary only runs from oracles/, while the
 * bare name plus $ORIGIN makes it relocatable.
 *
 * Run:
 *   ./oracle_census 8              # exhaustive, all 2^28 graphs
 *   ./oracle_census 9 0 7          # shard 0 of 7; sum the shards for the count
 *   ./oracle_census 9 0 1 600      # stop after 600 s and say so (lower bound)
 *
 * libc + the oracle only, no heap.
 */
#define _POSIX_C_SOURCE 200809L /* clock_gettime under strict -std=c11 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAXN 12 /* 2^(12*11/2) is not enumerable; 10 keeps the pair arrays safe */
#define MAXPAIR (MAXN * (MAXN - 1) / 2)

extern const char *cr_version(void);
extern int cr_check(const uint32_t *adj, int n);
extern int cr_chordal(const uint32_t *adj, int n, int *peo);

static double now(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}

int main(int argc, char **argv) {
    int n = argc > 1 ? atoi(argv[1]) : 8;
    unsigned long long part = argc > 2 ? strtoull(argv[2], 0, 10) : 0;
    unsigned long long nparts = argc > 3 ? strtoull(argv[3], 0, 10) : 1;
    double budget = argc > 4 ? strtod(argv[4], 0) : 0.0;
    if (n < 1 || n > MAXN) { fprintf(stderr, "n out of range (1..%d)\n", MAXN); return 2; }
    if (part >= nparts) { fprintf(stderr, "need part < nparts\n"); return 2; }

    int pu[MAXPAIR], pv[MAXPAIR], np = 0;
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j) { pu[np] = i; pv[np] = j; ++np; }
    uint64_t total = np >= 64 ? 0 : (1ull << np);
    if (!total) { fprintf(stderr, "too many pairs to enumerate\n"); return 2; }

    unsigned long long chord = 0, seen = 0, bad = 0;
    uint32_t adj[MAXN];
    double t0 = now();
    int clipped = 0;
    for (uint64_t code = part; code < total; code += nparts) {
        memset(adj, 0, sizeof adj);
        for (int b = 0; b < np; ++b)
            if (code >> b & 1) { adj[pu[b]] |= 1u << pv[b]; adj[pv[b]] |= 1u << pu[b]; }
        if (cr_check(adj, n) != 0) { ++bad; continue; }
        chord += cr_chordal(adj, n, 0) == 1;
        ++seen;
        if (budget > 0 && (seen & 0xFFFF) == 0 && now() - t0 > budget) { clipped = 1; break; }
    }
    double el = now() - t0;
    printf("n=%d oracle=\"%s\" part=%llu/%llu seen=%llu chordal=%llu frac=%.6f "
           "rate=%.0f/s secs=%.0f complete=%d",
           n, cr_version(), part, nparts, seen, chord,
           seen ? (double)chord / (double)seen : 0.0, seen / (el > 0 ? el : 1e-9), el,
           !clipped);
    if (bad) printf(" malformed=%llu", bad);
    printf("\n");
    return bad != 0;
}
