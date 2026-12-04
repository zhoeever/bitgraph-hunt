/*
 * compiler_lab/oracles/criteria_audit.c
 *
 * Exhaustive audit of the COALESCING CRITERIA themselves, not of the graphs.
 *
 * Why this file exists: the README used to assert, without proof, that
 *
 *     Briggs-accept => George-accept        ("Briggs is stronger")
 *
 * because "|N(u) u N(v)| < k implies every common neighbour has degree < k".
 * That implication is false, and it is false on a three-vertex graph: P3 with
 * k = 2, merging the two leaves.  N(u) u N(v) = {middle}, size 1 < 2, so the
 * size test blesses the merge; the middle vertex has degree 2 >= k, so George's
 * test refuses it.  Worse, the test the oracle calls cr_briggs_ok is not the
 * criterion Briggs published.  George & Appel, TOPLAS 18(3) 1996, p. 306, state
 * Briggs et al.'s rule as:
 *
 *     "If the node being coalesced has fewer than K neighbors of significant
 *      degree, then coalescing is guaranteed not to turn a K-colorable graph
 *      into a non-K-colorable graph.  A node of significant degree is one with
 *      K or more neighbors."
 *
 * i.e. Briggs counts only the HIGH-DEGREE neighbours of the merged vertex, not
 * all of them.  |N(u) u N(v)| < k is the strictly stricter "size" rule, so every
 * merge the lab blesses really is safe -- but the lab's "Briggs refused" set is
 * larger than Briggs's, and a T01 hit is a false negative of the size rule
 * first of all.  How much of the published T01 count survives when the rule is
 * stated as Briggs stated it is a measurement, not a footnote, so it is made
 * here over every labelled graph.
 *
 * Predicates evaluated per pair (all on chordal G, at k = max(chi(G), chi(G/uv))
 * exactly as the T01 sweep defines the budget):
 *
 *   S   size        |N(u) u N(v)| < k                == cr_briggs_ok, as shipped
 *   P   simplified  #{w in N(u) u N(v): deg_G(w)  >= k} < k
 *   F   full        #{w in N(u) u N(v): deg_G/uv(w) >= k} < k   (Briggs's rule,
 *                   degrees after the merge, the "full" form of Doshi et al.)
 *   G   George      every w in N(u) n N(v) has deg_G(w)  < k    == cr_george_ok
 *   G2  George full every w in N(u) n N(v) has deg_G/uv(w) < k
 *
 * deg_G/uv(w) = deg_G(w) - [w adjacent to both u and v]: the only degree that
 * changes for a neighbour when u and v fuse.
 *
 * On top of the five predicates the file counts, at the budget T02 uses
 * (k = chi(G)), how many spill-forcing merges each rule blesses.  Lemma 1 and the
 * Lean briggsSafe check say S must bless none; if P, F or G bless none too, then
 * the published "Briggs-blessed 0" is not an artefact of the simplification.
 *
 * Output, one line per size plus one line per minimal counterexample found.
 * The S column must reproduce the published T01 hits exactly, and the T02 column
 * must reproduce the published spill-forcing counts; those two agreements are the
 * control that says this program measures the same thing the census did.
 *
 * Build (from oracles/, bare soname + $ORIGIN so the binary is relocatable):
 *   cc -O2 -std=c11 -o criteria_audit criteria_audit.c chordal_regalloc.so \
 *      -Wl,-rpath,'$ORIGIN'
 *
 * Run:
 *   ./criteria_audit 6              # all 2^15 graphs at n = 6
 *   ./criteria_audit 8 0 1 1800     # n = 8, shard 0 of 1, 1800 s ceiling
 *
 * libc + the oracle only, no heap.
 */
#define _POSIX_C_SOURCE 200809L

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAXN 9 /* n = 9 is 2^36 graphs: sharded only, and nobody does that here */
#define MAXPAIR (MAXN * (MAXN - 1) / 2)

extern const char *cr_version(void);
extern int cr_check(const uint32_t *adj, int n);
extern int cr_chordal(const uint32_t *adj, int n, int *peo);
extern int cr_contract(const uint32_t *adj, int n, int u, int v, uint32_t *out);
extern int cr_maxclique(const uint32_t *adj, int n);
extern int cr_chi(const uint32_t *adj, int n, long long *calls);
extern int cr_deg_union(const uint32_t *adj, int n, int u, int v);
extern int cr_briggs_ok(const uint32_t *adj, int n, int u, int v, int k);
extern int cr_george_ok(const uint32_t *adj, int n, int u, int v, int k);

static double now(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}

/* the five predicates, from the adjacency the caller already has */
typedef struct { int S, P, F, G, G2; } crit;

static int significant(const uint32_t *adj, uint32_t set, int k, int after,
                       uint32_t common) {
    int c = 0;
    for (uint32_t m = set; m; m &= m - 1) {
        int w = __builtin_ctz(m);
        int d = __builtin_popcount(adj[w]);
        if (after && (common >> w) & 1u) --d; /* u and v fused under w */
        if (d >= k) ++c;
    }
    return c;
}

static crit evaluate(const uint32_t *adj, int n, int u, int v, int k, int union_ok) {
    (void)n;
    crit c;
    uint32_t uni = adj[u] | adj[v];
    uint32_t com = adj[u] & adj[v];
    c.S = union_ok;
    c.P = significant(adj, uni, k, 0, com) < k;
    c.F = significant(adj, uni, k, 1, com) < k;
    c.G = 1; c.G2 = 1;
    for (uint32_t m = com; m; m &= m - 1) {
        int w = __builtin_ctz(m);
        int d = __builtin_popcount(adj[w]);
        if (d >= k) c.G = 0;
        if (d - 1 >= k) c.G2 = 0;
    }
    return c;
}

typedef struct {
    int found;
    int n, u, v, k, deg_union, max_common_deg;
    uint32_t adj[MAXN];
} witness;

static void record(witness *w, const char *kind, const uint32_t *adj, int n,
                   int u, int v, int k, int deg_union, uint32_t com) {
    if (w->found) return; /* first hit at the smallest n, since n ascends */
    w->found = 1;
    w->n = n; w->u = u; w->v = v; w->k = k; w->deg_union = deg_union;
    w->max_common_deg = 0;
    for (uint32_t m = com; m; m &= m - 1) {
        int d = __builtin_popcount(adj[__builtin_ctz(m)]);
        if (d > w->max_common_deg) w->max_common_deg = d;
    }
    memcpy(w->adj, adj, sizeof(uint32_t) * (size_t)n);
    printf("witness kind=%s n=%d u=%d v=%d k=%d deg_union=%d max_common_deg=%d adj=",
           kind, n, u, v, k, deg_union, w->max_common_deg);
    for (int i = 0; i < n; ++i) printf("%s%03x", i ? "," : "", adj[i]);
    printf("\n");
    fflush(stdout);
}

int main(int argc, char **argv) {
    int n = argc > 1 ? atoi(argv[1]) : 6;
    unsigned long long part = argc > 2 ? strtoull(argv[2], 0, 10) : 0;
    unsigned long long nparts = argc > 3 ? strtoull(argv[3], 0, 10) : 1;
    double budget = argc > 4 ? strtod(argv[4], 0) : 0.0;
    if (n < 1 || n > MAXN) { fprintf(stderr, "n out of range (1..%d)\n", MAXN); return 2; }
    if (part >= nparts) { fprintf(stderr, "need part < nparts\n"); return 2; }

    int pu[MAXPAIR], pv[MAXPAIR], np = 0;
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j) { pu[np] = i; pv[np] = j; ++np; }
    uint64_t total = 1ull << np;

    unsigned long long seen = 0, chord = 0, pairs = 0;
    unsigned long long hitS = 0, hitP = 0, hitF = 0, tier2 = 0;
    unsigned long long t02 = 0, t02_size_blessed = 0, t02_simpl_blessed = 0;
    unsigned long long t02_full_blessed = 0, t02_george_blessed = 0;
    unsigned long long SG = 0, GS = 0, PG = 0, GF = 0, FG = 0, SP = 0, SF = 0;
    unsigned long long gg2 = 0;   /* George pre- vs post-coalescing degrees differ */
    unsigned long long geo_mismatch = 0; /* cr_george_ok vs this file's G: must stay 0 */
    /* tier 2 as the published census defines it is |not S and not G|.  Because
     * S => P => F, the pairs in which the published Briggs rules still bless the
     * merge are measurable directly (t2P, t2F) and derivable from the older
     * columns (PG - SG, FG - SG); both are recorded so the derivation is not
     * taken on trust. */
    unsigned long long t2P = 0, t2F = 0;
    unsigned long long PF = 0;   /* simplified blesses, full refuses: must stay 0 */
    long long calls = 0;
    witness wSG, wGS, wPG, wGF, wFG, whitF, wT2;
    memset(&wSG, 0, sizeof wSG); memset(&wGS, 0, sizeof wGS);
    memset(&wPG, 0, sizeof wPG); memset(&wGF, 0, sizeof wGF);
    memset(&wFG, 0, sizeof wFG); memset(&whitF, 0, sizeof whitF);
    memset(&wT2, 0, sizeof wT2);

    uint32_t adj[MAXN], gc[MAXN];
    double t0 = now();
    int clipped = 0;
    for (uint64_t code = part; code < total; code += nparts) {
        memset(adj, 0, sizeof adj);
        for (int b = 0; b < np; ++b)
            if (code >> b & 1) { adj[pu[b]] |= 1u << pv[b]; adj[pv[b]] |= 1u << pu[b]; }
        if (cr_check(adj, n) != 0) continue;
        if (cr_chordal(adj, n, 0) != 1) { ++seen; continue; }
        ++seen; ++chord;
        int chi_g = cr_maxclique(adj, n); /* G is chordal: chi = omega */
        for (int a = 0; a < np; ++a) {
            int u = pu[a], v = pv[a];
            if (adj[u] >> v & 1u) continue; /* adjacent: not coalescable */
            int gn = cr_contract(adj, n, u, v, gc);
            if (gn < 0) continue;
            ++pairs;
            int chi_c = cr_chordal(gc, gn, 0) == 1 ? cr_maxclique(gc, gn)
                                                   : cr_chi(gc, gn, &calls);
            int k = chi_g > chi_c ? chi_g : chi_c;
            if (k < 1) continue;
            int du = cr_deg_union(adj, n, u, v);
            crit c = evaluate(adj, n, u, v, k, cr_briggs_ok(adj, n, u, v, k) == 1);
            /* the same pair at the budget T02 uses (k = chi(G)), where a spill is
             * already forced: Briggs's own theorem says no variant may bless it */
            if (chi_c > chi_g) {
                ++t02;
                crit d = evaluate(adj, n, u, v, chi_g,
                                 cr_briggs_ok(adj, n, u, v, chi_g) == 1);
                if (d.S) ++t02_size_blessed;
                if (d.P) ++t02_simpl_blessed;
                if (d.F) ++t02_full_blessed;
                if (d.G) ++t02_george_blessed;
            }
            /* this file's S and G must be the shipped predicates, or the audit
             * would be describing a different allocator than the one on disk */
            if (cr_george_ok(adj, n, u, v, k) != c.G) ++geo_mismatch;
            if (cr_briggs_ok(adj, n, u, v, k) != c.S) ++geo_mismatch;
            uint32_t com = adj[u] & adj[v];
            /* T01 in each rule's own words: the rule refuses, yet the merge is free */
            if (!c.S) ++hitS;
            if (!c.P) ++hitP;
            if (!c.F) {
                ++hitF;
                record(&whitF, "free_merge_refused_by_full_briggs", adj, n, u, v, k, du, com);
            }
            if (!c.S && !c.G) {
                ++tier2;
                if (c.P) ++t2P;
                if (c.F) ++t2F;
                if (c.P && c.F)
                    record(&wT2, "tier2_blessed_by_published_briggs", adj, n, u, v, k, du, com);
            }
            if (c.S && !c.G) { ++SG; record(&wSG, "size_blesses_george_refuses", adj, n, u, v, k, du, com); }
            if (c.G && !c.S) { ++GS; record(&wGS, "george_blesses_size_refuses", adj, n, u, v, k, du, com); }
            if (c.P && !c.G) { ++PG; record(&wPG, "simplified_briggs_blesses_george_refuses", adj, n, u, v, k, du, com); }
            if (c.F && !c.G) { ++FG; record(&wFG, "full_briggs_blesses_george_refuses", adj, n, u, v, k, du, com); }
            if (c.G && !c.F) { ++GF; record(&wGF, "george_blesses_full_briggs_refuses", adj, n, u, v, k, du, com); }
            if (c.S && !c.P) ++SP; /* must stay 0: significant subset of union */
            if (c.S && !c.F) ++SF; /* must stay 0 */
            if (c.P && !c.F) ++PF; /* must stay 0: degrees only drop under merge */
            if (c.G != c.G2) ++gg2;
        }
        if (budget > 0 && (seen & 0x3FF) == 0 && now() - t0 > budget) { clipped = 1; break; }
    }
    double el = now() - t0;
    /* the identity that lets the older log be read without these columns */
    unsigned long long ident_bad =
        (SP || SF) ? 1 : ((PG >= SG ? PG - SG : 0) != t2P ||
                          (FG >= SG ? FG - SG : 0) != t2F);
    printf("n=%d oracle=\"%s\" part=%llu/%llu graphs=%llu chordal=%llu pairs=%llu "
           "hits_size=%llu hits_simplified=%llu hits_full=%llu tier2_size_and_george=%llu "
           "size_bless_george_refuse=%llu george_bless_size_refuse=%llu "
           "simpl_bless_george_refuse=%llu full_bless_george_refuse=%llu "
           "george_bless_full_refuse=%llu size_bless_simpl_refuse=%llu "
           "size_bless_full_refuse=%llu simpl_bless_full_refuse=%llu "
           "george_pre_vs_post_differs=%llu "
           "t02_forced=%llu t02_blessed_size=%llu t02_blessed_simplified=%llu "
           "t02_blessed_full=%llu t02_blessed_george=%llu "
           "tier2_blessed_simplified=%llu tier2_blessed_full=%llu "
           "tier2_blessed_neither=%llu published_briggs_derivation_check=%llu "
           "predicate_mismatch=%llu chi_calls=%lld secs=%.0f complete=%d\n",
           n, cr_version(), part, nparts, (unsigned long long)total, chord, pairs,
           hitS, hitP, hitF, tier2, SG, GS, PG, FG, GF, SP, SF, PF, gg2,
           t02, t02_size_blessed, t02_simpl_blessed, t02_full_blessed,
           t02_george_blessed, t2P, t2F, tier2 - t2F, ident_bad,
           geo_mismatch, calls, el, !clipped);
    fflush(stdout);
    /* nonzero "must stay 0" columns are a contradiction, not a result:
     * S => P and S => F hold by definition, the predicate columns must agree
     * with the shipped oracle, and t02_blessed_size is Lemma 1 (a merge that
     * raises chi above the budget must have |N(u) u N(v)| >= k), which the Lean
     * side proves outright as briggsSafe. */
    return (SP || SF || geo_mismatch || t02_size_blessed || ident_bad) ? 1 : 0;
}
