/*
 * compiler_lab/oracles/chordal_census.c
 *
 * INDEPENDENT census of labelled chordal graphs.  It deliberately shares no
 * code with chordal_regalloc.c: the lab's exhaustive findings artifacts are
 * produced by that oracle, so trusting them requires a second implementation
 * of "is this graph chordal" written from the definitions.
 *
 * Two tests, both decision procedures, both run over every labelled graph:
 *
 *   A  subset DP.  chordal(G) <=> G is empty, or G has a simplicial vertex v
 *      with chordal(G - v).  Both directions are textbook (Dirac 1961); no
 *      search heuristic is involved, so this is as close to the definition as
 *      an algorithm gets.  Cost O(2^n n^3) per graph.
 *
 *   B  LexBFS with SET labels (Rose-Tarjan-Lueker 1976): number the vertices
 *      by always taking an unnumbered vertex whose label - the set of numbers
 *      already handed to its neighbours - is lexicographically largest, then
 *      verify that every vertex's later neighbours form a clique.  The theorem
 *      is "G chordal  <=>  this order is a PEO", so one pass decides.
 *      Cost O(n^2) per graph, which is what makes n = 9 reachable.
 *
 *      Note the labels are SETS, not cardinalities: with cardinality labels the
 *      search is maximum CARDINALITY search, which is the algorithm that
 *      characterises STRONGLY chordal graphs.  oracle 1.3 carried cardinality
 *      labels; test C below is what shows the two agree on the census.
 *
 * Modes: A alone, B alone, C (= A and C side by side, so the weaker label rule
 * is compared against the definition rather than trusted), or X (all three).
 * Every mode prints one column per test that ran and a `disagree=` count.
 *
 * Cost: the census enumerates 2^(n(n-1)/2) graphs, so A is unusable past n = 8
 * (~10 min) while B does n = 8 in about a minute and n = 9 in about an hour per
 * core; `part nparts` splits the enumeration for a fan-out.
 *
 * Build and run:
 *   cc -O3 -march=native -std=c11 -o chordal_census chordal_census.c
 *   ./chordal_census 7 X          # exhaustive, all three tests, assert agreement
 *   ./chordal_census 8 B          # n = 8 census with the cheap test
 *   ./chordal_census 9 B 0 8      # shard 0 of 8 for n = 9; sum the 8 shards
 *   ./chordal_census 8 B 0 1 conn # also count the CONNECTED ones (A007134)
 *
 * libc only, no heap.  Reference sequences: OEIS A058862 (labelled chordal
 * graphs, connected or not), 1, 2, 8, 61, 822, 18154, 617675, 30888596,
 * 2192816760 for n = 1..9; and, with `conn`, OEIS A007134 (the connected ones),
 * 1, 1, 4, 35, 541, 13302, 489287, 25864897 for n = 1..8.
 */
#define _POSIX_C_SOURCE 200809L /* clock_gettime under strict -std=c11 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#define MAXN 10

static double now(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}

/* A graph on n labelled vertices is one bit per pair: bit k of `code` says
 * whether pair k is an edge.  Enumerating code over [0, 2^m) enumerates every
 * labelled graph exactly once, which is what makes the count a census. */
/* One entry per PAIR, not per vertex: n = 10 needs 45 of them, and sizing these
 * by MAXN is a global overflow that first shows up at n = 6. */
#define MAXPAIR (MAXN * (MAXN - 1) / 2)
static int PAIRU[MAXPAIR], PAIRV[MAXPAIR], NP;

static void build(uint64_t code, uint32_t *adj) {
    memset(adj, 0, sizeof(uint32_t) * MAXN);
    for (int b = 0; b < NP; ++b)
        if (code >> b & 1) {
            adj[PAIRU[b]] |= 1u << PAIRV[b];
            adj[PAIRV[b]] |= 1u << PAIRU[b];
        }
}

static int later_clique(const uint32_t *adj, int n, const int *ord) {
    for (int i = 0; i < n; ++i) {
        int v = ord[i];
        uint32_t later = 0;
        for (int j = i + 1; j < n; ++j)
            if (adj[v] & (1u << ord[j])) later |= 1u << ord[j];
        for (uint32_t m = later; m;) {
            int b = m & -m; m ^= (unsigned)b;
            int u = __builtin_ctz((unsigned)b);
            if (later & ~((uint32_t)b | adj[u])) return 0;
        }
    }
    return 1;
}

static uint8_t DP[1 << (2 * MAXN)];

static int test_A(const uint32_t *adj, int n) {
    int full = (1 << n) - 1;
    DP[0] = 1;
    for (int S = 1; S <= full; ++S) {
        int ok = 0;
        for (int m = S; m && !ok;) {
            int b = m & -m; m ^= b;
            int v = __builtin_ctz((unsigned)b);
            uint32_t nb = adj[v] & (uint32_t)(S ^ b);
            int sim = 1;
            for (uint32_t k = nb; k && sim;) {
                int c = k & -k; k ^= (unsigned)c;
                int u = __builtin_ctz((unsigned)c);
                if (nb & ~((uint32_t)c | adj[u])) sim = 0;
            }
            if (sim && DP[S ^ b]) ok = 1;
        }
        DP[S] = (uint8_t)ok;
    }
    return DP[full];
}

static int test_B(const uint32_t *adj, int n) {
    uint32_t lab[MAXN];
    int used[MAXN], ord[MAXN];
    memset(lab, 0, sizeof lab);
    memset(used, 0, sizeof used);
    for (int pos = n - 1; pos >= 0; --pos) {
        int best = -1;
        /* bitset order == lexicographic order of the label sets read from the
         * top down: the highest differing bit is the first entry on which the
         * two sets disagree.  MAXN <= 32 keeps a label inside one word. */
        for (int v = 0; v < n; ++v)
            if (!used[v] && (best < 0 || lab[v] > lab[best])) best = v;
        ord[pos] = best;
        used[best] = 1;
        for (uint32_t m = adj[best]; m;) {
            int b = m & -m; m ^= (unsigned)b;
            int w = __builtin_ctz((unsigned)b);
            if (!used[w]) lab[w] |= 1u << (unsigned)pos;
        }
    }
    return later_clique(adj, n, ord);
}

/* C: cardinality labels, i.e. what oracle 1.3 did.  Included so the file can
 * answer the question the census raised: does the weaker rule count the same
 * graphs?  Ties go to the lowest index, exactly as in the old cr_lexbsf. */
static int test_C(const uint32_t *adj, int n) {
    int lab[MAXN], used[MAXN], ord[MAXN];
    memset(lab, 0, sizeof lab);
    memset(used, 0, sizeof used);
    for (int pos = n - 1; pos >= 0; --pos) {
        int best = -1;
        for (int v = 0; v < n; ++v)
            if (!used[v] && (best < 0 || lab[v] > lab[best])) best = v;
        ord[pos] = best;
        used[best] = 1;
        for (uint32_t m = adj[best]; m;) {
            int b = m & -m; m ^= (unsigned)b;
            int w = __builtin_ctz((unsigned)b);
            if (!used[w]) lab[w]++;
        }
    }
    return later_clique(adj, n, ord);
}

/* BFS over the bit-adjacency masks; n <= MAXN so nothing is allocated. */
static int is_connected(const uint32_t *adj, int n)
{
    uint32_t all = (n >= 32) ? 0xffffffffu : ((1u << n) - 1);
    uint32_t seen = 1u, front = 1u;
    while (front) {
        uint32_t nxt = 0;
        for (int v = 0; v < n; ++v)
            if (front >> v & 1) nxt |= adj[v];
        front = nxt & ~seen;
        seen |= front;
    }
    return seen == all;
}

/* U: the number of UNLABELLED chordal graphs on n vertices, by Burnside's lemma.
 * Chordality is isomorphism-invariant, so that number is (1/n!) * sum_pi fix(pi),
 * where fix(pi) counts the chordal graphs whose edge set is a union of pi's
 * pair-orbits.  fix depends only on the cycle type of pi, so every type is
 * evaluated once and weighted by how many permutations have it: at n = 8 the whole
 * sum costs barely more than the plain labelled census rather than 8! more.
 * Comparing the result with OEIS A048193 (1,2,4,10,27,94,393,2119) attacks the
 * lab's isomorphism reasoning from a different direction than cr_canon_pair64 -
 * the canonical keys the artifacts deduplicate their witness rows on.
 * Practical only to n = 8: the identity permutation contributes 2^(n(n-1)/2)
 * graphs all by itself.
 */
static unsigned long long fix_chordal(const int *perm, int n)
{
    uint64_t orb[MAXPAIR];
    int usedp[MAXPAIR], no = 0;
    memset(usedp, 0, sizeof usedp);
    for (int p = 0; p < NP; ++p) {
        if (usedp[p]) continue;
        uint64_t m = 0;
        int a = PAIRU[p], b = PAIRV[p];
        for (;;) {
            int i = a < b ? a : b, j = a < b ? b : a, q = -1;
            for (int t = 0; t < NP; ++t)
                if (PAIRU[t] == i && PAIRV[t] == j) { q = t; break; }
            if (q < 0 || usedp[q]) break;      /* orbit closed */
            usedp[q] = 1;
            m |= 1ull << q;
            a = perm[a]; b = perm[b];
        }
        orb[no++] = m;
    }
    /* Enumerate the 2^no invariant graphs through a Gray code, so each step flips
     * one orbit and the edge mask is maintained incrementally: 2^28 entries of
     * memoised state would not fit in RAM. */
    unsigned long long lim = (no >= 64) ? 0 : (1ull << no), hits = 0;
    uint32_t adj[MAXN];
    uint64_t code = 0, prev = 0;
    for (unsigned long long i = 0; i < lim; ++i) {
        uint64_t g = i ^ (i >> 1);
        if (i) {
            uint64_t d = g ^ prev;
            int k = __builtin_ctzll(d);
            if (g & d) code |= orb[k];
            else code &= ~orb[k];
        }
        prev = g;
        build(code, adj);
        hits += (unsigned long long)test_B(adj, n);
    }
    return hits;
}

static void cycles_of(const int *perm, int n, int *key, int *klen)
{
    int used[MAXN], lens[MAXN], len = 0;
    memset(used, 0, sizeof used);
    for (int s = 0; s < n; ++s) {
        if (used[s]) continue;
        int c = 0, v = s;
        while (!used[v]) { used[v] = 1; v = perm[v]; c++; }
        lens[len++] = c;
    }
    for (int i = 0; i < len; ++i)             /* sort: the key is the cycle TYPE */
        for (int j = i + 1; j < len; ++j)
            if (lens[j] < lens[i]) { int t = lens[i]; lens[i] = lens[j]; lens[j] = t; }
    memcpy(key, lens, sizeof(int) * len);
    *klen = len;
}

static int run_unlabelled(int n)
{
    if (NP > 28) { fprintf(stderr, "mode U needs n <= 8 (2^%d graphs at the identity)\n", NP); return 2; }
    int fact = 1;
    for (int v = 2; v <= n; ++v) fact *= v;
    int perm[MAXN];
    for (int v = 0; v < n; ++v) perm[v] = v;
    /* group the permutations by cycle type, keeping one representative each */
    static int rep[64][MAXN], cnt[64], kl[64], ntypes;
    unsigned long long classes = 0;
    ntypes = 0;
    for (int idx = 0; idx < fact; ++idx) {
        /* lexicographic next permutation == all n! in turn */
        int key[MAXN], klen;
        cycles_of(perm, n, key, &klen);
        int slot = -1;
        for (int t = 0; t < ntypes; ++t) {
            if (kl[t] != klen) continue;
            int same = 1;
            for (int j = 0; j < klen; ++j) if (rep[t][j] != key[j]) { same = 0; break; }
            if (same) { slot = t; break; }
        }
        if (slot < 0) {
            slot = ntypes++;
            memcpy(rep[slot], key, sizeof(int) * klen);
            kl[slot] = klen;
            cnt[slot] = 0;
        }
        cnt[slot]++;
        int i = n - 2;
        while (i >= 0 && perm[i] > perm[i + 1]) i--;
        if (i < 0) break;
        int j = n - 1;
        while (perm[j] < perm[i]) j--;   /* largest j with perm[j] > perm[i] */
        int t = perm[i]; perm[i] = perm[j]; perm[j] = t;
        for (int a = i + 1, b = n - 1; a < b; a++, b--) { t = perm[a]; perm[a] = perm[b]; perm[b] = t; }
    }
    unsigned long long sum = 0, lab = 0;
    double t0 = now();
    for (int tp = 0; tp < ntypes; ++tp) {
        /* rebuild a concrete permutation with that cycle type: consecutive blocks,
         * each rotated by one */
        int p[MAXN], start = 0;
        for (int v = 0; v < n; ++v) p[v] = v;
        for (int j = 0; j < kl[tp]; ++j) {
            int L = rep[tp][j];
            for (int k = 0; k < L; ++k) p[start + k] = start + (k + 1) % L;
            start += L;
        }
        unsigned long long f = fix_chordal(p, n);
        if (kl[tp] == n) lab = f;   /* n cycles of length 1 = the identity: its fix
                                       count is the ordinary labelled census */
        sum += f * (unsigned long long)cnt[tp];
        classes++;
    }
    double el = now() - t0;
    if (sum % (unsigned long long)fact) {
        printf("n=%d mode=U seen=%llu unlabeled=NOT-INTEGRAL sum=%llu fact=%d secs=%.0f\n",
               n, (1ull << NP), sum, fact, el);
        return 1;
    }
    printf("n=%d mode=U part=0/1 seen=%llu chordal=%llu unlabeled=%llu types=%llu secs=%.0f\n",
           n, (1ull << NP), lab, sum / (unsigned long long)fact, classes, el);
    return 0;
}

int main(int argc, char **argv) {
    int n = argc > 1 ? atoi(argv[1]) : 6;
    const char *mode = argc > 2 ? argv[2] : "C"; /* A | B | C | X = all three */
    unsigned long long part = argc > 3 ? strtoull(argv[3], 0, 10) : 0;
    unsigned long long nparts = argc > 4 ? strtoull(argv[4], 0, 10) : 1;
    /* the optional trailing "conn" also counts CONNECTED chordal graphs, which is
     * OEIS A007134 (1,1,4,35,541,13302,489287,25864897 for n = 1..8): a second
     * external control on the census that exercises a different predicate than
     * chordality and matches the `connected` column the T01 artifacts report.
     * Off by default so ordinary runs stay exactly as fast. */
    int want_conn = argc > 5 && !strcmp(argv[5], "conn");
    if (n < 1 || n > MAXN) { fprintf(stderr, "n out of range (1..%d)\n", MAXN); return 2; }
    NP = 0;
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j) { PAIRU[NP] = i; PAIRV[NP] = j; ++NP; }
    uint64_t total = 1ull << NP;
    if (mode[0] == 'U') return run_unlabelled(n);
    int wantA = (mode[0] == 'A' || mode[0] == 'C' || mode[0] == 'X');
    int wantB = (mode[0] == 'B' || mode[0] == 'X');
    int wantC = (mode[0] == 'C' || mode[0] == 'X');
    if (!wantA && !wantB && !wantC) { fprintf(stderr, "bad mode\n"); return 2; }
    unsigned long long ca = 0, cb = 0, cc = 0, seen = 0, bad = 0, cn = 0;
    uint32_t adj[MAXN];
    double t0 = now();
    for (uint64_t code = part; code < total; code += nparts) {
        build(code, adj);
        int A = 0, B = 0, C = 0;
        if (wantA) A = test_A(adj, n);
        if (wantB) B = test_B(adj, n);
        if (wantC) C = test_C(adj, n);
        ca += (unsigned long long)A;
        cb += (unsigned long long)B;
        cc += (unsigned long long)C;
        if ((wantA && wantB && A != B) || (wantA && wantC && A != C) ||
            (wantB && wantC && B != C)) bad++;
        if (want_conn) {
            int chord = wantA ? A : wantB ? B : C;
            if (chord && is_connected(adj, n)) cn++;
        }
        seen++;
    }
    double el = now() - t0;
    /* Print every test that actually ran, plus the disagreement count whenever
     * more than one did: a lone "chordal=" column would otherwise report one
     * test's answer under another test's name. */
    printf("n=%d mode=%c part=%llu/%llu seen=%llu", n, mode[0], part, nparts, seen);
    if (wantA) printf(" A=%llu", ca);
    if (wantB) printf(" B=%llu", cb);
    if (wantC) printf(" C=%llu", cc);
    unsigned long long sel = wantA ? ca : wantB ? cb : cc;
    printf(" chordal=%llu frac=%.6f", sel, (double)sel / (double)seen);
    if (want_conn) printf(" conn=%llu", cn);
    if (wantA + wantB + wantC > 1) printf(" disagree=%llu", bad);
    printf(" secs=%.0f\n", el);
    return bad != 0;
}
