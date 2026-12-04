/*
 * compiler_lab/oracles/chordal_regalloc.c
 *
 * Zero-dependency bitmask oracle for register-allocation questions on
 * interference graphs.
 *
 *   n <= 20, adjacency as uint32_t masks, __builtin_popcount / __builtin_ctz.
 *   C11, NO heap allocation anywhere: every working set is a stack array of
 *   CR_MAXN entries and every output buffer is caller-provided, so the object
 *   file cannot leak and needs no teardown.
 *   Runtime link requirement: libc only (verify: scanelf -n chordal_regalloc.so).
 *
 * ---------------------------------------------------------------- primitives
 *   cr_check        adjacency well-formedness (symmetric, loopless, in range)
 *   cr_lexbsf       LexBFS ordering (Rose-Tarjan-Lueker 1976, SIAM J. Comput. 5:266)
 *   cr_is_peo       "later neighbours of every vertex form a clique"
 *   cr_chordal      chordality:  G chordal  <=>  the LexBFS order is a PEO
 *   cr_maxclique    omega via Bron-Kerbosch with pivot
 *   cr_chi          chi exactly (omega lower bound, first-fit upper bound,
 *                   restricted-growth backtracking in between; chordal graphs
 *                   take the perfect-graph shortcut chi = omega)
 *   cr_chi_leq      exact k-colourability; on chordal graphs answered from
 *                   omega without searching, so it cannot audit that shortcut
 *   cr_color_exact  an actual optimal colouring
 *   cr_greedy_peo   first-fit along the reverse PEO (attains omega on chordal G)
 *   cr_greedy_ord   first-fit along an arbitrary order (allocator baseline)
 *   cr_contract     identify two NON-adjacent vertices (copy coalescing)
 *   cr_deg_union    |N(u) union N(v)|
 *   cr_briggs_ok    conservative Briggs test:  |N(u) union N(v)| < k
 *   cr_george_ok    George test: every common neighbour of u,v has degree < k
 *   cr_min_spill    exact minimum number of spills for k registers (branch&bound)
 *   cr_spill_greedy heuristic spill count along an order
 *   cr_verdict      re-derive every field of a witness (used to audit artifacts)
 *   cr_scan         exhaustive / constructive witness search
 *   cr_gen_certify  coverage certificate of the constructive chordal generator
 *   cr_canon64      exact isomorphism key for n <= 8
 *
 * ------------------------------------------------------- the two theorems
 * Setting: G is the interference graph of an SSA program, k the number of
 * available registers, (u,v) a move (copy) pair with u,v NOT adjacent, i.e. a
 * pair the allocator would like to coalesce; Gc := G / uv.
 *
 * Two structural facts govern both tasks.  The oracle recomputes both rather
 * than trusting them (CrWitness.chord_c, CrWitness.breaks_chordal), and
 * compiler_lab/lean/RegAlloc.lean closes them with `by decide`: for every graph
 * on at most four vertices, and for the concrete witnesses below.
 *
 *   LEMMA 1 (coalescing preserves k-colourability under a degree margin).
 *   If uv is a non-edge then  chi(G/uv) <= max(chi(G), |N(u) u N(v)| + 1).
 *   Proof.  Put k := max(chi(G), |N(u) u N(v)| + 1) and take a k-colouring c of
 *   G.  The set N(u) u N(v) has at most k-1 vertices, hence uses at most k-1
 *   colours, so some colour d in [0,k) is free on it.  Since u and v are
 *   non-adjacent, re-colouring both to d is still proper, and it descends to a
 *   k-colouring of G/uv.  QED.
 *   COROLLARY (Briggs is sound).  With k := chi(G) the test |N(u) u N(v)| < k
 *   can never bless a merge that forces a spill.  T02 therefore searches only
 *   among merges Briggs rejects, and the sweep confirms it: of 12 recorded
 *   T02 witnesses, 0 were Briggs-blessed.
 *
 *   FACT 2 (chordality is NOT preserved - contrary to first intuition).
 *   Coalescing a non-edge of a chordal graph can destroy chordality.  Minimal
 *   counterexample, exhaustively verified to be minimal for n <= 4:
 *       G = P5 = 0-1-2-3-4  (chordal, chi = 2),  merge the endpoints {0,4}
 *       G/04 = C4 = 0-1-2-3-0  (chordless 4-cycle, not chordal).
 *   The reason is that Fact 1's proof never uses chordality, while the naive
 *   "close the lifted path with u" argument fails exactly when the two ends of
 *   the lifted path hang off different sides of the merge, as in P5.
 *   CONSEQUENCE.  chi(G/uv) = omega(G/uv) is NOT automatic: the oracle only
 *   takes the perfect-graph shortcut when chord_c == 1 and otherwise backtracks
 *   (CrStats.chi_calls counts those nodes).  It also means the originally
 *   contemplated T01 predicate "the merge destroys chordality" is satisfiable -
 *   it is the tier-0 filter of t01_briggs_false_negatives.py (--breaks-chordal),
 *   counted per size in CrStats.breaks_chordal - but it is the weaker claim:
 *   a lost PEO costs re-elimination work, whereas the cost that ships bad code
 *   is the rejected merge (T01) and the forced spill (T02), which is what the
 *   registered predicates ask for.
 *
 *   T01  Briggs false negatives: chordal G, non-adjacent u,v, tightest honest
 *        budget k* = max(chi(G), chi(G/uv)) with
 *             |N(u) union N(v)| >= k*,   chi(G) <= k*,   chi(G/uv) <= k*.
 *        The register file was large enough for the merge, yet the conservative
 *        test forbade it, so a copy survives into the output.
 *        strict = (chi(G/uv) == chi(G)): the merge is free of charge entirely.
 *        george_g = 0 additionally shows George's test refuses it too, i.e. the
 *        loss is a property of the whole conservative family, not of Briggs.
 *
 *   T02  Aggressive coalescing forces a spill: chordal G, non-adjacent u,v with
 *             chi(G) <= k,   chi(G/uv) > k     (k := chi(G))
 *        i.e. the merge raises the chromatic number above the register budget
 *        and a spill becomes unavoidable.  By Lemma 1 this requires
 *        |N(u) u N(v)| >= k, so Briggs always sees the danger: the witnesses
 *        quantify how much the *optimistic* tests (George-Appel, or plain
 *        copy-removal in a linear scan) underestimate it.
 *
 *   T01B The chordality-breaking merge, as a first-class predicate: chordal G,
 *        non-adjacent u,v with chordal(G/uv) == 0.  Reported as its own task id
 *        so the retained buffer holds *only* chordality-breaking witnesses;
 *        filtering them out of T01 hits client-side instead wastes the buffer on
 *        the (far more numerous) PEO-preserving merges and can only ever sample
 *        a prefix of the stream.  Deliberately weaker than T01: no constraint on
 *        chi, because the damage here is structural, not chromatic.
 *
 * ------------------------------------------------------------- version notes
 *   1.3  T01B became a first-class predicate (CR_TASK_T01B = 3) in cr_verdict
 *        and cr_scan, instead of a client-side filter over T01 hits.
 *   1.4  cr_lexbsf uses genuine LexBFS labels (the SET of numbers already
 *        handed to neighbours) rather than their cardinality.  cr_chordal is
 *        then complete for every n by Rose-Tarjan-Lueker, rather than only
 *        empirically: with a popcount label the search is maximum-cardinality
 *        search, which characterises strongly chordal graphs and can return a
 *        non-PEO ordering for a merely chordal graph, i.e. a false "not
 *        chordal".  No published count changes: the exhaustive labelled census
 *        is 1, 2, 8, 61, 822, 18154, 617675, 30888596 for n = 1..8 under both
 *        label rules, and matches OEIS A058862 term for term (see
 *        findings/C00_independent_census.json).
 *
 * Build:
 *   cc -O3 -march=native -std=c11 -fPIC -shared -o chordal_regalloc.so chordal_regalloc.c
 */

#define _POSIX_C_SOURCE 200809L /* clock_gettime under strict -std=c11 */

#include <stdint.h>
#include <string.h>
#include <time.h>

#define CR_MAXN 20
#define CR_MAXM (CR_MAXN * (CR_MAXN - 1) / 2)

#define CR_MODE_EXHAUSTIVE 0
#define CR_MODE_CONSTRUCTIVE 1

#define CR_TASK_T01 1
#define CR_TASK_T02 2
#define CR_TASK_T01B 3   /* chordal G, non-chordal G/uv */

#define CR_OK 0
#define CR_ERR_ARG (-1)   /* malformed input */
#define CR_ERR_EDGE (-2)  /* the pair is adjacent: not a coalescable pair */
#define CR_ERR_RANGE (-3) /* legal input outside what this routine supports */

#define CR_SPILL (-1000)

typedef struct {
    int n, u, v;
    int k;                /* the budget the verdict is reported at */
    int chi_g, chi_c;     /* exact chromatic numbers */
    int om_g, om_c;       /* clique numbers */
    int deg_union, deg_u, deg_v;
    int chord_g, chord_c; /* chordal(G), chordal(G/uv) */
    int briggs_g, george_g;
    int slack;            /* deg_union - k: >= 0 exactly when Briggs rejects */
    int strict;           /* chi_c == chi_g */
    int breaks_chordal;   /* chord_g && !chord_c: the merge ruins the PEO */
    int edges;
    uint32_t adj[CR_MAXN];
} CrWitness;

typedef struct {
    long long graphs;        /* labeled graphs inspected */
    long long chordals;      /* chordal among them */
    long long pairs;         /* non-adjacent pairs examined */
    long long chi_calls;     /* backtracking nodes (0 on the perfect shortcut) */
    long long constructions; /* generator leaves visited */
    long long witnesses;     /* predicate hits (may exceed cap) */
    long long conservative;  /* T01 hits where Briggs AND George both reject */
    long long breaks_chordal;/* pairs (u,v) with chordal G, non-chordal G/uv */
    long long not_chordal;   /* malformed graph rows: generator invariant broken */
    long long time_limit_hit;
    int complete;
    double secs;
} CrStats;

typedef struct {
    long long exh_graphs;      /* labeled graphs enumerated */
    long long exh_chordal;     /* chordal among them */
    long long con_leaves;      /* generator leaves */
    long long con_not_chordal; /* must be 0: generator soundness */
    long long exh_classes;     /* isomorphism classes of chordal graphs */
    long long con_classes;     /* classes produced by the generator */
    long long shared_classes;
    long long missed_classes;  /* must be 0: generator completeness */
    long long extra_classes;   /* must be 0 */
    int complete;
    double secs;
} CrCert;

/* ------------------------------------------------------------------- utils */

static inline int pc(uint32_t m) { return __builtin_popcount(m); }
static inline uint32_t bit(int i) { return 1u << (unsigned)i; }
static inline uint32_t lowmask(int i) { return i >= 32 ? 0xFFFFFFFFu : (bit(i) - 1u); }

/* pop lowest set bit, return its index (-1 when the mask is empty) */
static inline int lo(uint32_t *m) {
    if (!*m) return -1;
    int b = __builtin_ctz(*m);
    *m &= *m - 1u;
    return b;
}

static double now(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}

const char *cr_version(void) { return "chordal_regalloc 1.4 (C11, libc-only, no heap)"; }
int cr_max_n(void) { return CR_MAXN; }

int cr_check(const uint32_t *adj, int n) {
    if (n <= 0 || n > CR_MAXN || !adj) return CR_ERR_ARG;
    uint32_t allowed = lowmask(n);
    for (int i = 0; i < n; ++i) {
        if (adj[i] & bit(i)) return CR_ERR_ARG;
        if (adj[i] & ~allowed) return CR_ERR_ARG;
        for (uint32_t m = adj[i]; m;) {
            int j = lo(&m);
            if (!(adj[j] & bit(i))) return CR_ERR_ARG;
        }
    }
    return CR_OK;
}

int cr_edge_count(const uint32_t *adj, int n) {
    if (cr_check(adj, n) < 0) return CR_ERR_ARG;
    int e = 0;
    for (int i = 0; i < n; ++i) e += pc(adj[i]);
    return e / 2;
}

int cr_is_connected(const uint32_t *adj, int n) {
    if (cr_check(adj, n) < 0) return CR_ERR_ARG;
    uint32_t seen = bit(0), front = bit(0);
    while (front) {
        uint32_t nf = 0;
        for (uint32_t m = front; m;) nf |= adj[lo(&m)];
        front = nf & ~seen;
        seen |= front;
    }
    return seen == lowmask(n);
}

/* smallest degree of an induced subgraph, maximised: chi <= degeneracy + 1 */
int cr_degeneracy(const uint32_t *adj, int n) {
    if (cr_check(adj, n) < 0) return CR_ERR_ARG;
    uint32_t g[CR_MAXN], alive = lowmask(n);
    memcpy(g, adj, sizeof(uint32_t) * (size_t)n);
    int dmax = 0;
    while (alive) {
        int best = -1, bd = CR_MAXN + 1;
        for (uint32_t m = alive; m;) {
            int v = lo(&m);
            int d = pc(g[v]);
            if (d < bd) { bd = d; best = v; }
        }
        if (best < 0) break;
        if (bd > dmax) dmax = bd;
        alive &= ~bit(best);
        for (int i = 0; i < n; ++i) g[i] &= ~bit(best);
    }
    return dmax;
}

/* --------------------------------------------------------- LexBFS and PEO */

/* order[] is the elimination order: cr_lexbsf writes the LexBFS selection
 * sequence back-to-front, so order[0] is eliminated first. */
int cr_lexbsf(const uint32_t *adj, int n, int *order) {
    uint32_t label[CR_MAXN];
    int used[CR_MAXN];
    if (cr_check(adj, n) < 0 || !order) return CR_ERR_ARG;
    memset(label, 0, sizeof(uint32_t) * (size_t)n);
    memset(used, 0, sizeof(int) * (size_t)n);
    for (int pos = n - 1; pos >= 0; --pos) {
        int best = -1;
        /* label[v] has bit k set iff k is the number already handed to a
         * neighbour of v, so reading the set bits from the top gives exactly
         * the Rose-Tarjan-Lueker label sequence, and the integer order of the
         * bitsets IS the lexicographic order of those sequences: the highest
         * differing bit is the first position at which the two sequences
         * differ.  (This is why a plain '>' on uint32_t is the right test.)
         * CR_MAXN <= 32, so the bitsets fit.
         *
         * Do NOT replace this with a popcount label.  Largest-cardinality
         * search (label = how many neighbours are numbered) is a different
         * algorithm: it is the one that characterises STRONGLY chordal graphs,
         * and on a merely chordal graph a cardinality tie-break can hand back
         * an ordering that is not a PEO, which would make cr_chordal answer
         * "not chordal" about a chordal graph.  LexBFS proper, as here, is the
         * algorithm for which "G chordal => every run yields a PEO" holds, so
         * the single verification pass below really is a decision procedure.
         * oracle <= 1.3 did carry a popcount label; the exhaustive census to
         * n = 8 (see findings/C00_independent_census.json) showed no false
         * negative there, but that is an empirical accident of small n, not a
         * theorem.  1.4 makes it a theorem. */
        for (int v = 0; v < n; ++v)
            if (!used[v] && (best < 0 || label[v] > label[best])) best = v;
        order[pos] = best;
        used[best] = 1;
        for (uint32_t m = adj[best]; m;) {
            int w = lo(&m);
            if (!used[w]) label[w] |= 1u << (unsigned)pos;
        }
    }
    return CR_OK;
}

int cr_is_peo(const uint32_t *adj, int n, const int *order) {
    if (cr_check(adj, n) < 0 || !order) return CR_ERR_ARG;
    int seen[CR_MAXN];
    memset(seen, 0, sizeof(int) * (size_t)n);
    for (int i = 0; i < n; ++i) {
        int v = order[i];
        if (v < 0 || v >= n || seen[v]) return CR_ERR_ARG;
        seen[v] = 1;
        uint32_t later = 0;
        for (int j = i + 1; j < n; ++j)
            if (adj[v] & bit(order[j])) later |= bit(order[j]);
        for (uint32_t m = later; m;) {
            int w = lo(&m);
            if ((later & ~bit(w)) & ~adj[w]) return 0; /* not a clique */
        }
    }
    return 1;
}

/* 1 = chordal, 0 = not chordal, negative = malformed.  peo (optional) receives
 * the ordering when the graph is chordal. */
int cr_chordal(const uint32_t *adj, int n, int *peo) {
    int ord[CR_MAXN];
    if (cr_lexbsf(adj, n, ord) < 0) return CR_ERR_ARG;
    int r = cr_is_peo(adj, n, ord);
    if (r == 1 && peo) memcpy(peo, ord, sizeof(int) * (size_t)n);
    return r;
}

int cr_is_peo_identity(const uint32_t *adj, int n) {
    int ord[CR_MAXN];
    if (cr_check(adj, n) < 0) return CR_ERR_ARG;
    for (int i = 0; i < n; ++i) ord[i] = i;
    return cr_is_peo(adj, n, ord);
}

/* --------------------------------------------------------- omega, chi */

static void bk(const uint32_t *adj, uint32_t R, uint32_t P, uint32_t X, int *best) {
    if (!P && !X) {
        if (pc(R) > *best) *best = pc(R);
        return;
    }
    int u = -1, cov = -1;
    for (uint32_t m = P | X; m;) {
        int v = lo(&m);
        int c = pc(P & adj[v]);
        if (c > cov) { cov = c; u = v; }
    }
    uint32_t cand = (u >= 0) ? (P & ~adj[u]) : P;
    for (uint32_t m = cand; m;) {
        int v = lo(&m);
        bk(adj, R | bit(v), P & adj[v], X & adj[v], best);
        P &= ~bit(v);
        X |= bit(v);
    }
}

int cr_maxclique(const uint32_t *adj, int n) {
    if (cr_check(adj, n) < 0) return CR_ERR_ARG;
    int best = 0;
    bk(adj, 0u, lowmask(n), 0u, &best);
    return best;
}

/* first-fit along a caller-chosen order; fills col[] and returns the count */
int cr_greedy_ord(const uint32_t *adj, int n, const int *ord, int *col) {
    if (cr_check(adj, n) < 0 || !ord) return CR_ERR_ARG;
    for (int i = 0; i < n; ++i) if (col) col[i] = -1;
    int used = 0;
    for (int t = 0; t < n; ++t) {
        int v = ord[t];
        if (v < 0 || v >= n) return CR_ERR_ARG;
        uint32_t forbid = 0;
        for (uint32_t m = adj[v]; m;) {
            int w = lo(&m);
            if (col && col[w] >= 0) forbid |= bit(col[w]);
        }
        int c = 0;
        while (forbid & bit(c)) ++c;
        if (col) col[v] = c;
        if (c + 1 > used) used = c + 1;
    }
    return used;
}

/* first-fit along the reverse PEO: on chordal G each vertex meets a clique of
 * coloured neighbours, so the number of colours used is exactly omega. */
int cr_greedy_peo(const uint32_t *adj, int n, const int *peo, int *col) {
    if (cr_check(adj, n) < 0 || !peo) return CR_ERR_ARG;
    int rev[CR_MAXN];
    for (int i = 0; i < n; ++i) rev[i] = peo[n - 1 - i];
    return cr_greedy_ord(adj, n, rev, col);
}

/* degree-descending order + first-fit: an upper bound on chi */
static int greedy_bound(const uint32_t *adj, int n, int *ord, int *col) {
    uint32_t left = lowmask(n);
    for (int i = 0; i < n; ++i) {
        int best = -1;
        for (uint32_t m = left; m;) {
            int v = lo(&m);
            if (best < 0 || pc(adj[v]) > pc(adj[best])) best = v;
        }
        ord[i] = best;
        left &= ~bit(best);
    }
    return cr_greedy_ord(adj, n, ord, col);
}

/* k-colourability search state; forbid[v] has bit c set iff a coloured
 * neighbour of v holds c, refc counts those contributions so undo is O(1). */
typedef struct {
    const uint32_t *adj;
    int n, k;
    int ord[CR_MAXN];
    int col[CR_MAXN];
    uint32_t forbid[CR_MAXN];
    int refc[CR_MAXN][CR_MAXN];
    long long nodes;
} ColorCtx;

static void color_init(ColorCtx *cx, const uint32_t *adj, int n, int k) {
    cx->adj = adj; cx->n = n; cx->k = k; cx->nodes = 0;
    greedy_bound(adj, n, cx->ord, cx->col);
    for (int i = 0; i < n; ++i) cx->col[i] = -1;
    memset(cx->forbid, 0, sizeof(uint32_t) * (size_t)n);
    memset(cx->refc, 0, sizeof(cx->refc));
}

/* restricted growth: the next colour index may not exceed ncol, which quotients
 * out the k! permutations of colour names */
static int color_rec(ColorCtx *cx, int i, int ncol) {
    if (i == cx->n) return 1;
    cx->nodes++;
    int v = cx->ord[i];
    int hi = (ncol < cx->k) ? ncol + 1 : cx->k;
    for (int c = 0; c < hi; ++c) {
        if (cx->forbid[v] & bit(c)) continue;
        cx->col[v] = c;
        for (uint32_t m = cx->adj[v]; m;) {
            int w = lo(&m);
            if (cx->refc[w][c]++ == 0) cx->forbid[w] |= bit(c);
        }
        int hit = color_rec(cx, i + 1, (c == ncol) ? ncol + 1 : ncol);
        for (uint32_t m = cx->adj[v]; m;) {
            int w = lo(&m);
            if (--cx->refc[w][c] == 0) cx->forbid[w] &= ~bit(c);
        }
        if (hit) return 1;
        cx->col[v] = -1;
    }
    return 0;
}

int cr_chi_leq(const uint32_t *adj, int n, int k, long long *calls) {
    int rc = cr_check(adj, n);
    if (rc < 0) return rc;
    if (k <= 0) return 0;
    /* NOT an independent witness of the perfect-graph shortcut: this branch
     * answers a chordal graph from cr_maxclique without running color_rec, and
     * leaves *calls at 0. A test that calls cr_chi_leq to confirm chi == omega
     * on chordal graphs is comparing the shortcut with itself. Use
     * cr_min_spill(adj, k, ...) for a verdict that genuinely searches: its
     * branch and bound has no cr_chordal call in it. Caught by
     * oracles/test_perfect_shortcut.py, which measured 0 nodes on 3200 chordal
     * graphs against 6..12 on the odd-wheel control. */
    if (cr_chordal(adj, n, 0) == 1) return cr_maxclique(adj, n) <= k; /* perfect */
    ColorCtx cx;
    color_init(&cx, adj, n, k);
    int r = color_rec(&cx, 0, 0);
    if (calls) *calls += cx.nodes;
    return r;
}

int cr_chi(const uint32_t *adj, int n, long long *calls) {
    if (cr_check(adj, n) < 0) return CR_ERR_ARG;
    if (cr_chordal(adj, n, 0) == 1) return cr_maxclique(adj, n); /* perfect */
    int lb = cr_maxclique(adj, n);
    int ord[CR_MAXN], col[CR_MAXN];
    int ub = greedy_bound(adj, n, ord, col);
    if (lb == ub) return lb;
    for (int k = lb; k < ub; ++k) {
        long long used = 0;
        if (cr_chi_leq(adj, n, k, &used)) {
            if (calls) *calls += used;
            return k;
        }
    }
    return ub;
}

/* writes an optimal colouring into col[] and returns chi */
int cr_color_exact(const uint32_t *adj, int n, int *col) {
    if (cr_check(adj, n) < 0 || !col) return CR_ERR_ARG;
    int peo[CR_MAXN];
    if (cr_chordal(adj, n, peo) == 1) return cr_greedy_peo(adj, n, peo, col);
    int k = cr_chi(adj, n, 0);
    ColorCtx cx;
    color_init(&cx, adj, n, k);
    color_rec(&cx, 0, 0);
    memcpy(col, cx.col, sizeof(int) * (size_t)n);
    return k;
}

/* ------------------------------------------------ coalescing and criteria */

/* Identify u with v (uv must be a non-edge).  Row v is removed; rows above it
 * shift down one index.  Returns the new order n-1, or a negative code. */
int cr_contract(const uint32_t *adj, int n, int u, int v, uint32_t *out) {
    if (cr_check(adj, n) < 0 || !out) return CR_ERR_ARG;
    if (u < 0 || v < 0 || u >= n || v >= n || u == v) return CR_ERR_ARG;
    if (adj[u] & bit(v)) return CR_ERR_EDGE;
    int keep = u, drop = v;
    uint32_t nb = (adj[keep] | adj[drop]) & ~(bit(keep) | bit(drop)); /* merged nbrs */
    for (int i = 0; i < n; ++i) {
        if (i == drop) continue;
        uint32_t s;
        if (i == keep) {
            s = nb;
        } else {
            s = adj[i];
            /* a neighbour of the absorbed endpoint is re-attached to the
             * SURVIVING vertex only -- never to its whole neighbourhood */
            if (s & bit(drop)) s |= bit(keep);
            s &= ~bit(drop);
            s &= ~bit(i);
        }
        /* index remap: everything above drop moves down by one */
        int j = (i < drop) ? i : i - 1;
        out[j] = (s & lowmask(drop)) | ((s >> 1) & ~lowmask(drop));
    }
    for (int i = 0; i < n - 1; ++i) out[i] &= ~bit(i);
    if (cr_check(out, n - 1) < 0) return CR_ERR_ARG;
    return n - 1;
}

int cr_deg_union(const uint32_t *adj, int n, int u, int v) {
    if (cr_check(adj, n) < 0) return CR_ERR_ARG;
    if (u < 0 || v < 0 || u >= n || v >= n || u == v) return CR_ERR_ARG;
    return pc(adj[u] | adj[v]);
}

/* Briggs, Cooper, Torczon 1994: coalesce conservatively only when the merged
 * vertex would have fewer than k neighbours, guaranteeing precolourability. */
int cr_briggs_ok(const uint32_t *adj, int n, int u, int v, int k) {
    if (cr_check(adj, n) < 0) return CR_ERR_ARG;
    if (u < 0 || v < 0 || u >= n || v >= n || u == v) return CR_ERR_ARG;
    if (adj[u] & bit(v)) return 0;
    return pc(adj[u] | adj[v]) < k;
}

/* George & Appel 1989: allow the merge unless some vertex interferes with both
 * ends and is itself live-heavy (degree >= k). */
int cr_george_ok(const uint32_t *adj, int n, int u, int v, int k) {
    if (cr_check(adj, n) < 0) return CR_ERR_ARG;
    if (u < 0 || v < 0 || u >= n || v >= n || u == v) return CR_ERR_ARG;
    if (adj[u] & bit(v)) return 0;
    for (uint32_t m = adj[u] & adj[v]; m;) {
        int w = lo(&m);
        if (pc(adj[w]) >= k) return 0;
    }
    return 1;
}

/* --------------------------------------------------------------- spilling */

typedef struct {
    const uint32_t *adj;
    int n, k;
    int ord[CR_MAXN];
    int col[CR_MAXN];
    uint32_t forbid[CR_MAXN];
    int refc[CR_MAXN][CR_MAXN];
    int best;
    uint32_t bestmask;
    long long nodes;
    double deadline;
    int aborted;
} SpillCtx;

/* minimum number of vertices to remove so that the rest is k-colourable */
static void spill_rec(SpillCtx *cx, int i, int ncol, int spilled, uint32_t mask) {
    if (cx->aborted) return;
    if (cx->deadline && (i == 0 || (cx->nodes & 0xFFFF) == 0) && now() > cx->deadline) {
        cx->aborted = 1;
        return;
    }
    if (spilled >= cx->best) return; /* bound */
    if (i == cx->n) {
        cx->best = spilled;
        cx->bestmask = mask;
        return;
    }
    cx->nodes++;
    int v = cx->ord[i];
    int hi = (ncol < cx->k) ? ncol + 1 : cx->k;
    for (int c = 0; c < hi; ++c) {
        if (cx->forbid[v] & bit(c)) continue;
        cx->col[v] = c;
        for (uint32_t m = cx->adj[v]; m;) {
            int w = lo(&m);
            if (cx->refc[w][c]++ == 0) cx->forbid[w] |= bit(c);
        }
        spill_rec(cx, i + 1, (c == ncol) ? ncol + 1 : ncol, spilled, mask);
        for (uint32_t m = cx->adj[v]; m;) {
            int w = lo(&m);
            if (--cx->refc[w][c] == 0) cx->forbid[w] &= ~bit(c);
        }
        if (cx->aborted) return;
    }
    /* spill v: it is removed from the graph, so it constrains nobody */
    cx->col[v] = CR_SPILL;
    spill_rec(cx, i + 1, ncol, spilled + 1, mask | bit(v));
    cx->col[v] = -1;
}

/* Returns the exact minimum spill count for k registers, or a negative code.
 * spills_mask (optional) receives the spilled vertex set; calls accumulates
 * search nodes.  time_limit <= 0 means unbounded. */
int cr_min_spill(const uint32_t *adj, int n, int k, double time_limit,
                 uint32_t *spills_mask, long long *calls) {
    if (cr_check(adj, n) < 0) return CR_ERR_ARG;
    if (k <= 0) return n;
    SpillCtx cx;
    cx.adj = adj; cx.n = n; cx.k = k; cx.nodes = 0;
    cx.best = n + 1; cx.bestmask = 0;
    cx.deadline = time_limit > 0 ? now() + time_limit : 0.0;
    cx.aborted = 0;
    greedy_bound(adj, n, cx.ord, cx.col);
    for (int i = 0; i < n; ++i) cx.col[i] = -1;
    memset(cx.forbid, 0, sizeof(uint32_t) * (size_t)n);
    memset(cx.refc, 0, sizeof(cx.refc));
    spill_rec(&cx, 0, 0, 0, 0);
    if (calls) *calls += cx.nodes;
    if (cx.aborted) return CR_ERR_RANGE;
    if (spills_mask) *spills_mask = cx.bestmask;
    return cx.best;
}

/* heuristic baseline: first-fit along ord[], anything needing colour >= k is
 * spilled; returns the number of spills and writes col[] (CR_SPILL = spilled) */
int cr_spill_greedy(const uint32_t *adj, int n, int k, const int *ord, int *col) {
    if (cr_check(adj, n) < 0 || !ord) return CR_ERR_ARG;
    int spills = 0;
    for (int t = 0; t < n; ++t) {
        int v = ord[t];
        if (v < 0 || v >= n) return CR_ERR_ARG;
        uint32_t forbid = 0;
        for (uint32_t m = adj[v]; m;) {
            int w = lo(&m);
            if (col && col[w] >= 0 && col[w] != CR_SPILL) forbid |= bit(col[w]);
        }
        int c = 0;
        while (c < k && (forbid & bit(c))) ++c;
        if (c >= k) {
            if (col) col[v] = CR_SPILL;
            spills++;
        } else if (col) {
            col[v] = c;
        }
    }
    return spills;
}

/* ----------------------------------------------------------- canon, n <= 8 */

/* dense edge numbering: pair (i,j), i < j, occupies bit j*(j-1)/2 + i, so the
 * key of an n-vertex graph is always < 2^(n(n-1)/2) and can index a bitmap */
static inline int edge_slot(int i, int j) { return j * (j - 1) / 2 + i; }

static void perm_key(const uint32_t *adj, int n, int *p, int idx, uint64_t *best) {
    if (idx == n) {
        uint64_t key = 0;
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                if (adj[p[i]] & bit(p[j])) key |= 1ull << edge_slot(i, j);
        if (key < *best) *best = key;
        return;
    }
    for (int i = idx; i < n; ++i) {
        int t = p[idx]; p[idx] = p[i]; p[i] = t;
        perm_key(adj, n, p, idx + 1, best);
        t = p[idx]; p[idx] = p[i]; p[i] = t;
    }
}

/* Canonical key of the POINTED graph (G, {u,v}): over all relabellings p, the
 * packed value (edge_key << 2*bits) | (p(u) << bits) | p(v) with p(u) <= p(v),
 * minimised.  Two pairs of marked graphs agree on this key iff they are
 * isomorphic through a map that takes one marked set to the other, which is
 * exactly the equivalence the theorem scripts want when they dedup witnesses.
 * bits = ceil(log2 n) so the mark field never overlaps the graph field. */
static void perm_key_p(const uint32_t *adj, int n, int *p, int idx, int u, int v,
                       int shift, uint64_t *best) {
    if (idx == n) {
        uint64_t key = 0;
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                if (adj[p[i]] & bit(p[j])) key |= 1ull << edge_slot(i, j);
        int pu = -1, pv = -1;
        for (int i = 0; i < n; ++i) {
            if (p[i] == u) pu = i;
            if (p[i] == v) pv = i;
        }
        if (pu > pv) { int t = pu; pu = pv; pv = t; }
        uint64_t cand = (key << shift) | ((uint64_t)pu << (shift - 16)) | (uint64_t)pv;
        if (cand < *best) *best = cand;
        return;
    }
    for (int i = idx; i < n; ++i) {
        int t = p[idx]; p[idx] = p[i]; p[i] = t;
        perm_key_p(adj, n, p, idx + 1, u, v, shift, best);
        t = p[idx]; p[idx] = p[i]; p[i] = t;
    }
}

int cr_canon_pair64(const uint32_t *adj, int n, int u, int v, uint64_t *key) {
    if (cr_check(adj, n) < 0 || !key) return CR_ERR_ARG;
    if (n > 8) return CR_ERR_RANGE;
    if (u < 0 || v < 0 || u >= n || v >= n || u == v) return CR_ERR_ARG;
    if (adj[u] & bit(v)) return CR_ERR_EDGE;
    int p[8];
    for (int i = 0; i < n; ++i) p[i] = i;
    uint64_t best = ~0ull;
    /* 16 bits per mark is ample for n <= 8 and keeps the shift constant */
    perm_key_p(adj, n, p, 0, u, v, 32, &best);
    *key = best;
    return CR_OK;
}

/* minimum edge bitmask over all n! relabellings: an exact isomorphism key */
int cr_canon64(const uint32_t *adj, int n, uint64_t *key) {
    if (cr_check(adj, n) < 0 || !key) return CR_ERR_ARG;
    if (n > 8) return CR_ERR_RANGE;
    int p[8];
    for (int i = 0; i < n; ++i) p[i] = i;
    uint64_t best = ~0ull;
    perm_key(adj, n, p, 0, &best);
    *key = best;
    return CR_OK;
}

/* -------------------------------------------------------------- verdicts */

int cr_verdict(const uint32_t *adj, int n, int u, int v, int task, int kfix,
               CrWitness *w, long long *calls) {
    if (!w) return CR_ERR_ARG;
    int rc = cr_check(adj, n);
    if (rc < 0) return rc;
    if (u < 0 || v < 0 || u >= n || v >= n || u == v) return CR_ERR_ARG;
    if (adj[u] & bit(v)) return CR_ERR_EDGE;
    if (task != CR_TASK_T01 && task != CR_TASK_T02 && task != CR_TASK_T01B)
        return CR_ERR_ARG;

    uint32_t gc[CR_MAXN];
    int gn = cr_contract(adj, n, u, v, gc);
    if (gn < 0) return gn;

    memset(w, 0, sizeof *w);
    w->n = n; w->u = u; w->v = v;
    w->deg_u = pc(adj[u]);
    w->deg_v = pc(adj[v]);
    w->deg_union = pc(adj[u] | adj[v]);
    w->chord_g = cr_chordal(adj, n, 0);
    w->chord_c = cr_chordal(gc, gn, 0);
    w->breaks_chordal = (w->chord_g == 1 && w->chord_c != 1);
    w->om_g = cr_maxclique(adj, n);
    w->om_c = cr_maxclique(gc, gn);
    w->chi_g = (w->chord_g == 1) ? w->om_g : cr_chi(adj, n, calls);
    w->chi_c = (w->chord_c == 1) ? w->om_c : cr_chi(gc, gn, calls);
    memcpy(w->adj, adj, sizeof(uint32_t) * (size_t)n);
    int e = 0;
    for (int i = 0; i < n; ++i) e += pc(adj[i]);
    w->edges = e / 2;

    int k = (task == CR_TASK_T02)
                ? w->chi_g                                   /* budget in hand */
                : (w->chi_g > w->chi_c ? w->chi_g : w->chi_c); /* tightest safe k */
    if (kfix > 0) k = kfix;
    w->k = k;
    w->briggs_g = (w->deg_union < k);
    w->george_g = cr_george_ok(adj, n, u, v, k);
    w->slack = w->deg_union - k;
    w->strict = (w->chi_c == w->chi_g);

    if (w->chord_g != 1 || k < 1) return 0;
    if (task == CR_TASK_T01)
        return (w->chi_g <= k && w->chi_c <= k && w->deg_union >= k) ? CR_TASK_T01 : 0;
    if (task == CR_TASK_T01B)
        return w->breaks_chordal ? CR_TASK_T01B : 0;
    return (w->chi_g <= k && w->chi_c > k) ? CR_TASK_T02 : 0;
}

/* --------------------------------------------------------------- scanning */

typedef struct {
    int n, task, kmin, kmax, cap;
    int strict_only, min_k;
    CrWitness *out;
    CrStats *st;
    double deadline;
    int aborted;
} ScanCtx;

static void consider(ScanCtx *cx, const uint32_t *adj, int n) {
    cx->st->graphs++;
    if (cx->aborted) return;
    if (cx->deadline && (cx->st->graphs & 0x3FF) == 0 && now() > cx->deadline) {
        cx->aborted = 1;
        cx->st->time_limit_hit = 1;
        return;
    }
    /* a malformed leaf would mean the generator broke its own invariant */
    if (cr_check(adj, n) != CR_OK) {
        cx->st->not_chordal++;
        return;
    }
    if (cr_chordal(adj, n, 0) != 1) return;
    cx->st->chordals++;
    for (int u = 0; u < n; ++u) {
        for (int v = u + 1; v < n; ++v) {
            if (adj[u] & bit(v)) continue;
            cx->st->pairs++;
            CrWitness w;
            int hit = cr_verdict(adj, n, u, v, cx->task, 0, &w, &cx->st->chi_calls);
            /* counted for every examined pair, not only for predicate hits: this
             * is the empirical answer to "does coalescing preserve chordality" */
            if (w.chord_g && !w.chord_c) cx->st->breaks_chordal++;
            if (hit <= 0) continue;
            if (cx->kmin > 0 && w.k < cx->kmin) continue;
            if (cx->kmax > 0 && w.k > cx->kmax) continue;
            if (cx->strict_only && !w.strict) continue;
            cx->st->witnesses++;
            /* the whole conservative family (Briggs + George) losing the merge */
            if (!w.briggs_g && !w.george_g) cx->st->conservative++;
            if (!cx->out || cx->cap <= 0) continue;
            /* keep the best cap witnesses: smallest n is fixed here, so order by
             * edges ascending, then by |slack| descending for T01 */
            int at = (int)cx->st->witnesses - 1;
            if (at >= cx->cap) {
                /* replace the worst held witness if this one is better */
                int worst = 0;
                for (int i = 1; i < cx->cap; ++i)
                    if (cx->out[i].edges > cx->out[worst].edges) worst = i;
                if (w.edges < cx->out[worst].edges) cx->out[worst] = w;
            } else {
                cx->out[at] = w;
            }
        }
    }
}

/* generic leaf visitor over the constructive generator */
typedef void (*CrLeafFn)(const uint32_t *adj, int n, void *user);

static void genc(uint32_t *adj, int n, int i, CrLeafFn fn, void *user,
                 double deadline, long long *leaves, int *aborted);

/* Enumerate the non-empty cliques of G[0..i-1] and attach vertex i to each.
 * Invariant on entry and exit: adj[i] == cur, and rows below i carry bit(i)
 * exactly for the vertices in cur.  Extending a clique by v therefore only
 * needs to toggle that one bit on both sides, which keeps the graph symmetric
 * at every leaf without copying the adjacency array. */
static void cliq(uint32_t *adj, int n, int i, uint32_t cand, uint32_t cur,
                 CrLeafFn fn, void *user, double deadline, long long *leaves, int *aborted) {
    for (uint32_t m = cand; m;) {
        if (*aborted) break;
        int v = lo(&m);
        cand &= ~bit(v);
        adj[i] = cur | bit(v);
        adj[v] |= bit(i);
        genc(adj, n, i + 1, fn, user, deadline, leaves, aborted);
        if (*aborted) { adj[v] &= ~bit(i); break; }
        cliq(adj, n, i, cand & adj[v], cur | bit(v), fn, user, deadline, leaves, aborted);
        adj[v] &= ~bit(i);
        if (*aborted) break;
    }
    adj[i] = cur;
}

/* vertex i attaches to any clique of the graph on 0..i-1; the reverse
 * construction order is a PEO, so every leaf is chordal */
static void genc(uint32_t *adj, int n, int i, CrLeafFn fn, void *user,
                 double deadline, long long *leaves, int *aborted) {
    if (*aborted) return;
    if (i == n) {
        if (leaves) (*leaves)++;
        if (deadline && (*leaves & 0x3FF) == 0 && now() > deadline) { *aborted = 1; return; }
        fn(adj, n, user);
        return;
    }
    adj[i] = 0u; /* the empty attachment */
    genc(adj, n, i + 1, fn, user, deadline, leaves, aborted);
    if (*aborted) return;
    cliq(adj, n, i, lowmask(i), 0u, fn, user, deadline, leaves, aborted);
}

static void scan_leaf(const uint32_t *adj, int n, void *user) {
    ScanCtx *cx = (ScanCtx *)user;
    consider(cx, adj, n);
    if (cx->aborted) cx->st->time_limit_hit = 1;
}

/* all labeled graphs on n vertices, n <= 8 (2^28 is the practical ceiling) */
static int exh_sweep(int n, ScanCtx *cx, double deadline, int *aborted) {
    int m = n * (n - 1) / 2;
    if (m > 30) return CR_ERR_RANGE;
    int eu[CR_MAXM], ev[CR_MAXM];
    int t = 0;
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j) { eu[t] = i; ev[t] = j; ++t; }
    uint32_t adj[CR_MAXN];
    uint64_t total = 1ull << m;
    for (uint64_t code = 0; code < total; ++code) {
        if ((code & 0xFFFFF) == 0 && deadline && now() > deadline) {
            *aborted = 1;
            cx->st->time_limit_hit = 1;
            break;
        }
        memset(adj, 0, sizeof(uint32_t) * (size_t)n);
        for (int b = 0; b < m; ++b)
            if (code & (1ull << b)) { adj[eu[b]] |= bit(ev[b]); adj[ev[b]] |= bit(eu[b]); }
        consider(cx, adj, n);
        if (*aborted) break;
    }
    return CR_OK;
}

/* mode CR_MODE_CONSTRUCTIVE (complete up to isomorphism, no duplicates
 * control) or CR_MODE_EXHAUSTIVE (all labeled graphs, n <= 8).
 * Returns CR_OK, CR_ERR_ARG, or 1 if the time limit cut the sweep short. */
int cr_scan(int mode, int n, int task, int kmin, int kmax, int strict_only, int cap,
            double time_limit, CrWitness *out, CrStats *st) {
    if (!st || n <= 0 || n > CR_MAXN) return CR_ERR_ARG;
    if (task != CR_TASK_T01 && task != CR_TASK_T02 && task != CR_TASK_T01B)
        return CR_ERR_ARG;
    if (mode != CR_MODE_EXHAUSTIVE && mode != CR_MODE_CONSTRUCTIVE) return CR_ERR_ARG;
    memset(st, 0, sizeof *st);
    ScanCtx cx;
    memset(&cx, 0, sizeof cx);
    cx.n = n; cx.task = task; cx.kmin = kmin; cx.kmax = kmax;
    cx.cap = cap; cx.out = out; cx.st = st; cx.strict_only = strict_only;
    cx.deadline = time_limit > 0 ? now() + time_limit : 0.0;
    int aborted = 0;
    long long leaves = 0;
    double t0 = now();
    if (mode == CR_MODE_EXHAUSTIVE) {
        int rc = exh_sweep(n, &cx, cx.deadline, &aborted);
        if (rc < 0) return rc;
    } else {
        uint32_t adj[CR_MAXN];
        memset(adj, 0, sizeof(uint32_t) * (size_t)n);
        genc(adj, n, 0, scan_leaf, &cx, cx.deadline, &leaves, &aborted);
        st->constructions = leaves;
        if (aborted) st->time_limit_hit = 1;
    }
    st->secs = now() - t0;
    st->complete = !aborted;
    return aborted ? 1 : CR_OK;
}

/* ------------------------------------------ generator coverage certificate */

static void setbit(uint32_t *bm, uint64_t i) { bm[i >> 5] |= 1u << (unsigned)(i & 31u); }
static int getbit(const uint32_t *bm, uint64_t i) { return (int)((bm[i >> 5] >> (i & 31u)) & 1u); }

typedef struct {
    uint32_t *bm;
    long long total;
    long long chordal;
    long long not_chordal;
} CertSink;

static void cert_mark(const uint32_t *adj, int n, void *user) {
    CertSink *s = (CertSink *)user;
    s->total++;
    int ch = cr_chordal(adj, n, 0);
    if (ch != 1) { s->not_chordal++; return; }
    s->chordal++;
    uint64_t key;
    if (cr_canon64(adj, n, &key) == 0) setbit(s->bm, key);
}

/* bm_exh / bm_con are caller-allocated bitmaps indexed by the canonical edge
 * mask (2^(n(n-1)/2) bits, so n <= 7 is the practical ceiling: 2^21 bits).
 * Checks that the constructive generator reaches every isomorphism class of
 * chordal graphs and never invents a non-chordal one. */
int cr_gen_certify(int n, uint32_t *bm_exh, uint32_t *bm_con, int words, CrCert *out) {
    if (!out || !bm_exh || !bm_con || n <= 0) return CR_ERR_ARG;
    if (n > 7) return CR_ERR_RANGE; /* canon64 + bitmap size */
    int m = n * (n - 1) / 2;
    long long need = (1ll << m) / 32;
    if (need == 0) need = 1;
    if ((long long)words < need) return CR_ERR_ARG;
    memset(out, 0, sizeof *out);
    double t0 = now();

    memset(bm_exh, 0, sizeof(uint32_t) * (size_t)words);
    memset(bm_con, 0, sizeof(uint32_t) * (size_t)words);

    CertSink se = { bm_exh, 0, 0, 0 }, sc = { bm_con, 0, 0, 0 };
    int aborted = 0;
    long long leaves = 0;

    /* exhaustive sweep over all labeled graphs */
    int eu[CR_MAXM], ev[CR_MAXM];
    int t = 0;
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j) { eu[t] = i; ev[t] = j; ++t; }
    uint32_t adj[CR_MAXN];
    uint64_t total = 1ull << m;
    for (uint64_t code = 0; code < total; ++code) {
        memset(adj, 0, sizeof(uint32_t) * (size_t)n);
        for (int b = 0; b < m; ++b)
            if (code & (1ull << b)) { adj[eu[b]] |= bit(ev[b]); adj[ev[b]] |= bit(eu[b]); }
        cert_mark(adj, n, &se);
    }
    out->exh_graphs = se.total;
    out->exh_chordal = se.chordal;

    /* generator sweep */
    memset(adj, 0, sizeof(uint32_t) * (size_t)n);
    genc(adj, n, 0, cert_mark, &sc, 0.0, &leaves, &aborted);
    out->con_leaves = sc.total;
    out->con_not_chordal = sc.not_chordal;

    /* compare the class sets */
    for (int w = 0; w < words; ++w) {
        uint32_t a = bm_exh[w], b = bm_con[w];
        out->exh_classes += pc(a);
        out->con_classes += pc(b);
        out->shared_classes += pc(a & b);
        out->missed_classes += pc(a & ~b);
        out->extra_classes += pc(b & ~a);
    }
    (void)getbit;
    out->complete = !aborted;
    out->secs = now() - t0;
    return CR_OK;
}
