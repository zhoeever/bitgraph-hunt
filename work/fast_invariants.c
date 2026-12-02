/* fast_invariants.c — точные инварианты графа для охоты за контрпримером к WOWII #40.
 *
 *   f(G) — наибольшая доля вершин, индуцирующих ЛЕС         = n - tau   (min FVS)
 *   b(G) — наибольшая доля вершин, индуцирующих ДВОУДОЛЬНЫЙ = n - tau_o (min OCT)
 *   p(G) — число покрытия путями: минимум вершинно-непересекающихся простых путей,
 *          покрывающих V (пути НЕ обязаны быть индуцированными).
 *
 * Гипотеза: связный нетривиальный G => ceil((p + b + 1)/2) <= f, т.е. D = p+b+1-2f <= 0.
 *
 * Чистый C11: битовые маски uint32_t (n <= FI_MAX_N), только libc (malloc/free/memset),
 * никакой зависимости от libstdc++/libgcc_s. Branch-and-Bound с ветвлением по вершинам
 * в порядке УБЫВАНИЯ степеней + прямая мемоизация по подмножествам.
 *
 * Семантика совпадает с эталонным Python-кодом hunt_wow40.py:
 *   - ветвление в min_fvs по 2-ядру (любое FVS обязано коснуться ядра);
 *   - ветвление в min_oct по не-двудольной компоненте, верхняя оценка =
 *     "удалить всю компоненту + решить остальные" (старый Python-вариант с
 *     best=pc(comp) занижал OCT на несвязных союзах клик);
 *   - p считается ТОЧНО: перебор всех множеств вершин путей, содержащих head
 *     (head может быть внутренней вершиной; сокращать до максимальных путей
 *     нельзя — p не монотонна по индуцированным подграфам: P3 на {a,b,c} даёт
 *     p({a,c})=2). node_limit <= 0 означает "без лимита" -> inexact = 0.
 *
 * Возврат: 0 = успех; -1 = неверный вход; -2 = память. Код -3 (не уложился в
 * node_limit) оставлен в ABI для совместимости, но f/b/p его больше не возвращают:
 * node_limit управляет только бюджетом ветви B&B, а после его исчерпания движок
 * уходит в точный перебор. Итог: при n <= FI_MAX_N ответ ТОЧНЫЙ всегда.
 */

#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#define FI_MAX_N 22 /* n<=20 — комфортно; 21..22 тяжело, но возможно */
#define FI_SENT ((int8_t)0x80) /* -128: "нет в мемо" */
/* Внутренний потолок узлов для B&B по покрытию: при превышении не сдаёмся, а
 * переключаемся на независимый полный DP (O(3^n/2)) — точность сохраняется. */
#define FI_SOFT_CAP ((int64_t)400000)

/* Бюджет узлов для B&B по f/b. Он НЕ влияет на точность: если B&B не уложился,
 * движок переходит на полный скан подмножеств (2^n, обе ветки точные). Смысл
 * бюджета — не тратить больше ~нескольких мс там, где перебор заведомо быстрее. */
#define FI_BB_NODES ((int64_t)8192)

typedef struct {
    int8_t *memo; /* 1 << n: значения tau для f/b */
    uint8_t *ham; /* 1 << n: на подмножестве есть гамильтонов путь */
    uint32_t *hk; /* 1 << n: Held-Karp, битмаска достижимых концов */
    uint8_t *dp;  /* 1 << n: dp по покрытию путями (fallback) */
    uint32_t uints;
    int n;
} Buf;

static _Thread_local Buf g_buf;
static void buf_free(void);

static int buf_ensure(int n)
{
    uint32_t need = 1u << n;
    if (g_buf.n == n && g_buf.uints == need && g_buf.memo && g_buf.ham && g_buf.hk &&
        g_buf.dp)
        return 0;
    buf_free();
    g_buf.memo = (int8_t *)malloc((size_t)need * sizeof(int8_t));
    g_buf.ham = (uint8_t *)malloc((size_t)need * sizeof(uint8_t));
    g_buf.hk = (uint32_t *)malloc((size_t)need * sizeof(uint32_t));
    g_buf.dp = (uint8_t *)malloc((size_t)need * sizeof(uint8_t));
    if (!g_buf.memo || !g_buf.ham || !g_buf.hk || !g_buf.dp) {
        buf_free();
        return -2;
    }
    g_buf.uints = need;
    g_buf.n = n;
    return 0;
}

static void buf_free(void)
{
    free(g_buf.memo);
    free(g_buf.ham);
    free(g_buf.hk);
    free(g_buf.dp);
    g_buf.memo = NULL;
    g_buf.ham = NULL;
    g_buf.hk = NULL;
    g_buf.dp = NULL;
    g_buf.uints = 0;
    g_buf.n = -1;
}

/* ------------------------------------------------------------- утилиты */

static inline int pc32(uint32_t m)
{
    return __builtin_popcount(m);
}

static inline int lsb32(uint32_t m)
{
    return __builtin_ctz(m);
}

static inline uint32_t lowbit(uint32_t m)
{
    return m & (uint32_t)(-(int32_t)m);
}

static int sanitize(int n, const uint32_t *adj, uint32_t *out)
{
    if (n < 0 || n > FI_MAX_N || !adj || !out)
        return -1;
    uint32_t full = n >= 32 ? 0xFFFFFFFFu : ((1u << n) - 1u);
    for (int i = 0; i < n; i++)
        out[i] = adj[i] & full & ~(1u << (uint32_t)i);
    /* форсируем симметричность: маска без симметрии — мусор, а не граф */
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            uint32_t bi = 1u << (uint32_t)i, bj = 1u << (uint32_t)j;
            int has = (out[i] & bj) || (out[j] & bi);
            if (has) {
                out[i] |= bj;
                out[j] |= bi;
            } else {
                out[i] &= ~bj;
                out[j] &= ~bi;
            }
        }
    }
    return 0;
}

static int comp_count(const uint32_t *adj, uint32_t mask)
{
    int cnt = 0;
    uint32_t rest = mask;
    while (rest) {
        uint32_t start = lowbit(rest);
        rest ^= start;
        uint32_t front = start;
        while (front) {
            uint32_t nb = 0;
            for (uint32_t r = front; r; r &= (uint32_t)(r - 1))
                nb |= adj[lsb32(r)];
            nb &= rest;
            rest &= ~nb;
            front = nb;
        }
        cnt++;
    }
    return cnt;
}

/* 0 — весь G[mask] двудольный; иначе маска первой не-двудольной компоненты. */
static uint32_t nonbip_component(const uint32_t *adj, uint32_t mask)
{
    uint32_t uncolored = mask;
    while (uncolored) {
        int root = lsb32(uncolored);
        int8_t color[FI_MAX_N];
        uint32_t queue[FI_MAX_N];
        int qh = 0, qt = 0, bad = 0;
        uint32_t cm = 1u << (uint32_t)root;
        for (int i = 0; i < FI_MAX_N; i++)
            color[i] = -1;
        color[root] = 0;
        queue[qt++] = (uint32_t)root;
        while (qh < qt) {
            int v = (int)queue[qh++];
            uint32_t nb = adj[v] & mask;
            for (uint32_t r = nb; r; r &= (uint32_t)(r - 1)) {
                int u = lsb32(r);
                if (color[u] < 0) {
                    color[u] = (int8_t)(color[v] ^ 1);
                    cm |= 1u << (uint32_t)u;
                    queue[qt++] = (uint32_t)u;
                } else if (color[u] == color[v]) {
                    bad = 1;
                }
            }
        }
        if (bad)
            return cm;
        uncolored &= ~cm;
    }
    return 0u;
}

static uint32_t two_core(const uint32_t *adj, uint32_t mask)
{
    uint32_t m = mask;
    for (;;) {
        uint32_t drop = 0;
        for (uint32_t r = m; r; r &= (uint32_t)(r - 1)) {
            int v = lsb32(r);
            if (pc32(adj[v] & m) <= 1)
                drop |= 1u << (uint32_t)v;
        }
        if (!drop)
            return m;
        m &= ~drop;
    }
}

/* -------------------------------------------------- нижние оценки (жадные) */

/* Упаковка вершинно-непересекающихся циклов: каждая — минимум один удалённый_vertex. */
static int pack_cycles(const uint32_t *adj, uint32_t core)
{
    int got = 0;
    uint32_t rest = core;
    while (rest) {
        uint32_t c = two_core(adj, rest);
        if (!c)
            break;
        int s = lsb32(c);
        uint32_t nb = adj[s] & c;
        int a = lsb32(nb);
        uint32_t rest2 = nb & ~(1u << (uint32_t)a);
        if (!rest2)
            break;
        int b = lsb32(rest2);
        /* BFS-путь a -> b внутри c \ {s}; вместе с s это цикл */
        int8_t par[FI_MAX_N];
        uint32_t front = 1u << (uint32_t)a;
        uint32_t vis = front | (1u << (uint32_t)s);
        for (int i = 0; i < FI_MAX_N; i++)
            par[i] = -1;
        par[a] = (int8_t)s;
        int found = 0;
        while (front && !found) {
            uint32_t nxt = 0;
            for (uint32_t r = front; r; r &= (uint32_t)(r - 1)) {
                int v = lsb32(r);
                uint32_t cand = adj[v] & c & ~vis;
                for (uint32_t q = cand; q; q &= (uint32_t)(q - 1)) {
                    int u = lsb32(q);
                    vis |= 1u << (uint32_t)u;
                    par[u] = (int8_t)v;
                    nxt |= 1u << (uint32_t)u;
                    if (u == b) {
                        found = 1;
                        break;
                    }
                }
                if (found)
                    break;
            }
            front = nxt;
        }
        if (!found)
            break;
        uint32_t cyc = 1u << (uint32_t)s;
        for (int v = b; v >= 0 && v != s; v = par[v])
            cyc |= 1u << (uint32_t)v;
        rest &= ~cyc;
        got++;
    }
    return got;
}

static int pack_odd(const uint32_t *adj, uint32_t mask)
{
    int got = 0;
    uint32_t rest = mask;
    for (;;) {
        uint32_t c = nonbip_component(adj, rest);
        if (!c)
            break;
        rest &= ~c;
        got++;
    }
    return got;
}

/* Вершины sub в порядке убывания степени внутри ctx (вставка, n<=24 — дешевле qsort). */
static int order_by_deg(const uint32_t *adj, uint32_t sub, uint32_t ctx, int *vout)
{
    int cnt = 0;
    for (uint32_t r = sub; r; r &= (uint32_t)(r - 1)) {
        int v = lsb32(r);
        int d = pc32(adj[v] & ctx);
        int i = cnt++;
        while (i > 0) {
            int pv = vout[i - 1];
            if (pc32(adj[pv] & ctx) >= d)
                break;
            vout[i] = pv;
            i--;
        }
        vout[i] = v;
    }
    return cnt;
}

/* ------------------------------------------------------------ f(G), b(G) */

static int fvs_rec(const uint32_t *adj, uint32_t mask, int8_t *memo, int64_t *nodes,
                   int64_t limit, int *abrt)
{
    if (memo[mask] != FI_SENT)
        return memo[mask];
    if (++(*nodes) > limit && limit > 0) {
        *abrt = 1;
        return 0;
    }
    uint32_t core = two_core(adj, mask);
    if (!core) {
        memo[mask] = 0;
        return 0;
    }
    int ub = pc32(core);
    int lb = pack_cycles(adj, core);
    if (lb >= ub) {
        memo[mask] = (int8_t)ub;
        return ub;
    }
    int verts[FI_MAX_N];
    int cnt = order_by_deg(adj, core, mask, verts);
    int best = ub;
    for (int i = 0; i < cnt; i++) {
        uint32_t bit = 1u << (uint32_t)verts[i];
        uint32_t m2 = mask & ~bit;
        if (1 + pack_cycles(adj, two_core(adj, m2)) >= best)
            continue;
        int sub = fvs_rec(adj, m2, memo, nodes, limit, abrt);
        if (*abrt)
            return 0;
        if (1 + sub < best) {
            best = 1 + sub;
            if (best <= lb)
                break;
        }
    }
    memo[mask] = (int8_t)best;
    return best;
}

static int oct_rec(const uint32_t *adj, uint32_t mask, int8_t *memo, int64_t *nodes,
                   int64_t limit, int *abrt)
{
    if (memo[mask] != FI_SENT)
        return memo[mask];
    if (++(*nodes) > limit && limit > 0) {
        *abrt = 1;
        return 0;
    }
    uint32_t comp = nonbip_component(adj, mask);
    if (!comp) {
        memo[mask] = 0;
        return 0;
    }
    int ub = pc32(comp) + oct_rec(adj, mask & ~comp, memo, nodes, limit, abrt);
    if (*abrt)
        return 0;
    int lb = pack_odd(adj, mask);
    if (lb >= ub) {
        memo[mask] = (int8_t)ub;
        return ub;
    }
    int verts[FI_MAX_N];
    int cnt = order_by_deg(adj, comp, mask, verts);
    int best = ub;
    for (int i = 0; i < cnt; i++) {
        uint32_t m2 = mask & ~(1u << (uint32_t)verts[i]);
        if (1 + pack_odd(adj, m2) >= best)
            continue;
        int sub = oct_rec(adj, m2, memo, nodes, limit, abrt);
        if (*abrt)
            return 0;
        if (1 + sub < best) {
            best = 1 + sub;
            if (best <= lb)
                break;
        }
    }
    memo[mask] = (int8_t)best;
    return best;
}

/* --------------------------------------------- точный скан по подмножествам
 *
 * Fallback-ветка для f и b. Она НЕ приближённая: перебираются ВСЕ подмножества
 * убывающей мощности, первый успех — точный оптимум. Используется, когда B&B не
 * уложился в FI_BB_NODES; на практике перебор при n<=20 стоит 1-100 мс и часто
 * быстрее разросшегося дерева B&B.
 */

/* Быстрая проверка двудольности чистыми битовыми приёмами (BFS-раскраска слоями,
 * без массивов цвета). 1 = двудольный. Отличается от nonbip_component — тем самым
 * это независимая реализация того же предиката. */
static int is_bipartite(const uint32_t *adj, uint32_t mask)
{
    uint32_t uncolored = mask;
    while (uncolored) {
        uint32_t start = lowbit(uncolored);
        uint32_t side[2];
        uint32_t front = start;
        int cur = 0;
        uncolored ^= start;
        side[0] = start;
        side[1] = 0;
        while (front) {
            uint32_t nb = 0;
            for (uint32_t r = front; r; r &= (uint32_t)(r - 1))
                nb |= adj[lsb32(r)];
            if (nb & side[cur])
                return 0; /* ребро внутри доли => нечётный цикл */
            uint32_t nxt = nb & uncolored;
            uncolored &= ~nxt;
            cur ^= 1;
            side[cur] |= nxt;
            front = nxt;
        }
    }
    return 1;
}

static int argmax_deg(const uint32_t *adj, uint32_t pool, uint32_t ctx)
{
    int best = -1, bd = -1;
    for (uint32_t r = pool; r; r &= (uint32_t)(r - 1)) {
        int v = lsb32(r);
        int d = pc32(adj[v] & ctx);
        if (d > bd) {
            bd = d;
            best = v;
        }
    }
    return best;
}

/* Жадные НИЖНИЕ оценки f и b: konstrуируют настоящий лес / настоящую двудольную
 * долю, поэтому безопасны как «пол» для скана (ниже него не ищем). */
static int greedy_forest(const uint32_t *adj, uint32_t mask)
{
    uint32_t cur = mask;
    for (int guard = 0; guard <= FI_MAX_N; guard++) {
        uint32_t core = two_core(adj, cur);
        if (!core)
            return pc32(cur);
        cur &= ~(1u << (uint32_t)argmax_deg(adj, core, cur));
    }
    return 0;
}

static int greedy_bipartite(const uint32_t *adj, uint32_t mask)
{
    uint32_t cur = mask;
    for (int guard = 0; guard <= FI_MAX_N; guard++) {
        if (is_bipartite(adj, cur))
            return pc32(cur);
        cur &= ~(1u << (uint32_t)argmax_deg(adj, cur, cur));
    }
    return 0;
}

/* Наибольшая мощность подмножества с предикатом ok; ниже `floor_v` не опускаемся
 * (жадный lower bound уже гарантирует, что там есть решение). */
static int scan_max(const uint32_t *adj, int n, int floor_v, int bip)
{
    uint32_t lim = (n >= 32) ? 0xFFFFFFFFu : (1u << n);
    for (int w = n; w > floor_v; w--) {
        uint32_t x = (1u << w) - 1u;
        while (x && x < lim) {
            int hit = bip ? is_bipartite(adj, x) : (two_core(adj, x) == 0);
            if (hit)
                return w;
            uint32_t s = x & (uint32_t)(-(int32_t)x);
            uint32_t r = x + s;
            x = r | (((r ^ x) >> 2) / s);
        }
    }
    return floor_v < 1 ? 1 : floor_v;
}

/* ------------------------------------------------------------------ p(G) */

/* Мемо неудач: ключ (mask,k) -> "точно не покрывается k путями". */
typedef struct {
    uint32_t *keys; /* 0 = пусто */
    uint8_t *vals;
    uint32_t *used;
    size_t cap, mask, used_n;
    int bad;
} Memo8;

static void memo8_free(Memo8 *m);
static int memo8_grow(Memo8 *m);

static int memo8_init(Memo8 *m, size_t want)
{
    size_t c = 1024;
    while (c < want && c < ((size_t)1 << 26))
        c <<= 1;
    m->keys = (uint32_t *)calloc(c, sizeof(uint32_t));
    m->vals = (uint8_t *)calloc(c, sizeof(uint8_t));
    m->used = (uint32_t *)malloc((c / 2 + 8) * sizeof(uint32_t));
    m->cap = c;
    m->mask = c - 1;
    m->used_n = 0;
    m->bad = (!m->keys || !m->vals || !m->used) ? 1 : 0;
    if (m->bad)
        memo8_free(m);
    return m->bad ? -2 : 0;
}

static void memo8_free(Memo8 *m)
{
    free(m->keys);
    free(m->vals);
    free(m->used);
    m->keys = NULL;
    m->vals = NULL;
    m->used = NULL;
    m->cap = m->mask = m->used_n = 0;
}

static int memo8_grow(Memo8 *m)
{
    uint32_t *ok = m->keys, *ou = m->used;
    uint8_t *ov = m->vals;
    size_t on = m->used_n, oc = m->cap;
    size_t nc = oc << 1;
    m->keys = (uint32_t *)calloc(nc, sizeof(uint32_t));
    m->vals = (uint8_t *)calloc(nc, sizeof(uint8_t));
    m->used = (uint32_t *)malloc((nc / 2 + 8) * sizeof(uint32_t));
    if (!m->keys || !m->vals || !m->used) {
        m->keys = ok;
        m->vals = ov;
        m->used = ou;
        m->used_n = on;
        m->cap = oc;
        return -2;
    }
    m->mask = nc - 1;
    m->cap = nc;
    m->used_n = 0;
    for (size_t i = 0; i < on; i++) {
        uint32_t k = ok[ou[i]];
        uint8_t v = ov[ou[i]];
        size_t h = (size_t)((k * 2654435761u) >> 14) & m->mask;
        while (m->keys[h])
            h = (h + 1) & m->mask;
        m->keys[h] = k;
        m->vals[h] = v;
        m->used[m->used_n++] = (uint32_t)h;
    }
    free(ok);
    free(ov);
    free(ou);
    return 0;
}

static int memo8_get(Memo8 *m, uint32_t key)
{
    size_t h = (size_t)((key * 2654435761u) >> 14) & m->mask;
    while (m->keys[h]) {
        if (m->keys[h] == key)
            return m->vals[h];
        h = (h + 1) & m->mask;
    }
    return 0;
}

static void memo8_put(Memo8 *m, uint32_t key, uint8_t val)
{
    if (m->used_n + 1 > m->cap / 2 && memo8_grow(m) != 0)
        return;
    size_t h = (size_t)((key * 2654435761u) >> 14) & m->mask;
    while (m->keys[h]) {
        if (m->keys[h] == key) {
            m->vals[h] = val;
            return;
        }
        h = (h + 1) & m->mask;
    }
    m->keys[h] = key;
    m->vals[h] = val;
    m->used[m->used_n++] = (uint32_t)h;
}

typedef struct {
    int n;
    const uint32_t *adj;
    const uint8_t *ham;
    Memo8 fail;
    int64_t nodes;
    int64_t limit;
    int abrt;
} PCtx;

/* p >= c(G-S) - |S|; max_set = 1 дёшево (внутри рекурсии), 2 сильнее (на верхнем уровне). */
static int p_lower_bound_ex(const uint32_t *adj, uint32_t mask, int max_set)
{
    int best = mask ? 1 : 0;
    int c = comp_count(adj, mask);
    if (c > best)
        best = c;
    for (uint32_t r = mask; r; r &= (uint32_t)(r - 1)) {
        int v = lsb32(r);
        c = comp_count(adj, mask & ~(1u << (uint32_t)v)) - 1;
        if (c > best)
            best = c;
    }
    if (max_set < 2)
        return best;
    for (uint32_t a = mask; a; a &= (uint32_t)(a - 1)) {
        uint32_t bu = 1u << (uint32_t)lsb32(a);
        for (uint32_t b = (a & ~bu); b; b &= (uint32_t)(b - 1)) {
            c = comp_count(adj, mask & ~bu & ~(1u << (uint32_t)lsb32(b))) - 2;
            if (c > best)
                best = c;
        }
    }
    return best;
}

static int p_lower_bound(const uint32_t *adj, uint32_t mask)
{
    return p_lower_bound_ex(adj, mask, 1);
}

/* Жадный путь через head внутри mask (верхняя оценка "длинный"), для приоритета ветвления. */
static uint32_t greedy_path_through(const uint32_t *adj, uint32_t mask, int head)
{
    uint32_t used = 1u << (uint32_t)head;
    int lo = head, hi = head;
    for (;;) {
        int pick = -1, pickd = 1 << 20, pick_end = 0;
        for (int e = 0; e < 2; e++) {
            int v = e ? hi : lo;
            uint32_t cand = adj[v] & mask & ~used;
            for (uint32_t q = cand; q; q &= (uint32_t)(q - 1)) {
                int u = lsb32(q);
                int d = pc32(adj[u] & mask & ~used & ~(1u << (uint32_t)v));
                if (d < pickd) {
                    pickd = d;
                    pick = u;
                    pick_end = e;
                }
            }
        }
        if (pick < 0)
            break;
        used |= 1u << (uint32_t)pick;
        if (pick_end)
            hi = pick;
        else
            lo = pick;
    }
    return used;
}

/* Жадное покрытие (верхняя оценка): самый длинный жадный путь с каждого старта. */
static int p_greedy(const uint32_t *adj, uint32_t mask)
{
    int got = 0;
    uint32_t rest = mask;
    while (rest) {
        uint32_t bestset = 0;
        int blen = 0;
        for (uint32_t r = rest; r; r &= (uint32_t)(r - 1)) {
            int s = lsb32(r);
            uint32_t used = 1u << (uint32_t)s;
            int cur = s, len = 1;
            for (;;) {
                int pick = -1, pickd = 1 << 20;
                uint32_t cand = adj[cur] & rest & ~used;
                for (uint32_t q = cand; q; q &= (uint32_t)(q - 1)) {
                    int u = lsb32(q);
                    int d = pc32(adj[u] & rest & ~used & ~(1u << (uint32_t)cur));
                    if (d < pickd) {
                        pickd = d;
                        pick = u;
                    }
                }
                if (pick < 0)
                    break;
                used |= 1u << (uint32_t)pick;
                cur = pick;
                len++;
            }
            if (len > blen) {
                blen = len;
                bestset = used;
            }
        }
        if (!bestset)
            break;
        rest &= ~bestset;
        got++;
    }
    return got;
}

/* Есть ли гамильтонов путь в G[mask] — локальный Held-Karp с ранним выходом.
 * Возврат 1 = да, 0 = нет, -1 = нет памяти (неопределённо). */
static int hamiltonic(const uint32_t *adj, uint32_t mask)
{
    int cnt = pc32(mask);
    if (cnt <= 1)
        return 1;
    if (cnt > FI_MAX_N)
        return -1;
    int idx[FI_MAX_N];
    for (int i = 0; i < FI_MAX_N; i++)
        idx[i] = -1;
    int k = 0;
    for (uint32_t r = mask; r; r &= (uint32_t)(r - 1))
        idx[lsb32(r)] = k++;
    uint32_t loc[FI_MAX_N];
    for (uint32_t r = mask; r; r &= (uint32_t)(r - 1)) {
        int v = lsb32(r);
        uint32_t mm = 0;
        for (uint32_t q = adj[v] & mask; q; q &= (uint32_t)(q - 1))
            mm |= 1u << (uint32_t)idx[lsb32(q)];
        loc[v] = mm;
    }
    uint32_t size = 1u << (unsigned)cnt;
    uint32_t full = size - 1;
    uint32_t *end = (uint32_t *)malloc((size_t)size * sizeof(uint32_t));
    if (!end)
        return -1;
    memset(end, 0, (size_t)size * sizeof(uint32_t));
    for (int i = 0; i < cnt; i++)
        end[1u << (uint32_t)i] = 1u << (uint32_t)i;
    int ok = 0;
    for (uint32_t S = 1; S < size; S++) {
        uint32_t e = end[S];
        if (!e)
            continue;
        if (S == full) {
            ok = 1;
            break;
        }
        while (e) {
            uint32_t b = lowbit(e);
            int i = lsb32(b);
            e ^= b;
            uint32_t cand = loc[i] & ~S;
            while (cand) {
                uint32_t u = lowbit(cand);
                end[S | u] |= u;
                cand ^= u;
            }
        }
    }
    free(end);
    return ok;
}

/* ham[S] для всех S (Held-Karp по всему графу). */
static void build_ham(const uint32_t *adj, int n, uint8_t *ham, uint32_t *end)
{
    uint32_t size = 1u << (unsigned)n;
    memset(ham, 0, (size_t)size);
    memset(end, 0, (size_t)size * sizeof(uint32_t));
    for (int i = 0; i < n; i++)
        end[1u << (uint32_t)i] = 1u << (uint32_t)i;
    for (uint32_t S = 1; S < size; S++) {
        uint32_t e = end[S];
        if (!e)
            continue;
        ham[S] = 1;
        while (e) {
            uint32_t b = lowbit(e);
            int i = lsb32(b);
            e ^= b;
            uint32_t cand = adj[i] & (size - 1) & ~S;
            while (cand) {
                uint32_t u = lowbit(cand);
                end[S | u] |= u;
                cand ^= u;
            }
        }
    }
}

/* dp по всем подмножествам: p(G[mask]) — независимый полный перебор, O(3^n/2). */
static int p_dp_full(const uint8_t *ham, uint8_t *dp, int n)
{
    uint32_t size = 1u << (unsigned)n;
    dp[0] = 0;
    for (uint32_t mask = 1; mask < size; mask++) {
        if (ham[mask]) {
            dp[mask] = 1;
            continue;
        }
        uint32_t h = lowbit(mask);
        int best = pc32(mask);
        for (uint32_t sub = mask; sub; sub = (sub - 1) & mask) {
            if (!(sub & h) || !ham[sub])
                continue;
            int cand = 1 + dp[mask & ~sub];
            if (cand < best) {
                best = cand;
                if (best == 2)
                    break;
            }
        }
        dp[mask] = (uint8_t)best;
    }
    return dp[size - 1];
}

/* Один проход по кандидатам (подмножества mask, содержащие head и ham).
 * Сначала пробвуем жадный длинный путь — обычно он и закрывает вопрос. */
static int coverable(PCtx *cx, uint32_t mask, int k)
{
    if (!mask)
        return 1;
    if (k <= 0)
        return 0;
    if (pc32(mask) <= k)
        return 1;
    if (cx->abrt)
        return -3;
    int64_t cap = cx->limit > 0 ? cx->limit : FI_SOFT_CAP;
    if (++cx->nodes > cap) {
        cx->abrt = 1;
        return -3; /* переходим к независимому полному DP: ответ всё равно точный */
    }
    uint32_t key = mask * (uint32_t)(cx->n + 1) + (uint32_t)k;
    if (memo8_get(&cx->fail, key))
        return 0;
    if (k == 1) {
        if (!cx->ham[mask]) {
            memo8_put(&cx->fail, key, 1);
            return 0;
        }
        return 1;
    }
    if (p_lower_bound(cx->adj, mask) > k) {
        memo8_put(&cx->fail, key, 1);
        return 0;
    }
    int head = -1, bestd = 1 << 20;
    for (uint32_t r = mask; r; r &= (uint32_t)(r - 1)) {
        int v = lsb32(r);
        int d = pc32(cx->adj[v] & mask);
        if (d < bestd) {
            bestd = d;
            head = v;
            if (d <= 1)
                break;
        }
    }
    uint32_t hbit = 1u << (uint32_t)head;
    uint32_t rest = mask & ~hbit;
    if (cx->ham[mask])
        return 1; /* весь mask — один путь (k >= 2) */
    /* 1) приоритетный кандидат: жадный длинный путь через head */
    uint32_t g = greedy_path_through(cx->adj, mask, head);
    if (g != mask && cx->ham[g]) {
        int r2 = coverable(cx, mask & ~g, k - 1);
        if (r2 != 0)
            return r2;
    }
    /* 2) ПОЛНЫЙ перебор множеств вершин путей, содержащих head.
     *    Полнота: любое покрытие покрывает head каким-то путём, а множество вершин
     *    простого пути — это в точности S с head in S и ham[S]. Сокращать перебор до
     *    максимальных S нельзя (p не монотонна по индуцированным подграфам). */
    for (uint32_t t = (rest - 1) & rest;; t = (t - 1) & rest) {
        uint32_t S = t | hbit;
        if (cx->ham[S]) {
            int r2 = coverable(cx, mask & ~S, k - 1);
            if (r2 != 0)
                return r2;
        }
        if (t == 0)
            break;
    }
    if (!cx->abrt)
        memo8_put(&cx->fail, key, 1);
    return 0;
}

static int p_exact_impl(int n, const uint32_t *adj, uint32_t full, int64_t limit, int *out)
{
    Buf *B = &g_buf;
    if (n == 0) {
        *out = 0;
        return 0;
    }
    int lb = p_lower_bound_ex(adj, full, 2);
    int ub = p_greedy(adj, full);
    if (ub < lb)
        ub = lb;
    if (lb == ub) {
        *out = lb;
        return 0;
    }
    /* k = 1 чаще всего решается без глобального Held-Karp */
    if (lb <= 1 && 1 <= ub) {
        int h = hamiltonic(adj, full);
        if (h == 1) {
            *out = 1;
            return 0;
        }
        if (h < 0)
            return -2;
        lb = 2;
    }
    if (lb > ub) {
        *out = ub;
        return 0;
    }
    build_ham(adj, n, B->ham, B->hk);
    if (B->ham[full]) {
        *out = 1;
        return 0;
    }
    PCtx cx;
    cx.n = n;
    cx.adj = adj;
    cx.ham = B->ham;
    cx.nodes = 0;
    cx.limit = limit;
    cx.abrt = 0;
    if (memo8_init(&cx.fail, (size_t)1 << (unsigned)(n < 10 ? 10 : n - 2)) != 0)
        return -2;
    int ans = -1;
    for (int k = lb; k <= ub; k++) {
        int r = coverable(&cx, full, k);
        if (r == 1) {
            ans = k;
            break;
        }
        if (r < 0)
            break;
    }
    memo8_free(&cx.fail);
    if (ans < 0) {
        /* лимит выбран: независимый полный DP — гарантированно точный ответ */
        build_ham(adj, n, B->ham, B->hk);
        ans = p_dp_full(B->ham, B->dp, n);
    }
    *out = ans;
    return 0;
}

/* ----------------------------------------------------------- публичный API */

int fi_f(int n_in, const uint32_t *adj_in, int64_t node_limit, int *out)
{
    uint32_t adj[FI_MAX_N];
    if (sanitize(n_in, adj_in, adj) != 0)
        return -1;
    if (buf_ensure(n_in) != 0)
        return -2;
    uint32_t full = n_in ? (1u << n_in) - 1u : 0u;
    if (!two_core(adj, full)) { /* лес целиком */
        *out = n_in;
        return 0;
    }
    int64_t nodes = 0;
    int abrt = 0;
    int64_t bb = node_limit > 0 ? node_limit : FI_BB_NODES;
    memset(g_buf.memo, 0x80, (size_t)g_buf.uints);
    int tau = fvs_rec(adj, full, g_buf.memo, &nodes, bb, &abrt);
    if (!abrt) {
        *out = n_in - tau;
        return 0;
    }
    *out = scan_max(adj, n_in, greedy_forest(adj, full), 0);
    return 0;
}

int fi_b(int n_in, const uint32_t *adj_in, int64_t node_limit, int *out)
{
    uint32_t adj[FI_MAX_N];
    if (sanitize(n_in, adj_in, adj) != 0)
        return -1;
    if (buf_ensure(n_in) != 0)
        return -2;
    uint32_t full = n_in ? (1u << n_in) - 1u : 0u;
    if (!nonbip_component(adj, full)) { /* двудольный целиком */
        *out = n_in;
        return 0;
    }
    int64_t nodes = 0;
    int abrt = 0;
    int64_t bb = node_limit > 0 ? node_limit : FI_BB_NODES;
    memset(g_buf.memo, 0x80, (size_t)g_buf.uints);
    int tau = oct_rec(adj, full, g_buf.memo, &nodes, bb, &abrt);
    if (!abrt) {
        *out = n_in - tau;
        return 0;
    }
    *out = scan_max(adj, n_in, greedy_bipartite(adj, full), 1);
    return 0;
}

int fi_p(int n_in, const uint32_t *adj_in, int64_t node_limit, int *out)
{
    uint32_t adj[FI_MAX_N];
    if (sanitize(n_in, adj_in, adj) != 0)
        return -1;
    if (n_in == 0) {
        *out = 0;
        return 0;
    }
    if (buf_ensure(n_in) != 0)
        return -2;
    return p_exact_impl(n_in, adj, (1u << n_in) - 1u, node_limit, out);
}

int fi_all(int n_in, const uint32_t *adj_in, int64_t node_limit, int *f, int *b, int *p)
{
    /* each входной функции достаточно; порядок не важен, буферы общие */
    if (f) {
        int r = fi_f(n_in, adj_in, node_limit, f);
        if (r)
            return r;
    }
    if (b) {
        int r = fi_b(n_in, adj_in, node_limit, b);
        if (r)
            return r;
    }
    if (p) {
        int r = fi_p(n_in, adj_in, node_limit, p);
        if (r)
            return r;
    }
    return 0;
}

/* Независимые brute-эталоны (полное переборное DP, другая логика, чем выше). */

int fi_brute_f(int n_in, const uint32_t *adj_in, int *out)
{
    uint32_t adj[FI_MAX_N];
    if (sanitize(n_in, adj_in, adj) != 0)
        return -1;
    int best = 0;
    for (uint32_t mask = 1; mask < (1u << (unsigned)n_in); mask++) {
        int s = pc32(mask);
        if (s <= best)
            continue;
        if (two_core(adj, mask) == 0)
            best = s;
    }
    *out = best;
    return 0;
}

int fi_brute_b(int n_in, const uint32_t *adj_in, int *out)
{
    uint32_t adj[FI_MAX_N];
    if (sanitize(n_in, adj_in, adj) != 0)
        return -1;
    int best = 0;
    for (uint32_t mask = 1; mask < (1u << (unsigned)n_in); mask++) {
        int s = pc32(mask);
        if (s <= best)
            continue;
        if (nonbip_component(adj, mask) == 0)
            best = s;
    }
    *out = best;
    return 0;
}

int fi_brute_p(int n_in, const uint32_t *adj_in, int *out)
{
    uint32_t adj[FI_MAX_N];
    if (sanitize(n_in, adj_in, adj) != 0)
        return -1;
    if (n_in == 0) {
        *out = 0;
        return 0;
    }
    if (buf_ensure(n_in) != 0)
        return -2;
    build_ham(adj, n_in, g_buf.ham, g_buf.hk);
    *out = p_dp_full(g_buf.ham, g_buf.dp, n_in);
    return 0;
}

int fi_brute_all(int n_in, const uint32_t *adj_in, int *f, int *b, int *p)
{
    int r = fi_brute_f(n_in, adj_in, f);
    if (r)
        return r;
    r = fi_brute_b(n_in, adj_in, b);
    if (r)
        return r;
    return fi_brute_p(n_in, adj_in, p);
}

int fi_connected(int n_in, const uint32_t *adj_in)
{
    uint32_t adj[FI_MAX_N];
    if (sanitize(n_in, adj_in, adj) != 0)
        return -1;
    if (n_in <= 1)
        return 1;
    return comp_count(adj, (1u << n_in) - 1u) == 1 ? 1 : 0;
}

int fi_max_n(void)
{
    return FI_MAX_N;
}

const char *fi_version(void)
{
    return "fast_invariants 1.1 (C11, uint32 masks, B&B descending-degree + exact "
           "subset-scan fallback, exact p)";
}

void fi_free(void)
{
    buf_free();
}

/* ================================================================== *
 *  РАЗДЕЛ 2 — инварианты для мульти-охоты (свежие открытые гипотезы)
 * ================================================================== *
 *
 *  fi_alpha             — число независимости alpha(G)
 *  fi_clique            — кликовое число omega(G)
 *  fi_matching          — размер максимального паросочетания (Эдмондс, blossom)
 *  fi_neigh_alpha_sum   — sum_v alpha(G[N(v)]) и max_v;  l(G) = сумма/n  (WOWII #133)
 *  fi_dist_stats        — rad, diam, max_v |{w : dist(v,w) чётно}|, степени
 *  fi_has_c4            — есть ли C4 как подграф (не обязательно индуцированный)
 *  fi_induced_path      — path(G): число вершин наибольшего индуцированного пути
 *  fi_induced_tree      — tree(G): порядок наибольшего индуцированного дерева
 *  fi_vertex_connectivity — kappa(G)
 *  fi_ham_path          — есть ли гамильтонов путь (точный Held-Karp)
 *  fi_hc_count          — число гамильтоновых циклов с насыщением на cap   (Sheehan)
 *  fi_chromatic         — chi(G)                                          (Reed)
 *  fi_total_chromatic   — chi''(G)                                        (Behzad-Vizing)
 *  fi_triangles         — tau3 (мин. рёбер, бьющих все треугольники) и nu3 (Tuza)
 *  fi_burning_le        — burningNumber(G) <= k ?                         (Bonato-Janssen-Roshanbin)
 *  fi_cycle_div_k       — есть ли цикл длины, кратной k                    (Dean)
 *  fi_bundle            — всё выше за один вызов (горячий цикл охоты)
 *
 * Семантика инвариантов взята из FormalConjecturesForMathlib:
 *   path(G)                VertexDistance.lean — максимум вершин индуцированного пути;
 *   largestInducedTreeSize LargestInducedTree.lean — максимум вершин индуцированного дерева;
 *   distEven G v           VertexDistance.lean — ЧИСЛО вершин на чётном расстоянии от v
 *                          (сама v учитывается: dist v v = 0 чётно), а не максимум расстояния;
 *   secondSmallestDegree   Degrees.lean — вторая по возрастанию степень
 *                          (degreeSequence сортируется по возрастанию);
 *   vertexConnectivity     Connectivity.lean — min |S|, при котором G-S несвязен, либо |S| = n-1;
 *   triangleCoverNumber    TuzaConjecture.lean — минимум РЁБЕР, встречающих каждый треугольник;
 *   trianglePackingNumber  — максимум попарно рёберно-непересекающихся треугольников.
 *
 * Точность: всё точно при n <= FI_MAX_N, пока не выставлен exact = 0 (исчерпан
 * node_limit или переполнен буфер перебора). При exact = 0 объявлять контрпример
 * нельзя: оценка односторонняя.
 */

#define FI_UNSET (-999999)
#define FI_BIG (1 << 20)

/* ---- индексы выхода fi_bundle ------------------------------------- */
#define FI_O_N 0
#define FI_O_M 1
#define FI_O_CONN 2
#define FI_O_MIND 3
#define FI_O_MAXD 4
#define FI_O_SECD 5
#define FI_O_RAD 6
#define FI_O_DIAM 7
#define FI_O_EVENMAX 8
#define FI_O_C4 9
#define FI_O_F 10
#define FI_O_B 11
#define FI_O_P 12
#define FI_O_ALPHA 13
#define FI_O_OMEGA 14
#define FI_O_MATCH 15
#define FI_O_NALPHA 16
#define FI_O_TREE 17
#define FI_O_IPATH 18
#define FI_O_KAPPA 19
#define FI_O_HAM 20
#define FI_O_HC 21
#define FI_O_CHI 22
#define FI_O_TOTAL 23
#define FI_O_TAU3 24
#define FI_O_NU3 25
#define FI_O_BURN 26
#define FI_O_CYC5 27
#define FI_O_CYC3 28
#define FI_O_NALPHA_MAX 29
#define FI_O_ECC_SUM 30
#define FI_O_DOM 31   /* gamma(G)  — число доминирования */
#define FI_O_TDOM 32  /* gamma_t(G) — тотальное доминирование (FI_UNSET, если есть изолированная) */
#define FI_O_ZF 33    /* Z(G)      — zero forcing number */
#define FI_O_IIDOM 34 /* i(G)      — независимое доминирование */
#define FI_O_SAT 35   /* s(G)      — число насыщения (минимальный максимальный паросочетание) */
#define FI_O_TOUGHN 36 /* числитель t(G) (den == 0 ⇒ t(G) = inf, т.е. клика) */
#define FI_O_TOUGHD 37 /* знаменатель t(G) */
#define FI_O_FIELDS 38
#define FI_O_EXBASE 48 /* exact-флаг поля i: out[FI_O_EXBASE + i] */
#define FI_O_COUNT 112

/* ---- флаги секций fi_bundle --------------------------------------- */
#define FI_B_BASIC (1u << 0)  /* n, m, conn, степени, rad, diam, even_max, c4 */
#define FI_B_FBP (1u << 1)    /* f, b, p */
#define FI_B_ALPHA (1u << 2)  /* alpha, omega, matching */
#define FI_B_NALPHA (1u << 3) /* nalpha_sum, nalpha_max */
#define FI_B_IND (1u << 4)    /* индуцированные путь и дерево */
#define FI_B_CONN (1u << 5)   /* вершинная связность */
#define FI_B_HAM (1u << 6)    /* гамильтонов путь */
#define FI_B_HC (1u << 7)     /* гамильтоновы циклы (cap) */
#define FI_B_COL (1u << 8)    /* хроматическое число */
#define FI_B_TOTAL (1u << 9)  /* тотальное хроматическое число */
#define FI_B_TRI (1u << 10)   /* tau3, nu3 */
#define FI_B_BURN (1u << 11)  /* число сжигания */
#define FI_B_CYC (1u << 12)   /* цикл, кратный 3 / 5 */
#define FI_B_DOM (1u << 13)   /* gamma, gamma_t, i_dom */
#define FI_B_SAT (1u << 14)   /* число насыщения */
#define FI_B_ZF (1u << 15)    /* zero forcing number */
#define FI_B_TOUGH (1u << 16) /* жёсткость (только n <= 16) */
#define FI_B_ALL 0xFFFFFFFFu

static inline int lsb64(uint64_t m)
{
    return __builtin_ctzll(m);
}

/* ------------------------------------------------------------------ *
 * 1. Независимость / клика / среднее по соседствам
 * ------------------------------------------------------------------ */

static int pick_maxdeg(const uint32_t *adj, uint32_t pool)
{
    int best = -1, bd = -1;
    for (uint32_t r = pool; r; r &= (uint32_t)(r - 1)) {
        int v = lsb32(r);
        int d = pc32(adj[v] & pool);
        if (d > bd) {
            bd = d;
            best = v;
        }
    }
    return best;
}

static void alpha_rec(const uint32_t *adj, uint32_t cand, int cur, int *best, int64_t *nodes,
                      int64_t limit, int *abrt)
{
    if (*abrt)
        return;
    (*nodes)++;
    if (limit > 0 && *nodes > limit) {
        *abrt = 1;
        return;
    }
    if (!cand) {
        if (cur > *best)
            *best = cur;
        return;
    }
    if (cur + pc32(cand) <= *best)
        return;
    int v = pick_maxdeg(adj, cand);
    uint32_t bv = 1u << (uint32_t)v;
    alpha_rec(adj, cand & ~bv, cur, best, nodes, limit, abrt);
    if (*abrt)
        return;
    alpha_rec(adj, cand & ~bv & ~adj[v], cur + 1, best, nodes, limit, abrt);
}

static int alpha_of(const uint32_t *adj, uint32_t mask, int64_t limit, int *exact)
{
    int best = 0;
    int64_t nodes = 0;
    int abrt = 0;
    alpha_rec(adj, mask, 0, &best, &nodes, limit, &abrt);
    if (exact)
        *exact = abrt ? 0 : 1;
    return best;
}

int fi_alpha_sub(int n_in, const uint32_t *adj_in, uint32_t mask, int64_t node_limit, int *out,
                 int *exact)
{
    uint32_t adj[FI_MAX_N];
    if (sanitize(n_in, adj_in, adj) != 0 || !out)
        return -1;
    uint32_t full = n_in >= 32 ? 0xFFFFFFFFu : ((1u << (uint32_t)n_in) - 1u);
    *out = alpha_of(adj, mask & full, node_limit, exact);
    return 0;
}

int fi_alpha(int n_in, const uint32_t *adj_in, int64_t node_limit, int *out, int *exact)
{
    return fi_alpha_sub(n_in, adj_in, 0xFFFFFFFFu, node_limit, out, exact);
}

static void complement(const uint32_t *adj, int n, uint32_t *comp)
{
    uint32_t full = n >= 32 ? 0xFFFFFFFFu : ((1u << (uint32_t)n) - 1u);
    for (int i = 0; i < n; i++)
        comp[i] = (~adj[i]) & full & ~(1u << (uint32_t)i);
}

static int omega_of(const uint32_t *adj, int n, int64_t limit, int *exact)
{
    uint32_t comp[FI_MAX_N];
    complement(adj, n, comp);
    return alpha_of(comp, n >= 32 ? 0xFFFFFFFFu : ((1u << (uint32_t)n) - 1u), limit, exact);
}

int fi_clique(int n_in, const uint32_t *adj_in, int64_t node_limit, int *out, int *exact)
{
    uint32_t adj[FI_MAX_N];
    if (sanitize(n_in, adj_in, adj) != 0 || !out)
        return -1;
    *out = omega_of(adj, n_in, node_limit, exact);
    return 0;
}

static void neigh_alpha(const uint32_t *adj, int n, int64_t limit, int *sum, int *mx, int *exact)
{
    int s = 0, m = 0, ok = 1;
    for (int v = 0; v < n; v++) {
        int ex = 1;
        int a = alpha_of(adj, adj[v], limit, &ex);
        if (!ex)
            ok = 0;
        s += a;
        if (a > m)
            m = a;
    }
    *sum = s;
    *mx = m;
    if (exact)
        *exact = ok;
}

int fi_neigh_alpha_sum(int n_in, const uint32_t *adj_in, int64_t node_limit, int *sum_out,
                       int *max_out, int *exact)
{
    uint32_t adj[FI_MAX_N];
    if (sanitize(n_in, adj_in, adj) != 0)
        return -1;
    int s = 0, m = 0, ex = 1;
    neigh_alpha(adj, n_in, node_limit, &s, &m, &ex);
    if (sum_out)
        *sum_out = s;
    if (max_out)
        *max_out = m;
    if (exact)
        *exact = ex;
    return 0;
}

/* ------------------------------------------------------------------ *
 * 2. Максимальное паросочетание (Edmonds blossom)
 * ------------------------------------------------------------------ */

typedef struct {
    int n;
    int adj[FI_MAX_N][FI_MAX_N];
    int deg[FI_MAX_N];
} AdjList;

static void bl_build(AdjList *g, const uint32_t *adj, int n)
{
    g->n = n;
    for (int v = 0; v < n; v++) {
        int k = 0;
        for (uint32_t r = adj[v]; r; r &= (uint32_t)(r - 1))
            g->adj[v][k++] = lsb32(r);
        g->deg[v] = k;
    }
}

static int bl_lca(int a, int b, const int *match, const int *base, const int *p)
{
    char up[FI_MAX_N];
    memset(up, 0, sizeof(up));
    for (;;) {
        int ab = base[a];
        up[ab] = 1;
        if (match[ab] == -1)
            break;
        int pa = p[match[ab]];
        if (pa < 0)
            break;
        a = pa;
    }
    for (;;) {
        int bb = base[b];
        if (up[bb])
            return bb;
        if (match[bb] == -1)
            return bb;
        int pb = p[match[bb]];
        if (pb < 0)
            return bb;
        b = pb;
    }
}

static void bl_mark(int v, int b, int children, const int *match, const int *base, int *p,
                    char *blossom)
{
    while (base[v] != b) {
        blossom[base[v]] = 1;
        int mv = match[v];
        if (mv < 0)
            return;
        blossom[base[mv]] = 1;
        p[v] = children;
        children = mv;
        v = p[mv];
        if (v < 0)
            return;
    }
}

static int bl_find_path(const AdjList *g, int *match, int *p, int root)
{
    int n = g->n;
    char used[FI_MAX_N];
    int base[FI_MAX_N];
    int queue[2 * FI_MAX_N + 4];
    int qh = 0, qt = 0;
    memset(used, 0, sizeof(used));
    for (int i = 0; i < n; i++) {
        p[i] = -1;
        base[i] = i;
    }
    used[root] = 1;
    queue[qt++] = root;
    while (qh < qt) {
        int v = queue[qh++];
        for (int i = 0; i < g->deg[v]; i++) {
            int u = g->adj[v][i];
            if (base[v] == base[u] || match[v] == u)
                continue;
            if (u == root || (match[u] != -1 && p[match[u]] != -1)) {
                int curbase = bl_lca(v, u, match, base, p);
                char blossom[FI_MAX_N];
                memset(blossom, 0, sizeof(blossom));
                bl_mark(v, curbase, u, match, base, p, blossom);
                bl_mark(u, curbase, v, match, base, p, blossom);
                /* ключевой шаг Эдмондса: все вершины blossom'а получают общий base */
                for (int w = 0; w < n; w++) {
                    if (blossom[base[w]]) {
                        base[w] = curbase;
                        if (!used[w] && qt < (int)(sizeof(queue) / sizeof(queue[0]))) {
                            used[w] = 1;
                            queue[qt++] = w;
                        }
                    }
                }
            } else if (p[u] == -1) {
                p[u] = v;
                if (match[u] == -1)
                    return u;
                int m = match[u];
                if (!used[m] && qt < (int)(sizeof(queue) / sizeof(queue[0]))) {
                    used[m] = 1;
                    queue[qt++] = m;
                }
            }
        }
    }
    return -1;
}

int fi_matching(int n_in, const uint32_t *adj_in, int *out)
{
    uint32_t adj[FI_MAX_N];
    if (sanitize(n_in, adj_in, adj) != 0 || !out)
        return -1;
    AdjList g;
    bl_build(&g, adj, n_in);
    int match[FI_MAX_N], p[FI_MAX_N];
    for (int i = 0; i < n_in; i++)
        match[i] = -1;
    for (int i = 0; i < n_in; i++) {
        if (match[i] != -1)
            continue;
        int v = bl_find_path(&g, match, p, i);
        if (v == -1)
            continue;
        while (v != -1) {
            int pv = p[v];
            if (pv < 0)
                break;
            int ppv = match[pv];
            match[v] = pv;
            match[pv] = v;
            v = ppv;
        }
    }
    int cnt = 0;
    for (int i = 0; i < n_in; i++)
        if (match[i] > i)
            cnt++;
    *out = cnt;
    return 0;
}

/* ------------------------------------------------------------------ *
 * 3. Расстояния, чётные расстояния, степени
 * ------------------------------------------------------------------ */

static void degree_sorted(const uint32_t *adj, int n, int *ds)
{
    for (int v = 0; v < n; v++)
        ds[v] = pc32(adj[v]);
    for (int i = 1; i < n; i++) {
        int x = ds[i], j = i - 1;
        while (j >= 0 && ds[j] > x) {
            ds[j + 1] = ds[j];
            j--;
        }
        ds[j + 1] = x;
    }
}

/* Возвращает 0, если граф связный (тогда rad/diam/even_max корректны), иначе -1. */
static int dist_stats(const uint32_t *adj, int n, int *rad, int *diam, int *even_max, int *ecc_sum,
                      int *min_deg, int *max_deg, int *sec_deg)
{
    int ds[FI_MAX_N];
    degree_sorted(adj, n, ds);
    if (min_deg)
        *min_deg = n ? ds[0] : 0;
    if (max_deg)
        *max_deg = n ? ds[n - 1] : 0;
    if (sec_deg)
        *sec_deg = n >= 2 ? ds[1] : 0;

    int r = FI_BIG, dm = 0, em = 0, se = 0;
    for (int v = 0; v < n; v++) {
        int dist[FI_MAX_N];
        int q[FI_MAX_N];
        int qh = 0, qt = 0;
        for (int i = 0; i < n; i++)
            dist[i] = -1;
        dist[v] = 0;
        q[qt++] = v;
        int ecc = 0, even = 0;
        while (qh < qt) {
            int x = q[qh++];
            if (dist[x] > ecc)
                ecc = dist[x];
            if ((dist[x] & 1) == 0)
                even++;
            for (uint32_t rr = adj[x]; rr; rr &= (uint32_t)(rr - 1)) {
                int y = lsb32(rr);
                if (dist[y] < 0) {
                    dist[y] = dist[x] + 1;
                    q[qt++] = y;
                }
            }
        }
        for (int i = 0; i < n; i++)
            if (dist[i] < 0)
                return -1;
        if (ecc < r)
            r = ecc;
        if (ecc > dm)
            dm = ecc;
        if (even > em)
            em = even;
        se += ecc;
    }
    if (rad)
        *rad = n ? r : 0;
    if (diam)
        *diam = dm;
    if (even_max)
        *even_max = em;
    if (ecc_sum)
        *ecc_sum = se;
    return 0;
}

int fi_dist_stats(int n_in, const uint32_t *adj_in, int *rad, int *diam, int *even_max, int *min_deg,
                  int *max_deg, int *second_min_deg)
{
    uint32_t adj[FI_MAX_N];
    if (sanitize(n_in, adj_in, adj) != 0)
        return -1;
    int es = 0;
    return dist_stats(adj, n_in, rad, diam, even_max, &es, min_deg, max_deg, second_min_deg);
}

static int has_c4(const uint32_t *adj, int n)
{
    for (int a = 0; a < n; a++)
        for (int c = a + 1; c < n; c++)
            if (pc32(adj[a] & adj[c]) >= 2)
                return 1;
    return 0;
}

int fi_has_c4(int n_in, const uint32_t *adj_in, int *out)
{
    uint32_t adj[FI_MAX_N];
    if (sanitize(n_in, adj_in, adj) != 0 || !out)
        return -1;
    *out = has_c4(adj, n_in);
    return 0;
}

/* ------------------------------------------------------------------ *
 * 4. Наибольшие индуцированные путь и дерево
 * ------------------------------------------------------------------ *
 * Любое индуцированное дерево снимается листьями, поэтому каждое дерево достижимо
 * добавлением вершины ровно с одним соседом в текущем множестве; для пути этот
 * сосед обязан быть концом пути. Множества дедуплицируются, уровень за уровнем.
 */

typedef struct {
    uint32_t *a, *b;
    size_t cap;
    int n;
} GrowBuf;

static _Thread_local GrowBuf g_grow;
static void grow_free(void);

static int grow_ensure(int n)
{
    size_t cap = (size_t)1 << (unsigned)n;
    if (g_grow.n == n && g_grow.cap == cap && g_grow.a && g_grow.b)
        return 0;
    grow_free();
    g_grow.a = (uint32_t *)malloc(cap * sizeof(uint32_t));
    g_grow.b = (uint32_t *)malloc(cap * sizeof(uint32_t));
    g_grow.cap = cap;
    g_grow.n = n;
    if (!g_grow.a || !g_grow.b) {
        grow_free();
        return -2;
    }
    return 0;
}

static void grow_free(void)
{
    free(g_grow.a);
    free(g_grow.b);
    g_grow.a = g_grow.b = NULL;
    g_grow.cap = 0;
    g_grow.n = -1;
}

static int grow_max(const uint32_t *adj, int n, int path_mode, int64_t limit, int *exact)
{
    if (grow_ensure(n) != 0) {
        if (exact)
            *exact = 0;
        return 1;
    }
    Memo8 seen;
    if (memo8_init(&seen, (size_t)1 << (unsigned)(n < 12 ? 12 : n)) != 0) {
        if (exact)
            *exact = 0;
        return 1;
    }
    uint32_t *cur = g_grow.a, *nxt = g_grow.b;
    size_t cap = g_grow.cap;
    int cn = 0, best = n > 0 ? 1 : 0;
    int64_t nodes = 0;
    int abrt = 0;
    for (int v = 0; v < n; v++) {
        uint32_t m = 1u << (uint32_t)v;
        memo8_put(&seen, m, 1);
        if ((size_t)cn < cap)
            cur[cn++] = m;
    }
    int level = 1;
    while (cn > 0 && !abrt) {
        if (level > best)
            best = level;
        int nn = 0;
        for (int i = 0; i < cn && !abrt; i++) {
            uint32_t S = cur[i];
            uint32_t ends = 0;
            if (path_mode) {
                if (level == 1) {
                    ends = S;
                } else {
                    for (uint32_t r = S; r; r &= (uint32_t)(r - 1)) {
                        int v = lsb32(r);
                        if (pc32(adj[v] & S) == 1)
                            ends |= 1u << (uint32_t)v;
                    }
                }
            }
            for (int w = 0; w < n; w++) {
                uint32_t bw = 1u << (uint32_t)w;
                if (S & bw)
                    continue;
                uint32_t inS = adj[w] & S;
                if (pc32(inS) != 1)
                    continue;
                if (path_mode && !(inS & ends))
                    continue;
                uint32_t T = S | bw;
                if (memo8_get(&seen, T))
                    continue;
                nodes++;
                if ((limit > 0 && nodes > limit) || (size_t)nn >= cap) {
                    abrt = 1;
                    break;
                }
                memo8_put(&seen, T, 1);
                nxt[nn++] = T;
            }
        }
        level++;
        uint32_t *tmp = cur;
        cur = nxt;
        nxt = tmp;
        cn = nn;
    }
    memo8_free(&seen);
    if (exact)
        *exact = abrt ? 0 : 1;
    return best;
}

int fi_induced_path(int n_in, const uint32_t *adj_in, int64_t node_limit, int *out, int *exact)
{
    uint32_t adj[FI_MAX_N];
    if (sanitize(n_in, adj_in, adj) != 0 || !out)
        return -1;
    if (n_in == 0) {
        *out = 0;
        if (exact)
            *exact = 1;
        return 0;
    }
    *out = grow_max(adj, n_in, 1, node_limit, exact);
    return 0;
}

int fi_induced_tree(int n_in, const uint32_t *adj_in, int64_t node_limit, int *out, int *exact)
{
    uint32_t adj[FI_MAX_N];
    if (sanitize(n_in, adj_in, adj) != 0 || !out)
        return -1;
    if (n_in == 0) {
        *out = 0;
        if (exact)
            *exact = 1;
        return 0;
    }
    *out = grow_max(adj, n_in, 0, node_limit, exact);
    return 0;
}

/* ------------------------------------------------------------------ *
 * 5. Вершинная связность
 * ------------------------------------------------------------------ */

static uint32_t snoob(uint32_t x)
{
    uint32_t u = lowbit(x);
    uint32_t v = x + u;
    return v + (((v ^ x) / u) >> 2);
}

static int vertex_conn(const uint32_t *adj, int n, int64_t limit, int *exact)
{
    if (exact)
        *exact = 1;
    if (n <= 1)
        return 0;
    uint32_t full = (1u << (uint32_t)n) - 1u;
    if (comp_count(adj, full) > 1)
        return 0;
    int md = n;
    for (int v = 0; v < n; v++) {
        int d = pc32(adj[v]);
        if (d < md)
            md = d;
    }
    int64_t nodes = 0;
    for (int s = 1; s < md; s++) {
        uint32_t S = (1u << (uint32_t)s) - 1u;
        while (S < (1u << (uint32_t)n)) {
            nodes++;
            if (limit > 0 && nodes > limit) {
                if (exact)
                    *exact = 0;
                return md;
            }
            uint32_t R = full & ~S;
            if (pc32(R) >= 2 && comp_count(adj, R) > 1)
                return s;
            S = snoob(S);
        }
    }
    return md; /* kappa <= delta; в полном графе md = n-1 и kappa = n-1 */
}

int fi_vertex_connectivity(int n_in, const uint32_t *adj_in, int64_t node_limit, int *out, int *exact)
{
    uint32_t adj[FI_MAX_N];
    if (sanitize(n_in, adj_in, adj) != 0 || !out)
        return -1;
    *out = vertex_conn(adj, n_in, node_limit, exact);
    return 0;
}

/* ------------------------------------------------------------------ *
 * 6. Гамильтонов путь и число гамильтоновых циклов
 * ------------------------------------------------------------------ */

int fi_ham_path(int n_in, const uint32_t *adj_in, int *out)
{
    uint32_t adj[FI_MAX_N];
    if (sanitize(n_in, adj_in, adj) != 0 || !out)
        return -1;
    if (n_in == 0) {
        *out = 1;
        return 0;
    }
    int r = hamiltonic(adj, (1u << (uint32_t)n_in) - 1u);
    if (r < 0)
        return -2;
    *out = r;
    return 0;
}

typedef struct {
    const uint32_t *adj;
    int n;
    int found; /* ориентированных циклов из вершины 0: каждый цикл считается дважды */
    int stop;
    int64_t nodes, limit;
    int abrt;
    uint32_t full;
} HcCtx;

static void hc_rec(HcCtx *c, int v, uint32_t mask, int len)
{
    if (c->abrt || c->found >= c->stop)
        return;
    c->nodes++;
    if (c->limit > 0 && c->nodes > c->limit) {
        c->abrt = 1;
        return;
    }
    uint32_t cand = c->adj[v] & ~(uint32_t)mask;
    if (len == c->n) { /* все n вершин в пути: замыкаем на 0 */
        if (c->adj[v] & 1u)
            c->found++;
        return;
    }
    /* Порядок продолжений не влияет на итоговый подсчёт (каждый цикл по-прежнему
     * обходится в обе стороны), но влияет на то, СКОЛЬКО узлов потребуется, чтобы
     * найти первые несколько. Идём Warnsdorff-ом: сначала тот кандидат, у которого
     * меньше свободных продолжений. Без этого в плотных графах поиск уходит в
     * millions узлов до первого ГК (наблюдение: n=14, m=59 -> 0 найденных при
     * бюджете 4e6). */
    int keys[FI_MAX_N], cnt = 0;
    uint32_t rest = (uint32_t)((len + 1 >= c->n) ? 0 : (c->full & ~mask));
    for (uint32_t r = cand; r; r &= (uint32_t)(r - 1)) {
        int w = lsb32(r);
        uint32_t nw = c->adj[w] & rest & ~(uint32_t)(1u << (uint32_t)w);
        int deg = __builtin_popcount(nw);
        keys[cnt++] = (deg << 8) | w;
    }
    for (int i = 1; i < cnt; i++) { /* вставная сортировка: cnt <= 22 */
        int x = keys[i];
        int j = i - 1;
        while (j >= 0 && keys[j] > x) {
            keys[j + 1] = keys[j];
            j--;
        }
        keys[j + 1] = x;
    }
    for (int i = 0; i < cnt; i++) {
        int w = keys[i] & 0xFF;
        hc_rec(c, w, mask | (1u << (uint32_t)w), len + 1);
        if (c->found >= c->stop || c->abrt)
            return;
    }
}

int fi_hc_count(int n_in, const uint32_t *adj_in, int64_t node_limit, int cap, int *out, int *exact)
{
    uint32_t adj[FI_MAX_N];
    if (sanitize(n_in, adj_in, adj) != 0 || !out || cap < 1)
        return -1;
    if (n_in < 3) {
        *out = 0;
        if (exact)
            *exact = 1;
        return 0;
    }
    HcCtx c;
    c.adj = adj;
    c.n = n_in;
    c.found = 0;
    /* остановка на 2*(cap+1) обходах => делим на 2 и получаем маркер cap+1 */
    c.stop = 2 * (cap + 1);
    c.nodes = 0;
    c.limit = node_limit;
    c.abrt = 0;
    c.full = (uint32_t)((1u << (uint32_t)n_in) - 1u);
    hc_rec(&c, 0, 1u, 1);
    int hit_cap = c.found >= c.stop;
    *out = c.found / 2;
    if (exact)
        *exact = (c.abrt || hit_cap) ? 0 : 1;
    return 0;
}

/* ------------------------------------------------------------------ *
 * 7. Хроматическое число (точный B&B по классам независимости)
 * ------------------------------------------------------------------ */

static void order_deg_desc(const uint32_t *adj, int n, int *order)
{
    int deg[FI_MAX_N];
    for (int i = 0; i < n; i++) {
        order[i] = i;
        deg[i] = pc32(adj[i]);
    }
    for (int i = 1; i < n; i++) {
        int vo = order[i], vd = deg[vo], j = i - 1;
        while (j >= 0 && deg[order[j]] < vd) {
            order[j + 1] = order[j];
            j--;
        }
        order[j + 1] = vo;
    }
}

static int greedy_color(const uint32_t *adj, int n, const int *order)
{
    uint32_t cls[FI_MAX_N];
    int k = 0;
    for (int i = 0; i < n; i++) {
        int v = order[i];
        uint32_t av = adj[v], bv = 1u << (uint32_t)v;
        int placed = 0;
        for (int j = 0; j < k; j++) {
            if (!(cls[j] & av)) {
                cls[j] |= bv;
                placed = 1;
                break;
            }
        }
        if (!placed) {
            cls[k] = bv;
            k++;
        }
    }
    return k;
}

typedef struct {
    const uint32_t *adj;
    int n;
    int order[FI_MAX_N];
    uint32_t cls[FI_MAX_N];
    int ncls;
    int best;
    int64_t nodes, limit;
    int abrt;
} ColCtx;

static void col_rec(ColCtx *c, int idx)
{
    if (c->abrt)
        return;
    c->nodes++;
    if (c->limit > 0 && c->nodes > c->limit) {
        c->abrt = 1;
        return;
    }
    if (idx == c->n) {
        if (c->ncls < c->best)
            c->best = c->ncls;
        return;
    }
    if (c->ncls >= c->best)
        return;
    int v = c->order[idx];
    uint32_t bv = 1u << (uint32_t)v;
    uint32_t av = c->adj[v];
    for (int i = 0; i < c->ncls; i++) {
        if (c->cls[i] & av)
            continue;
        c->cls[i] |= bv;
        col_rec(c, idx + 1);
        c->cls[i] &= ~bv;
        if (c->abrt)
            return;
    }
    if (c->ncls + 1 < c->best) {
        c->cls[c->ncls] = bv;
        c->ncls++;
        col_rec(c, idx + 1);
        c->ncls--;
        c->cls[c->ncls] = 0u;
    }
}

static int chromatic_of(const uint32_t *adj, int n, int64_t limit, int *exact)
{
    if (n == 0)
        return 0;
    ColCtx c;
    c.adj = adj;
    c.n = n;
    c.ncls = 0;
    c.nodes = 0;
    c.limit = limit;
    c.abrt = 0;
    for (int i = 0; i < n; i++)
        c.cls[i] = 0u;
    order_deg_desc(adj, n, c.order);
    c.best = greedy_color(adj, n, c.order);
    col_rec(&c, 0);
    if (exact)
        *exact = c.abrt ? 0 : 1;
    return c.best;
}

int fi_chromatic(int n_in, const uint32_t *adj_in, int64_t node_limit, int *out, int *exact)
{
    uint32_t adj[FI_MAX_N];
    if (sanitize(n_in, adj_in, adj) != 0 || !out)
        return -1;
    *out = chromatic_of(adj, n_in, node_limit, exact);
    return 0;
}

/* ------------------------------------------------------------------ *
 * 8. Тотальное хроматическое число
 * ------------------------------------------------------------------ *
 * Предметы: вершины 0..n-1, затем рёбра n..n+m-1. Конфликт: смежные вершины,
 * пересекающиеся рёбра, вершина и инцидентное ей ребро. Тот же последовательный
 * B&B по цветам; предметов больше 32, поэтому маски не используются.
 */

#define FI_MAX_ITEM (FI_MAX_N + FI_MAX_N * (FI_MAX_N - 1) / 2)

typedef struct {
    int n, m, items;
    int eu[FI_MAX_N * FI_MAX_N / 2];
    int ev[FI_MAX_N * FI_MAX_N / 2];
    int col[FI_MAX_ITEM];
    int ord[FI_MAX_ITEM];
    uint32_t adj[FI_MAX_N];
    int ncls, best;
    int64_t nodes, limit;
    int abrt;
} TotCtx;

static int tot_conflict(const TotCtx *t, int a, int b)
{
    if (a == b)
        return 0;
    int an = a < t->n, bn = b < t->n;
    if (an && bn)
        return (t->adj[a] & (1u << (uint32_t)b)) ? 1 : 0;
    if (an && !bn) {
        int e = b - t->n;
        return (t->eu[e] == a || t->ev[e] == a) ? 1 : 0;
    }
    if (!an && bn) {
        int e = a - t->n;
        return (t->eu[e] == b || t->ev[e] == b) ? 1 : 0;
    }
    int ea = a - t->n, eb = b - t->n;
    return (t->eu[ea] == t->eu[eb] || t->eu[ea] == t->ev[eb] || t->ev[ea] == t->eu[eb] ||
            t->ev[ea] == t->ev[eb])
               ? 1
               : 0;
}

static int tot_can(const TotCtx *t, int item, int c)
{
    for (int i = 0; i < t->items; i++) {
        if (i != item && t->col[i] == c && tot_conflict(t, i, item))
            return 0;
    }
    return 1;
}

static void tot_rec(TotCtx *t, int pos)
{
    if (t->abrt)
        return;
    t->nodes++;
    if (t->limit > 0 && t->nodes > t->limit) {
        t->abrt = 1;
        return;
    }
    if (pos == t->items) {
        if (t->ncls < t->best)
            t->best = t->ncls;
        return;
    }
    if (t->ncls >= t->best)
        return;
    int item = t->ord[pos];
    for (int c = 0; c < t->ncls; c++) {
        if (!tot_can(t, item, c))
            continue;
        t->col[item] = c;
        tot_rec(t, pos + 1);
        t->col[item] = -1;
        if (t->abrt)
            return;
    }
    if (t->ncls + 1 < t->best) {
        t->col[item] = t->ncls;
        t->ncls++;
        tot_rec(t, pos + 1);
        t->ncls--;
        t->col[item] = -1;
    }
}

static int tot_weight(const TotCtx *t, int item)
{
    if (item < t->n)
        return pc32(t->adj[item]);
    int e = item - t->n;
    return t->n + pc32(t->adj[t->eu[e]] | t->adj[t->ev[e]]);
}

static int total_chromatic_of(const uint32_t *adj, int n, int64_t limit, int *exact)
{
    TotCtx t;
    t.n = n;
    t.m = 0;
    for (int i = 0; i < FI_MAX_N; i++)
        t.adj[i] = i < n ? adj[i] : 0u;
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            if (adj[i] & (1u << (uint32_t)j)) {
                t.eu[t.m] = i;
                t.ev[t.m] = j;
                t.m++;
            }
    t.items = n + t.m;
    for (int i = 0; i < t.items; i++) {
        t.ord[i] = i;
        t.col[i] = -1;
    }
    for (int i = 1; i < t.items; i++) {
        int x = t.ord[i], wx = tot_weight(&t, x), j = i - 1;
        while (j >= 0 && tot_weight(&t, t.ord[j]) > wx) {
            t.ord[j + 1] = t.ord[j];
            j--;
        }
        t.ord[j + 1] = x;
    }
    /* жадная раскраска в том же порядке — верхняя оценка (цвета накапливаются!) */
    int best = 0;
    for (int i = 0; i < t.items; i++) {
        int item = t.ord[i], c = 0;
        while (c < best && !tot_can(&t, item, c))
            c++;
        t.col[item] = c;
        if (c == best)
            best++;
    }
    for (int i = 0; i < t.items; i++)
        t.col[i] = -1;
    t.ncls = 0;
    t.best = best;
    t.nodes = 0;
    t.limit = limit;
    t.abrt = 0;
    tot_rec(&t, 0);
    if (exact)
        *exact = t.abrt ? 0 : 1;
    return t.best;
}

int fi_total_chromatic(int n_in, const uint32_t *adj_in, int64_t node_limit, int *out, int *exact)
{
    uint32_t adj[FI_MAX_N];
    if (sanitize(n_in, adj_in, adj) != 0 || !out)
        return -1;
    if (n_in == 0) {
        *out = 0;
        if (exact)
            *exact = 1;
        return 0;
    }
    *out = total_chromatic_of(adj, n_in, node_limit, exact);
    return 0;
}

/* ------------------------------------------------------------------ *
 * 9. Треугольники: tau3 и nu3
 * ------------------------------------------------------------------ */

#define FI_MAX_EDGE (FI_MAX_N * (FI_MAX_N - 1) / 2)
#define FI_MAX_TRI 1600
#define FI_TRI_WORDS ((FI_MAX_TRI + 63) / 64)
#define FI_EDGE_WORDS ((FI_MAX_EDGE + 63) / 64)

typedef struct {
    int ntri, nedge;
    int tri[FI_MAX_TRI][3];
    int eidx[FI_MAX_N][FI_MAX_N];
    uint64_t ecover[FI_MAX_EDGE][FI_TRI_WORDS];
} TriData;

static int tri_build(const uint32_t *adj, int n, TriData *td)
{
    td->ntri = 0;
    td->nedge = 0;
    for (int i = 0; i < FI_MAX_N; i++)
        for (int j = 0; j < FI_MAX_N; j++)
            td->eidx[i][j] = -1;
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            if (adj[i] & (1u << (uint32_t)j)) {
                if (td->nedge >= FI_MAX_EDGE)
                    return -1;
                td->eidx[i][j] = td->eidx[j][i] = td->nedge++;
            }
    memset(td->ecover, 0, sizeof(td->ecover));
    for (int a = 0; a < n; a++) {
        for (int b = a + 1; b < n; b++) {
            if (!(adj[a] & (1u << (uint32_t)b)))
                continue;
            uint32_t common = adj[a] & adj[b];
            for (int c = b + 1; c < n; c++) {
                if (!(common & (1u << (uint32_t)c)))
                    continue;
                if (td->ntri >= FI_MAX_TRI)
                    return -1;
                int e1 = td->eidx[a][b], e2 = td->eidx[a][c], e3 = td->eidx[b][c];
                int t = td->ntri++;
                td->tri[t][0] = e1;
                td->tri[t][1] = e2;
                td->tri[t][2] = e3;
                uint64_t bit = 1ull << (uint32_t)(t & 63);
                td->ecover[e1][t >> 6] |= bit;
                td->ecover[e2][t >> 6] |= bit;
                td->ecover[e3][t >> 6] |= bit;
            }
        }
    }
    return 0;
}

static void pack_rec(const TriData *td, int idx, int taken, int *best, uint64_t *used, int64_t *nodes,
                     int64_t limit, int *abrt)
{
    (*nodes)++;
    if (limit > 0 && *nodes > limit) {
        *abrt = 1;
        return;
    }
    if (idx >= td->ntri) {
        if (taken > *best)
            *best = taken;
        return;
    }
    if (taken + (td->ntri - idx) <= *best)
        return;
    int e0 = td->tri[idx][0], e1 = td->tri[idx][1], e2 = td->tri[idx][2];
    int w0 = e0 >> 6, w1 = e1 >> 6, w2 = e2 >> 6;
    uint64_t b0 = 1ull << (uint32_t)(e0 & 63);
    uint64_t b1 = 1ull << (uint32_t)(e1 & 63);
    uint64_t b2 = 1ull << (uint32_t)(e2 & 63);
    if (!((used[w0] & b0) || (used[w1] & b1) || (used[w2] & b2))) {
        used[w0] |= b0;
        used[w1] |= b1;
        used[w2] |= b2;
        pack_rec(td, idx + 1, taken + 1, best, used, nodes, limit, abrt);
        used[w0] &= ~b0;
        used[w1] &= ~b1;
        used[w2] &= ~b2;
        if (*abrt)
            return;
    }
    pack_rec(td, idx + 1, taken, best, used, nodes, limit, abrt);
}

static void cover_rec(const TriData *td, uint64_t *un, int cur, int *best, int64_t *nodes,
                      int64_t limit, int *abrt)
{
    (*nodes)++;
    if (limit > 0 && *nodes > limit) {
        *abrt = 1;
        return;
    }
    if (cur >= *best)
        return;
    int t = -1;
    for (int w = 0; w < FI_TRI_WORDS && t < 0; w++) {
        if (!un[w])
            continue;
        int cand = (w << 6) + lsb64(un[w]);
        if (cand < td->ntri)
            t = cand;
    }
    if (t < 0) {
        *best = cur;
        return;
    }
    for (int k = 0; k < 3; k++) {
        int e = td->tri[t][k];
        uint64_t save[FI_TRI_WORDS];
        memcpy(save, un, sizeof(save));
        for (int w = 0; w < FI_TRI_WORDS; w++)
            un[w] &= ~td->ecover[e][w];
        cover_rec(td, un, cur + 1, best, nodes, limit, abrt);
        memcpy(un, save, sizeof(save));
        if (*abrt)
            return;
    }
}

int fi_triangles(int n_in, const uint32_t *adj_in, int64_t node_limit, int *cover, int *packing,
                 int *exact)
{
    uint32_t adj[FI_MAX_N];
    if (sanitize(n_in, adj_in, adj) != 0)
        return -1;
    static _Thread_local TriData td;
    if (tri_build(adj, n_in, &td) != 0)
        return -2;
    if (td.ntri == 0) {
        if (cover)
            *cover = 0;
        if (packing)
            *packing = 0;
        if (exact)
            *exact = 1;
        return 0;
    }
    int ok = 1;
    if (packing) {
        uint64_t used[FI_EDGE_WORDS];
        memset(used, 0, sizeof(used));
        int best = 0;
        int64_t nodes = 0;
        int abrt = 0;
        pack_rec(&td, 0, 0, &best, used, &nodes, node_limit, &abrt);
        if (abrt)
            ok = 0;
        *packing = best;
    }
    if (cover) {
        uint64_t un[FI_TRI_WORDS];
        memset(un, 0, sizeof(un));
        for (int t = 0; t < td.ntri; t++)
            un[t >> 6] |= 1ull << (uint32_t)(t & 63);
        int best = td.nedge + 1;
        int64_t nodes = 0;
        int abrt = 0;
        cover_rec(&td, un, 0, &best, &nodes, node_limit, &abrt);
        if (abrt)
            ok = 0;
        *cover = best > td.nedge ? td.nedge : best;
    }
    if (exact)
        *exact = ok;
    return 0;
}

/* ------------------------------------------------------------------ *
 * 10. Число сжигания
 * ------------------------------------------------------------------ *
 * burningNumber(G) <= k  <=>  найдены центры x_0..x_{k-1} с радиусами k-1..0,
 * покрывающие V (Mathlib: G.dist (x i) v + i < k).
 */

/* out[v*k + r] = шар радиуса r вокруг v, т.е. { w : dist(v,w) <= r }, r = 0..k-1.
 * Индексация СОВПАДАЕТ с радиусом: в Lean IsBurningSequence требует
 * dist (x i) v + i < k, т.е. на шаге level = i допустим радиус k-1-level. */
static void balls(const uint32_t *adj, int n, int k, uint32_t *out)
{
    for (int v = 0; v < n; v++) {
        uint32_t reach = 1u << (uint32_t)v;
        uint32_t frontier = reach;
        out[v * k + 0] = reach;
        for (int r = 1; r < k; r++) {
            uint32_t nf = 0;
            for (uint32_t q = frontier; q; q &= (uint32_t)(q - 1))
                nf |= adj[lsb32(q)];
            frontier = nf & ~reach;
            reach |= nf;
            out[v * k + r] = reach;
        }
    }
}

static int burn_rec(const uint32_t *ball, int n, int k, int level, uint32_t covered, uint32_t full,
                    const uint32_t *suffix, Memo8 *fail, int64_t *nodes, int64_t limit, int *abrt)
{
    if (covered == full)
        return 1;
    if (level == k)
        return 0;
    (*nodes)++;
    if (limit > 0 && *nodes > limit) {
        *abrt = 1;
        return 0;
    }
    uint32_t key = ((covered << 5) | (uint32_t)level) + 1u;
    if (memo8_get(fail, key))
        return 0;
    if ((full & ~covered) & ~suffix[level]) {
        memo8_put(fail, key, 1);
        return 0;
    }
    int r = k - 1 - level;
    for (int c = 0; c < n; c++) {
        uint32_t b = ball[c * k + r] & full;
        if (!(b & ~covered))
            continue; /* пустой ход доминируется сдвигом последующих шагов */
        if (burn_rec(ball, n, k, level + 1, covered | b, full, suffix, fail, nodes, limit, abrt))
            return 1;
        if (*abrt)
            return 0;
    }
    memo8_put(fail, key, 1);
    return 0;
}

int fi_burning_le(int n_in, const uint32_t *adj_in, int k, int64_t node_limit, int *out, int *exact)
{
    uint32_t adj[FI_MAX_N];
    if (sanitize(n_in, adj_in, adj) != 0 || !out || k < 0)
        return -1;
    if (n_in == 0) {
        *out = 1;
        if (exact)
            *exact = 1;
        return 0;
    }
    if (k == 0) {
        *out = 0;
        if (exact)
            *exact = 1;
        return 0;
    }
    if (k > FI_MAX_N)
        k = FI_MAX_N;
    uint32_t bl[FI_MAX_N * FI_MAX_N];
    balls(adj, n_in, k, bl);
    uint32_t suffix[FI_MAX_N + 2];
    memset(suffix, 0, sizeof(suffix));
    for (int j = k - 1; j >= 0; j--) {
        uint32_t u = 0;
        int r = k - 1 - j;
        for (int c = 0; c < n_in; c++)
            u |= bl[c * k + r];
        suffix[j] = u | suffix[j + 1];
    }
    Memo8 fail;
    if (memo8_init(&fail, 1024) != 0) {
        if (exact)
            *exact = 0;
        *out = 0;
        return 0;
    }
    uint32_t full = (1u << (uint32_t)n_in) - 1u;
    int64_t nodes = 0;
    int abrt = 0;
    *out = burn_rec(bl, n_in, k, 0, 0u, full, suffix, &fail, &nodes, node_limit, &abrt);
    memo8_free(&fail);
    if (exact)
        *exact = abrt ? 0 : 1;
    return 0;
}

int fi_burning(int n_in, const uint32_t *adj_in, int64_t node_limit, int *out, int *exact)
{
    for (int k = 1; k <= FI_MAX_N; k++) {
        int ok = 0, ex = 0;
        if (fi_burning_le(n_in, adj_in, k, node_limit, &ok, &ex))
            return -1;
        if (ok) {
            *out = k;
            if (exact)
                *exact = 1;
            return 0;
        }
        if (!ex) {
            *out = FI_UNSET;
            if (exact)
                *exact = 0;
            return 0;
        }
    }
    *out = FI_MAX_N;
    if (exact)
        *exact = 1;
    return 0;
}

/* ------------------------------------------------------------------ *
 * 11. Цикл длины, кратной k
 * ------------------------------------------------------------------ */

typedef struct {
    const uint32_t *adj;
    int n, k;
    int found;
    int64_t nodes, limit;
    int abrt;
} CycCtx;

static void cyc_rec(CycCtx *c, int s, int v, uint32_t mask, int len)
{
    if (c->abrt || c->found)
        return;
    c->nodes++;
    if (c->limit > 0 && c->nodes > c->limit) {
        c->abrt = 1;
        return;
    }
    /* замыкание v -> s даёт простой цикл из len вершин (s уже в пути);
       len < 3 — это не цикл, а возврат по тому же ребру */
    if ((c->adj[v] & (1u << (uint32_t)s)) && len >= 3 && len % c->k == 0) {
        c->found = 1;
        return;
    }
    uint32_t below = (s + 1 >= 32) ? 0xFFFFFFFFu : ((1u << (uint32_t)(s + 1)) - 1u);
    for (uint32_t r = c->adj[v] & ~mask & ~below; r; r &= (uint32_t)(r - 1)) {
        int w = lsb32(r);
        cyc_rec(c, s, w, mask | (1u << (uint32_t)w), len + 1);
        if (c->found || c->abrt)
            return;
    }
}

int fi_cycle_div_k(int n_in, const uint32_t *adj_in, int k, int64_t node_limit, int *out, int *exact)
{
    uint32_t adj[FI_MAX_N];
    if (sanitize(n_in, adj_in, adj) != 0 || !out || k < 3)
        return -1;
    CycCtx c;
    c.adj = adj;
    c.n = n_in;
    c.k = k;
    c.found = 0;
    c.nodes = 0;
    c.limit = node_limit;
    c.abrt = 0;
    for (int s = 0; s < n_in && !c.found && !c.abrt; s++)
        cyc_rec(&c, s, s, 1u << (uint32_t)s, 1);
    *out = c.found;
    if (exact)
        *exact = c.abrt ? 0 : 1;
    return 0;
}

/* ------------------------------------------------------------------ *
 * 11b. доминирование gamma, тотальное gamma_t, независимое i,
 *      насыщение s, zero forcing Z, жёсткость t — точные битовые версии
 * ------------------------------------------------------------------ */

/* --- 11b.1 gamma(G) и gamma_t(G): линейный перебор вершин с отсечениями --- */

typedef struct {
    const uint32_t *cov; /* cov[v] = N[v] для dom, N(v) для tdom */
    uint32_t full;
    int n;
    int maxclose;  /* max |cov[v]| — для нижней оценки */
    int best;
    int64_t nodes;
    int64_t limit;
    int abrt;
} DomCtx;

static void dom_rec(DomCtx *c, int i, uint32_t covered, int count)
{
    if (c->abrt)
        return;
    if (++c->nodes > c->limit) {
        c->abrt = 1;
        return;
    }
    if (count >= c->best)
        return;
    uint32_t low = i >= 32 ? 0xFFFFFFFFu : ((1u << (uint32_t)i) - 1u);
    uint32_t high = c->full & ~low;
    uint32_t und = c->full & ~covered & low;
    /* вершина с индексом < i, ещё не доминированная, обязана иметь
     * доминатора с индексом >= i — иначе ветвь мертва */
    for (uint32_t r = und; r; r &= (uint32_t)(r - 1))
        if (!(c->cov[lsb32(r)] & high))
            return;
    if (!(c->full & ~covered)) {
        c->best = count;
        return;
    }
    if (i >= c->n)
        return;
    int need = (pc32(c->full & ~covered) + c->maxclose - 1) / c->maxclose;
    if (count + need >= c->best)
        return;
    dom_rec(c, i + 1, covered | c->cov[i], count + 1);
    if (c->abrt)
        return;
    dom_rec(c, i + 1, covered, count);
}

/* жадная верхняя оценка; возвращает n+1, если покрыть не удалось */
static int dom_greedy(const uint32_t *cov, uint32_t full, int n)
{
    uint32_t und = full;
    int cnt = 0;
    while (und) {
        int bv = -1, bc = 0;
        for (uint32_t r = full; r; r &= (uint32_t)(r - 1)) {
            int v = lsb32(r);
            int c = pc32(cov[v] & und);
            if (c > bc) {
                bc = c;
                bv = v;
            }
        }
        if (bv < 0)
            return n + 1;
        und &= ~cov[bv];
        cnt++;
        if (cnt > n)
            return n + 1;
    }
    return cnt;
}

/* возвращает 0 = ОК, 1 = «не существует» (нет рёбер при tdom) */
static int dom_of(const uint32_t *adj, int n, int tot, int64_t limit, int *val, int *exact)
{
    uint32_t cov[FI_MAX_N];
    if (n == 0) {
        *val = 0;
        *exact = 1;
        return 0;
    }
    int maxclose = 1;
    uint32_t full = n >= 32 ? 0xFFFFFFFFu : ((1u << (uint32_t)n) - 1u);
    for (int v = 0; v < n; v++) {
        cov[v] = tot ? adj[v] : (adj[v] | (1u << (uint32_t)v));
        if (!cov[v])
            return 1;
        int c = pc32(cov[v]);
        if (c > maxclose)
            maxclose = c;
    }
    int g = dom_greedy(cov, full, n);
    if (g > n)
        return 1;
    DomCtx c;
    c.cov = cov;
    c.full = full;
    c.n = n;
    c.maxclose = maxclose;
    c.best = g;
    c.nodes = 0;
    c.limit = limit > 0 ? limit : (int64_t)FI_BIG * 64;
    c.abrt = 0;
    dom_rec(&c, 0, 0u, 0);
    *val = c.best;
    *exact = c.abrt ? 0 : 1;
    return 0;
}

int fi_dom(int n_in, const uint32_t *adj_in, int64_t node_limit, int *out, int *exact)
{
    uint32_t adj[FI_MAX_N];
    if (sanitize(n_in, adj_in, adj) != 0 || !out)
        return -1;
    int val = 0, ex = 0;
    if (dom_of(adj, n_in, 0, node_limit, &val, &ex) == 1) {
        *out = FI_UNSET; /* пустой граф: числа доминирования нет */
        if (exact)
            *exact = 1;
        return 0;
    }
    *out = val;
    if (exact)
        *exact = ex;
    return 0;
}

int fi_tdom(int n_in, const uint32_t *adj_in, int64_t node_limit, int *out, int *exact)
{
    uint32_t adj[FI_MAX_N];
    if (sanitize(n_in, adj_in, adj) != 0 || !out)
        return -1;
    int val = 0, ex = 0;
    if (dom_of(adj, n_in, 1, node_limit, &val, &ex) == 1) {
        *out = FI_UNSET; /* есть изолированная вершина => gamma_t не определён */
        if (exact)
            *exact = 1;
        return 0;
    }
    *out = val;
    if (exact)
        *exact = ex;
    return 0;
}

/* --- 11b.2 i(G) = минимум максимального независимого множества --- */

typedef struct {
    const uint32_t *cadj; /* смежность в дополнении: независимо <=> клика в комплементе */
    int maxd1;            /* Delta+1 в G — нижняя оценка доминирования */
    int best;
    int64_t nodes;
    int64_t limit;
    int abrt;
} MisCtx;

static void mis_rec(MisCtx *c, uint32_t P, uint32_t X, int size)
{
    if (c->abrt)
        return;
    if (++c->nodes > c->limit) {
        c->abrt = 1;
        return;
    }
    uint32_t U = P | X;
    if (!U) {
        if (size < c->best)
            c->best = size;
        return;
    }
    if (size >= c->best)
        return;
    int need = (pc32(U) + c->maxd1 - 1) / c->maxd1;
    if (size + need >= c->best)
        return;
    int u = pick_maxdeg(c->cadj, U);
    uint32_t fork = u >= 0 ? (P & ~c->cadj[u]) : P;
    while (fork) {
        int v = pick_maxdeg(c->cadj, fork);
        uint32_t b = 1u << (uint32_t)v;
        mis_rec(c, P & c->cadj[v], X & c->cadj[v], size + 1);
        P &= ~b;
        X |= b;
        fork = (fork & ~b) & P;
        if (c->abrt)
            return;
    }
}

int fi_iidom(int n_in, const uint32_t *adj_in, int64_t node_limit, int *out, int *exact)
{
    uint32_t adj[FI_MAX_N], cadj[FI_MAX_N];
    if (sanitize(n_in, adj_in, adj) != 0 || !out)
        return -1;
    if (n_in == 0) {
        *out = 0;
        if (exact)
            *exact = 1;
        return 0;
    }
    uint32_t full = n_in >= 32 ? 0xFFFFFFFFu : ((1u << (uint32_t)n_in) - 1u);
    int maxd1 = 1;
    for (int v = 0; v < n_in; v++) {
        cadj[v] = full & ~adj[v] & ~(1u << (uint32_t)v);
        int d = pc32(adj[v]) + 1;
        if (d > maxd1)
            maxd1 = d;
    }
    /* жадный максимальный независимый набор (минимальная степень) — UB */
    uint32_t rest = full;
    int g = 0;
    while (rest) {
        int bv = -1, bd = 1 << 20;
        for (uint32_t r = rest; r; r &= (uint32_t)(r - 1)) {
            int v = lsb32(r);
            int d = pc32(adj[v] & rest);
            if (d < bd) {
                bd = d;
                bv = v;
            }
        }
        uint32_t b = 1u << (uint32_t)bv;
        g++;
        rest = rest & ~b & ~adj[bv];
    }
    MisCtx c;
    c.cadj = cadj;
    c.maxd1 = maxd1;
    c.best = g;
    c.nodes = 0;
    c.limit = node_limit > 0 ? node_limit : (int64_t)FI_BIG * 64;
    c.abrt = 0;
    mis_rec(&c, full, 0u, 0);
    *out = c.best;
    if (exact)
        *exact = c.abrt ? 0 : 1;
    return 0;
}

/* --- 11b.3 s(G) = минимум максимального паросочетания --- */

typedef struct {
    const uint32_t *adj;
    uint32_t full;
    int n;
    int best;
    int lb;   /* ceil((n - alpha)/2) — теоретический нижний конец */
    int stop; /* оптимум достигнут, дальнейший поиск не нужен */
    int64_t nodes;
    int64_t limit;
    int abrt;
} SatCtx;

static void sat_rec(SatCtx *c, int i, uint32_t covered, uint32_t need, int count)
{
    if (c->abrt || c->stop)
        return;
    if (++c->nodes > c->limit) {
        c->abrt = 1;
        return;
    }
    if (count >= c->best)
        return;
    uint32_t low = i >= 32 ? 0xFFFFFFFFu : ((1u << (uint32_t)i) - 1u);
    if (need & low & ~covered)
        return; /* требуемая вершина уже пройдена непокрытой */
    if (i >= c->n) {
        c->best = count;
        if (count <= c->lb)
            c->stop = 1;
        return;
    }
    uint32_t hi = c->full & ~low;
    uint32_t bit = 1u << (uint32_t)i;
    if (covered & bit) {
        sat_rec(c, i + 1, covered, need, count);
        return;
    }
    int rn = pc32(need & hi & ~covered);
    if (count + (rn + 1) / 2 >= c->best)
        return;
    /* i остаётся свободной => все её соседи обязаны быть покрыты */
    sat_rec(c, i + 1, covered, need | c->adj[i], count);
    if (c->abrt)
        return;
    /* сопоставить i с j > i: только по РЕБРУ (adj[i] уже без i) */
    for (uint32_t r = c->adj[i] & hi & ~covered; r; r &= (uint32_t)(r - 1)) {
        int j = lsb32(r);
        sat_rec(c, i + 1, covered | bit | (1u << (uint32_t)j), need, count + 1);
        if (c->abrt)
            return;
    }
}

int fi_sat(int n_in, const uint32_t *adj_in, int64_t node_limit, int *out, int *exact)
{
    uint32_t adj[FI_MAX_N];
    if (sanitize(n_in, adj_in, adj) != 0 || !out)
        return -1;
    if (n_in == 0) {
        *out = 0;
        if (exact)
            *exact = 1;
        return 0;
    }
    uint32_t full = n_in >= 32 ? 0xFFFFFFFFu : ((1u << (uint32_t)n_in) - 1u);
    /* жадное максимальное паросочетание — UB */
    uint32_t free_v = full;
    int g = 0;
    for (int i = 0; i < n_in; i++) {
        uint32_t bi = 1u << (uint32_t)i;
        if (!(free_v & bi))
            continue;
        uint32_t cand = adj[i] & free_v & ~bi;
        if (!cand)
            continue;
        int j = lsb32(cand);
        free_v &= ~(bi | (1u << (uint32_t)j));
        g++;
    }
    SatCtx c;
    c.adj = adj;
    c.full = full;
    c.n = n_in;
    c.best = g;
    c.nodes = 0;
    c.limit = node_limit > 0 ? node_limit : (int64_t)FI_BIG * 64;
    c.abrt = 0;
    c.lb = 0;
    c.stop = 0;
    /* s(G) = |M|, где U = V\V(M) независимо => |U| <= alpha =>
     * s(G) >= ceil((n - alpha)/2). Если жадная граница совпала — оптимум готов. */
    {
        int ex = 0;
        int al = alpha_of(adj, full, node_limit > 0 ? node_limit : (int64_t)FI_BIG * 64, &ex);
        if (ex) {
            int lb0 = (n_in - al + 1) / 2;
            if (lb0 < 0)
                lb0 = 0;
            if (g <= lb0) {
                *out = g;
                if (exact)
                    *exact = 1;
                return 0;
            }
            c.lb = lb0;
        } else {
            c.lb = 0;
        }
    }
    sat_rec(&c, 0, 0u, 0u, 0);
    *out = c.best;
    if (exact)
        *exact = c.abrt ? 0 : 1;
    return 0;
}

/* --- 11b.4 Z(G) — число zero forcing --- */

static uint32_t zf_close(const uint32_t *adj, uint32_t full, uint32_t black)
{
    for (;;) {
        uint32_t prev = black;
        uint32_t white = full & ~black;
        for (uint32_t r = black; r; r &= (uint32_t)(r - 1)) {
            int v = lsb32(r);
            uint32_t w = adj[v] & white;
            if (w && (w & (w - 1)) == 0)
                black |= w;
        }
        if (black == prev)
            return black;
    }
}

typedef struct {
    const uint32_t *adj;
    uint32_t full;
    int n;
    int64_t nodes;
    int64_t limit;
    int abrt;
} ZfCtx;

static int zf_rec(ZfCtx *c, int start, uint32_t black, int depth, int target)
{
    if (c->abrt)
        return 0;
    if (++c->nodes > c->limit) {
        c->abrt = 1;
        return 0;
    }
    if (black == c->full)
        return 1;
    if (depth >= target)
        return 0;
    uint32_t W = c->full & ~black;
    if (pc32(W) < target - depth)
        return 0;
    for (int v = start; v < c->n; v++) {
        uint32_t b = 1u << (uint32_t)v;
        if (!(W & b))
            continue;
        if (zf_rec(c, v + 1, zf_close(c->adj, c->full, black | b), depth + 1, target))
            return 1;
        if (c->abrt)
            return 0;
    }
    return 0;
}

int fi_zf(int n_in, const uint32_t *adj_in, int64_t node_limit, int *out, int *exact)
{
    uint32_t adj[FI_MAX_N];
    if (sanitize(n_in, adj_in, adj) != 0 || !out)
        return -1;
    if (n_in == 0) {
        *out = 0;
        if (exact)
            *exact = 1;
        return 0;
    }
    uint32_t full = n_in >= 32 ? 0xFFFFFFFFu : ((1u << (uint32_t)n_in) - 1u);
    int edges = 0;
    for (int v = 0; v < n_in; v++)
        edges += pc32(adj[v]);
    if (edges == 0) { /* без рёбер ни один FORCE невозможен */
        *out = n_in;
        if (exact)
            *exact = 1;
        return 0;
    }
    /* жадная верхняя оценка: добавляем вершину с наибольшим приростом замыкания */
    uint32_t black = 0;
    int g = 0;
    while (black != full && g <= n_in) {
        int bv = -1;
        uint32_t bb = 0;
        int bg = -1;
        uint32_t W = full & ~black;
        for (uint32_t r = W; r; r &= (uint32_t)(r - 1)) {
            int v = lsb32(r);
            uint32_t nb = zf_close(adj, full, black | (1u << (uint32_t)v));
            int gain = pc32(nb);
            if (gain > bg) {
                bg = gain;
                bv = v;
                bb = nb;
            }
        }
        if (bv < 0 || bg == pc32(black))
            break; /* застрять не может: пустой ход означает, что W изолирован */
        black = bb;
        g++;
    }
    int ub = black == full ? g : n_in;
    int64_t budget = node_limit > 0 ? node_limit : (int64_t)FI_BIG * 64;
    for (int target = 1; target < ub; target++) {
        ZfCtx c;
        c.adj = adj;
        c.full = full;
        c.n = n_in;
        c.nodes = 0;
        c.limit = budget;
        c.abrt = 0;
        if (zf_rec(&c, 0, 0u, 0, target)) {
            *out = target;
            if (exact)
                *exact = 1;
            return 0;
        }
        if (c.abrt) {
            *out = FI_UNSET;
            if (exact)
                *exact = 0;
            return 0;
        }
    }
    *out = ub;
    if (exact)
        *exact = 1;
    return 0;
}

/* --- 11b.5 t(G) — жёсткость как точная дробь num/den (den = 0 => t = inf) --- */

static int gcd_i(int a, int b)
{
    while (b) {
        int t = a % b;
        a = b;
        b = t;
    }
    return a < 0 ? -a : a;
}

int fi_tough(int n_in, const uint32_t *adj_in, int64_t node_limit, int *num, int *den, int *exact)
{
    uint32_t adj[FI_MAX_N];
    if (sanitize(n_in, adj_in, adj) != 0 || !num || !den)
        return -1;
    if (n_in <= 1) {
        *num = 0;
        *den = 0; /* клика (в т.ч. пустой граф): t = inf */
        if (exact)
            *exact = 1;
        return 0;
    }
    uint32_t full = n_in >= 32 ? 0xFFFFFFFFu : ((1u << (uint32_t)n_in) - 1u);
    int64_t total = (int64_t)1 << (uint32_t)n_in;
    if (node_limit > 0 && total > node_limit) {
        *num = FI_UNSET;
        *den = FI_UNSET;
        if (exact)
            *exact = 0;
        return 0;
    }
    int bn = -1, bd = 0;
    for (uint32_t mask = 0; mask <= full; mask++) {
        uint32_t rest = full & ~mask;
        if (!rest)
            continue;
        int c = comp_count(adj, rest);
        if (c < 2)
            continue;
        int k = pc32(mask);
        if (bn < 0 || (int64_t)k * bd < (int64_t)bn * c) {
            bn = k;
            bd = c;
        }
    }
    if (bn < 0) {
        *num = 0;
        *den = 0;
    } else {
        int g = gcd_i(bd, bn);
        if (g <= 0)
            g = 1;
        *num = bn / g;
        *den = bd / g;
        if (*num == 0)
            *den = 1;
    }
    if (exact)
        *exact = 1;
    return 0;
}

/* ------------------------------------------------------------------ *
 * 12. fi_bundle — все инварианты за один вызов
 * ------------------------------------------------------------------ */

int fi_bundle(int n_in, const uint32_t *adj_in, int64_t node_limit, uint32_t flags, int hc_cap,
              int *out, int out_len)
{
    uint32_t adj[FI_MAX_N];
    if (sanitize(n_in, adj_in, adj) != 0 || !out || out_len < FI_O_COUNT)
        return -1;
    for (int i = 0; i < FI_O_FIELDS; i++) {
        out[i] = FI_UNSET;
        out[FI_O_EXBASE + i] = 0;
    }
    uint32_t full = n_in >= 32 ? 0xFFFFFFFFu : ((1u << (uint32_t)n_in) - 1u);
    out[FI_O_N] = n_in;
    out[FI_O_EXBASE + FI_O_N] = 1;
    int m2 = 0;
    for (int v = 0; v < n_in; v++)
        m2 += pc32(adj[v]);
    out[FI_O_M] = m2 / 2;
    out[FI_O_EXBASE + FI_O_M] = 1;
    int conn = n_in <= 1 ? 1 : (comp_count(adj, full) == 1);
    out[FI_O_CONN] = conn;
    out[FI_O_EXBASE + FI_O_CONN] = 1;

    if (flags & FI_B_BASIC) {
        int rad = 0, diam = 0, em = 0, es = 0;
        int ds[FI_MAX_N];
        degree_sorted(adj, n_in, ds);
        out[FI_O_MIND] = n_in ? ds[0] : 0;
        out[FI_O_MAXD] = n_in ? ds[n_in - 1] : 0;
        out[FI_O_SECD] = n_in >= 2 ? ds[1] : 0;
        out[FI_O_EXBASE + FI_O_MIND] = 1;
        out[FI_O_EXBASE + FI_O_MAXD] = 1;
        out[FI_O_EXBASE + FI_O_SECD] = 1;
        if (dist_stats(adj, n_in, &rad, &diam, &em, &es, NULL, NULL, NULL) == 0) {
            out[FI_O_RAD] = rad;
            out[FI_O_DIAM] = diam;
            out[FI_O_EVENMAX] = em;
            out[FI_O_ECC_SUM] = es;
            out[FI_O_EXBASE + FI_O_RAD] = 1;
            out[FI_O_EXBASE + FI_O_DIAM] = 1;
            out[FI_O_EXBASE + FI_O_EVENMAX] = 1;
            out[FI_O_EXBASE + FI_O_ECC_SUM] = 1;
        }
        out[FI_O_C4] = has_c4(adj, n_in);
        out[FI_O_EXBASE + FI_O_C4] = 1;
    }
    if ((flags & FI_B_FBP) && conn && n_in >= 2) {
        int f = 0, b = 0, p = 0;
        if (fi_f(n_in, adj_in, node_limit, &f) == 0) {
            out[FI_O_F] = f;
            out[FI_O_EXBASE + FI_O_F] = 1;
        }
        if (fi_b(n_in, adj_in, node_limit, &b) == 0) {
            out[FI_O_B] = b;
            out[FI_O_EXBASE + FI_O_B] = 1;
        }
        if (fi_p(n_in, adj_in, node_limit, &p) == 0) {
            out[FI_O_P] = p;
            out[FI_O_EXBASE + FI_O_P] = 1;
        }
    }
    if ((flags & FI_B_ALPHA) && n_in > 0) {
        int ex = 0, ex2 = 0, mu = 0;
        out[FI_O_ALPHA] = alpha_of(adj, full, node_limit, &ex);
        out[FI_O_EXBASE + FI_O_ALPHA] = ex;
        out[FI_O_OMEGA] = omega_of(adj, n_in, node_limit, &ex2);
        out[FI_O_EXBASE + FI_O_OMEGA] = ex2;
        if (fi_matching(n_in, adj_in, &mu) == 0) {
            out[FI_O_MATCH] = mu;
            out[FI_O_EXBASE + FI_O_MATCH] = 1;
        }
    }
    if ((flags & FI_B_NALPHA) && n_in > 0) {
        int s = 0, mx = 0, ex = 0;
        neigh_alpha(adj, n_in, node_limit, &s, &mx, &ex);
        out[FI_O_NALPHA] = s;
        out[FI_O_NALPHA_MAX] = mx;
        out[FI_O_EXBASE + FI_O_NALPHA] = ex;
        out[FI_O_EXBASE + FI_O_NALPHA_MAX] = ex;
    }
    if (flags & FI_B_IND) {
        int ex = 0;
        if (fi_induced_path(n_in, adj_in, node_limit, &out[FI_O_IPATH], &ex) == 0)
            out[FI_O_EXBASE + FI_O_IPATH] = ex;
        ex = 0;
        if (fi_induced_tree(n_in, adj_in, node_limit, &out[FI_O_TREE], &ex) == 0)
            out[FI_O_EXBASE + FI_O_TREE] = ex;
    }
    if ((flags & FI_B_CONN) && n_in >= 2) {
        if (!conn) {
            /* пустое множество уже разъединяет несвязный граф => kappa = 0 */
            out[FI_O_KAPPA] = 0;
            out[FI_O_EXBASE + FI_O_KAPPA] = 1;
        } else {
            int ex = 0;
            out[FI_O_KAPPA] = vertex_conn(adj, n_in, node_limit, &ex);
            out[FI_O_EXBASE + FI_O_KAPPA] = ex;
        }
    }
    if (flags & FI_B_HAM) {
        if (!conn && n_in >= 2) {
            out[FI_O_HAM] = 0;
            out[FI_O_EXBASE + FI_O_HAM] = 1;
        } else {
            int hp = 0;
            if (fi_ham_path(n_in, adj_in, &hp) == 0) {
                out[FI_O_HAM] = hp;
                out[FI_O_EXBASE + FI_O_HAM] = 1;
            }
        }
    }
    if (flags & FI_B_HC) {
        int ex = 0;
        int cap = hc_cap > 0 ? hc_cap : 2;
        if (!conn && n_in >= 3) {
            out[FI_O_HC] = 0;
            out[FI_O_EXBASE + FI_O_HC] = 1;
        } else if (fi_hc_count(n_in, adj_in, node_limit, cap, &out[FI_O_HC], &ex) == 0) {
            out[FI_O_EXBASE + FI_O_HC] = ex;
        }
    }
    if ((flags & FI_B_COL) && n_in > 0) {
        int ex = 0;
        out[FI_O_CHI] = chromatic_of(adj, n_in, node_limit, &ex);
        out[FI_O_EXBASE + FI_O_CHI] = ex;
    }
    if ((flags & FI_B_TOTAL) && n_in > 0 && n_in <= 14) {
        /* тотальная раскраска — самая дорогая точная проверка; на малых n даём
         * увеличенный бюджет, иначе exact=0 и гипотеза по полю не оценивается */
        int ex = 0;
        int64_t tl = node_limit;
        if (tl > 0)
            tl = n_in <= 10 ? tl * 8 : (n_in <= 12 ? tl * 3 : tl);
        if (fi_total_chromatic(n_in, adj_in, tl, &out[FI_O_TOTAL], &ex) == 0)
            out[FI_O_EXBASE + FI_O_TOTAL] = ex;
    }
    if ((flags & FI_B_TRI) && n_in > 0) {
        /* плотные графы дают десятки треугольников: без увеличенного бюджета
         * точный поиск обрывается и exact = 0 (значение остаётся границей) */
        int tau = 0, nu = 0, ex = 0;
        int64_t il = node_limit;
        if (il > 0)
            il = n_in <= 9 ? il * 8 : (n_in <= 12 ? il * 4 : il);
        if (fi_triangles(n_in, adj_in, il, &tau, &nu, &ex) == 0) {
            out[FI_O_TAU3] = tau;
            out[FI_O_NU3] = nu;
            out[FI_O_EXBASE + FI_O_TAU3] = ex;
            out[FI_O_EXBASE + FI_O_NU3] = ex;
        }
    }
    if ((flags & FI_B_BURN) && conn) {
        /* точное число сжигания (fi_burning сам перебирает k вверх); при исчерпании
         * лимита вернёт FI_UNSET с exact = 0 — тогда гипотеза не оценивается */
        int ex = 0, bn = 0;
        if (fi_burning(n_in, adj_in, node_limit, &bn, &ex) == 0) {
            out[FI_O_BURN] = bn;
            out[FI_O_EXBASE + FI_O_BURN] = ex;
        }
    }
    if ((flags & FI_B_CYC) && conn) {
        int ex3 = 0, ex5 = 0;
        if (fi_cycle_div_k(n_in, adj_in, 3, node_limit, &out[FI_O_CYC3], &ex3) == 0)
            out[FI_O_EXBASE + FI_O_CYC3] = ex3;
        if (fi_cycle_div_k(n_in, adj_in, 5, node_limit, &out[FI_O_CYC5], &ex5) == 0)
            out[FI_O_EXBASE + FI_O_CYC5] = ex5;
    }
    if ((flags & FI_B_DOM) && n_in > 0) {
        int ex = 0, v = 0;
        if (fi_dom(n_in, adj_in, node_limit, &v, &ex) == 0) {
            out[FI_O_DOM] = v;
            out[FI_O_EXBASE + FI_O_DOM] = ex;
        }
        ex = 0;
        v = 0;
        if (fi_tdom(n_in, adj_in, node_limit, &v, &ex) == 0) {
            out[FI_O_TDOM] = v;
            out[FI_O_EXBASE + FI_O_TDOM] = ex;
        }
        ex = 0;
        v = 0;
        if (fi_iidom(n_in, adj_in, node_limit, &v, &ex) == 0) {
            out[FI_O_IIDOM] = v;
            out[FI_O_EXBASE + FI_O_IIDOM] = ex;
        }
    }
    if ((flags & FI_B_SAT) && n_in > 0) {
        int ex = 0, v = 0;
        if (fi_sat(n_in, adj_in, node_limit, &v, &ex) == 0) {
            out[FI_O_SAT] = v;
            out[FI_O_EXBASE + FI_O_SAT] = ex;
        }
    }
    if ((flags & FI_B_ZF) && n_in > 0) {
        int ex = 0, v = 0;
        if (fi_zf(n_in, adj_in, node_limit, &v, &ex) == 0) {
            out[FI_O_ZF] = v;
            out[FI_O_EXBASE + FI_O_ZF] = ex;
        }
    }
    if ((flags & FI_B_TOUGH) && n_in > 0 && n_in <= 16) {
        int ex = 0, nn = 0, dd = 0;
        if (fi_tough(n_in, adj_in, node_limit, &nn, &dd, &ex) == 0) {
            out[FI_O_TOUGHN] = nn;
            out[FI_O_TOUGHD] = dd;
            out[FI_O_EXBASE + FI_O_TOUGHN] = ex;
            out[FI_O_EXBASE + FI_O_TOUGHD] = ex;
        }
    }
    return 0;
}

/* ------------------------------------------------------------------ *
 * 11b. fi_kriesell — минимальная 1-жёсткость за ОДИН проход по 2^n
 * ------------------------------------------------------------------ *
 * Точный критерий (для связного 1-жёсткого G с tau(G)=1):
 *
 *   G-e НЕ 1-жёсткий  <=>  существует S: e — мост в G-S и c(G-S) >= |S|.
 *
 * Доказательство: c(G-e-S) <= c(G-S)+1, а нарушение 1-жёсткости есть
 * c(G-e-S) > max(|S|,1). Если e не мост в G-S, то c(G-e-S)=c(G-S)<=|S| по
 * 1-жёсткости G — противоречие; если мост, то c(G-S)+1 > max(|S|,1) <=>
 * c(G-S) >= |S| (включая |S|=0 и c=1).
 *
 * Отсюда «множество критичных рёбер» собирается одним перебором всех S,
 * а не m независимыми расчётами жёсткости: при n=16 это ~24x дешевле.
 *
 * num/den — жёсткость как несократимая дробь (den==0 — бесконечность, т.е.
 * клика); m — число рёбер; ncrit — число рёбер, имеющих свидетеля S.
 * G минимально 1-жёсток  <=>  num==den>0 && ncrit==m (при exact==1).
 */
#define KRI_WORDS 4 /* 22*21/2 = 231 <= 256 пар */

typedef struct
{
    const uint32_t *adj;
    uint32_t R;
    int disc[FI_MAX_N];
    int low[FI_MAX_N];
    int timer;
    uint64_t cov[KRI_WORDS];
    int n;
} KriCtx;

static int pair_idx(int n, int u, int v)
{
    if (u > v) {
        int t = u;
        u = v;
        v = t;
    }
    return u * n - u * (u + 1) / 2 + (v - u) - 1;
}

static void kri_dfs(KriCtx *cx, int u, int parent)
{
    cx->disc[u] = cx->low[u] = cx->timer++;
    uint32_t nb = cx->adj[u] & cx->R;
    while (nb) {
        uint32_t b = lowbit(nb);
        nb ^= b;
        int v = lsb32(b);
        if (v == parent)
            continue;
        if (cx->disc[v] >= 0) {
            if (cx->disc[v] < cx->low[u])
                cx->low[u] = cx->disc[v];
        } else {
            kri_dfs(cx, v, u);
            if (cx->low[v] < cx->low[u])
                cx->low[u] = cx->low[v];
            if (cx->low[v] > cx->disc[u]) {
                int p = pair_idx(cx->n, u, v);
                cx->cov[p >> 6] |= (uint64_t)1 << (p & 63);
            }
        }
    }
}

/* 11b.1. Преценка для ПЕРЕБОРА 2-связных графов (режим fast).
 *
 * В 2-связном графе каждая компонента G-S имеет не менее двух рёбер в S, поэтому
 *      c(G-S) <= cut(S)/2.
 * Если cut(S) < 2|S|, то c(G-S) < |S|. Такое S:
 *   - не может быть свидетелем критичности (там требуется c >= |S|),
 *   - даёт отношение |S|/c(G-S) > 1 и потому не опускает минимум tau ниже 1.
 * Значит разбиение tau<1 / tau==1 / tau>1 и МНОЖЕСТВО критических рёбер считаются
 * ТОЧНО; искажается только значение дроби tau в области tau>1 (вместо 5/4 может
 * быть сообщено 0/0, что интерпретируется как «tau>1»). Для поиска контрпримеров
 * (mt1 <=> num==den>0 и ncrit==m) это безразлично.
 *
 * cut(S) ведём ДП по младшему биту: cut[S] = cut[S^lb] + deg(v) - 2|N(v) & (S^lb)|.
 */
static _Thread_local uint16_t *g_cut;
static _Thread_local uint32_t g_cutcap;

static int cutbuf_ensure(uint32_t need)
{
    if (g_cutcap >= need)
        return 0;
    uint16_t *p = (uint16_t *)realloc(g_cut, (size_t)need * sizeof(uint16_t));
    if (!p)
        return -1;
    g_cut = p;
    g_cutcap = need;
    return 0;
}

static int is_biconnected(const uint32_t *adj, int n)
{
    if (n <= 2)
        return 0;
    uint32_t full = (1u << (uint32_t)n) - 1u;
    if (comp_count(adj, full) != 1)
        return 0;
    for (int v = 0; v < n; v++)
        if (comp_count(adj, full & ~(1u << (uint32_t)v)) > 1)
            return 0;
    return 1;
}

static int kriesell_core(int n_in, const uint32_t *adj_in, int64_t node_limit, int *num,
                         int *den, int *m_out, int *ncrit_out, int *exact, int prune)
{
    uint32_t adj[FI_MAX_N];
    if (sanitize(n_in, adj_in, adj) != 0 || !num || !den || !m_out || !ncrit_out)
        return -1;
    *num = 0;
    *den = 0;
    *m_out = 0;
    *ncrit_out = 0;
    if (n_in <= 1) {
        if (exact)
            *exact = 1; /* одна вершина: rёбер нет, t = inf */
        return 0;
    }
    int n = n_in;
    uint32_t full = (1u << (uint32_t)n) - 1u;
    int m = 0;
    for (int u = 0; u < n; u++)
        m += pc32(adj[u] & (full & ~((1u << (uint32_t)(u + 1)) - 1u)));
    *m_out = m;
    int64_t total = (int64_t)1 << (uint32_t)n;
    if (node_limit > 0 && total > node_limit) {
        *num = FI_UNSET;
        *den = FI_UNSET;
        *ncrit_out = FI_UNSET;
        if (exact)
            *exact = 0;
        return 0;
    }
    KriCtx cx;
    cx.adj = adj;
    cx.n = n;
    for (int i = 0; i < KRI_WORDS; i++)
        cx.cov[i] = 0;
    int bn = -1, bd = 0;
    uint16_t *cut = NULL;
    int deg[FI_MAX_N];
    if (prune && is_biconnected(adj, n) && cutbuf_ensure((uint32_t)total) == 0) {
        cut = g_cut;
        cut[0] = 0;
        for (int u = 0; u < n; u++)
            deg[u] = pc32(adj[u] & full);
    }
    for (uint32_t mask = 0; mask <= full; mask++) {
        uint32_t rest = full & ~mask;
        if (!rest)
            continue;
        int k = pc32(mask);
        if (prune && 2 * k > n)
            continue; /* c <= n-k < k: ни свидетеля, ни tau<=1 от этого S */
        if (cut) {
            if (mask) {
                uint32_t lb = lowbit(mask);
                int v = lsb32(lb);
                uint32_t prev = mask ^ lb;
                cut[mask] = (uint16_t)(cut[prev] + deg[v] - 2 * pc32(adj[v] & prev));
            }
            if (cut[mask] < 2 * k)
                continue; /* c <= cut/2 < k */
        }
        int c = comp_count(adj, rest);
        if (c >= 2 && (bn < 0 || (int64_t)k * bd < (int64_t)bn * c)) {
            bn = k;
            bd = c;
        }
        if (c >= k) {
            cx.R = rest;
            for (int i = 0; i < n; i++)
                cx.disc[i] = -1;
            cx.timer = 0;
            for (uint32_t r = rest; r; r &= (uint32_t)(r - 1)) {
                int v = lsb32(r);
                if (cx.disc[v] < 0)
                    kri_dfs(&cx, v, -1);
            }
        }
    }
    int ncrit = 0;
    for (int u = 0; u < n; u++) {
        uint32_t hi = adj[u] & (full & ~((1u << (uint32_t)(u + 1)) - 1u));
        for (uint32_t r = hi; r; r &= (uint32_t)(r - 1)) {
            int v = lsb32(r);
            int p = pair_idx(n, u, v);
            if (cx.cov[p >> 6] & ((uint64_t)1 << (p & 63)))
                ncrit++;
        }
    }
    *ncrit_out = ncrit;
    if (bn < 0) {
        *num = 0;
        *den = 0;
    } else {
        int g = gcd_i(bd, bn);
        if (g <= 0)
            g = 1;
        *num = bn / g;
        *den = bd / g;
        if (*num == 0)
            *den = 1;
    }
    if (exact)
        *exact = 1;
    return 0;
}

/* Точная дробь tau всегда; медленнее, но годится для градиента в локальном поиске. */
int fi_kriesell(int n_in, const uint32_t *adj_in, int64_t node_limit, int *num, int *den,
                int *m_out, int *ncrit_out, int *exact)
{
    return kriesell_core(n_in, adj_in, node_limit, num, den, m_out, ncrit_out, exact, 0);
}

/* Доказательно эквивалентный, но быстрее: пропуск заведомо бесполезных S.
 * Гарантии: (a) ncrit точен, (b) предикаты tau<1 / tau==1 / tau>1 точны,
 * (c) для tau>1 дробь может быть грубее (вплоть до 0/0). */
int fi_kriesell_fast(int n_in, const uint32_t *adj_in, int64_t node_limit, int *num, int *den,
                     int *m_out, int *ncrit_out, int *exact)
{
    return kriesell_core(n_in, adj_in, node_limit, num, den, m_out, ncrit_out, exact, 1);
}

/* ------------------------------------------------------------------ *
 * 11b.2. fi_kriesell_deficit — «дефицит критичности» КАЖДОГО ребра
 * ------------------------------------------------------------------ *
 *   D(e) = min over S: (e — мост в G-S)  ( |S| - c(G-S) ).
 *
 * e критично  <=>  D(e) <= 0 (это ровно критерий 11b: свидетель c >= |S|).
 * Если tau(G) >= 1, то D(e) >= 0 всегда, hence
 *      miss(G) := #{e : D(e) >= 1} = m - ncrit  — число некритичных рёбер,
 *      a D(e) — насколько именно это ребро «не дотягивает» до минимальности.
 *
 * Это градуированный вариант бинарного оракула: он говорит не только СКОЛЬКО
 * рёбер мешает минимальности, но и КАЖДЫЙ из них — на сколько. Профиль D по
 * рёбрам и есть структура近-miss: если у лучших графов все D <= 1, препятствие
 * «в один шаг», если D >= 3 — структура далеко.
 *
 * Перебираем ВСЕ подмножества (без c >= |S| и без prune): иначе минимум D не
 * корректен. Стоимость ~ 2^n * (n+m), т.е. дороже fi_kriesell_fast, но для
 * разбора отдельных графов (n <= 18) терпима.
 *
 * D_out индексируется pair_idx(n,u,v) (0..n(n-1)/2-1); для не-рёбер пишем -1.
 */
int fi_kriesell_deficit(int n_in, const uint32_t *adj_in, int *m_out, int *mind_out, int *D_out,
                          int *Smin_out)
{
    uint32_t adj[FI_MAX_N];
    if (sanitize(n_in, adj_in, adj) != 0 || !m_out || !D_out || !mind_out)
        return -1;
    int n = n_in;
    uint32_t full = (1u << (uint32_t)n) - 1u;
    int pairs = n * (n - 1) / 2;
    const int BIG = 1 << 20;
    int kbest[FI_MAX_N * (FI_MAX_N - 1) / 2];
    for (int i = 0; i < pairs; i++) {
        D_out[i] = BIG;
        kbest[i] = BIG;
    }
    int m = 0;
    for (int u = 0; u < n; u++)
        m += pc32(adj[u] & (full & ~((1u << (uint32_t)(u + 1)) - 1u)));
    *m_out = m;
    *mind_out = 0;
    if (Smin_out)
        for (int i = 0; i < pairs; i++)
            Smin_out[i] = FI_UNSET;
    if (n <= 1 || m == 0) {
        for (int i = 0; i < pairs; i++)
            D_out[i] = FI_UNSET;
        return 0;
    }
    KriCtx cx;
    cx.adj = adj;
    cx.n = n;
    for (uint32_t mask = 0; mask <= full; mask++) {
        uint32_t rest = full & ~mask;
        if (!rest)
            continue;
        int k = pc32(mask);
        int c = comp_count(adj, rest);
        int d = k - c;
        cx.R = rest;
        for (int i = 0; i < KRI_WORDS; i++)
            cx.cov[i] = 0;
        for (int i = 0; i < n; i++)
            cx.disc[i] = -1;
        cx.timer = 0;
        for (uint32_t r = rest; r; r &= (uint32_t)(r - 1)) {
            int v = lsb32(r);
            if (cx.disc[v] < 0)
                kri_dfs(&cx, v, -1);
        }
        for (int i = 0; i < KRI_WORDS; i++) {
            uint64_t w = cx.cov[i];
            while (w) {
                uint64_t b = w & (uint64_t)0 - w;
                w ^= b;
                int p = i * 64 + lsb64(b);
                if (p < pairs) {
                    if (d < D_out[p])
                        D_out[p] = d;
                    if (k < kbest[p])
                        kbest[p] = k;
                }
            }
        }
    }
    int mind = BIG;
    for (int u = 0; u < n; u++) {
        uint32_t hi = adj[u] & (full & ~((1u << (uint32_t)(u + 1)) - 1u));
        for (uint32_t r = hi; r; r &= (uint32_t)(r - 1)) {
            int v = lsb32(r);
            int p = pair_idx(n, u, v);
            if (D_out[p] >= BIG)
                D_out[p] = n; /* теоретически недостижимо: S = V\{u,v} всегда годится */
            if (D_out[p] < mind)
                mind = D_out[p];
        }
    }
    int keep[FI_MAX_N * (FI_MAX_N - 1) / 2];
    for (int i = 0; i < pairs; i++)
        keep[i] = D_out[i];
    for (int i = 0; i < pairs; i++)
        D_out[i] = FI_UNSET; /* не-рёбра: отдельный маркер, D<=0 бывает и на рёбрах */
    for (int u = 0; u < n; u++) {
        uint32_t hi = adj[u] & (full & ~((1u << (uint32_t)(u + 1)) - 1u));
        for (uint32_t r = hi; r; r &= (uint32_t)(r - 1)) {
            int p = pair_idx(n, u, lsb32(r));
            D_out[p] = keep[p];
            if (Smin_out)
                Smin_out[p] = kbest[p] >= BIG ? n : kbest[p];
        }
    }
    *mind_out = mind >= BIG ? 0 : mind;
    return 0;
}

/* ------------------------------------------------------------------ *
 * 11b.3. fi_in2ec — какие рёбра лежат в 2-рёберном разрезе
 * ------------------------------------------------------------------ *
 * e лежит в 2-рёберном разрезе  <=>  существует f != e, что {e,f} — разрез.
 * Это ровно «в G-f ребро e стало мостом», поэтому перебор f по всем рёбрам с
 * ТЕМ SAME Tarjan-детектором мостов (kri_dfs) даёт ответ за O(m*(n+m)).
 *
 * cov_out — битовая маска по pair_idx (KRI_WORDS слов). cnt_out — число таких
 * рёбер. Мосты самого G помечаем отдельно через bridges_out (их критичность
 * тривиальна), чтобы не путать «e — мост G» с «e в 2-разрезе».
 */
int fi_in2ec(int n_in, const uint32_t *adj_in, int *m_out, int *cnt_out, uint64_t *cov_out)
{
    uint32_t adj[FI_MAX_N];
    if (sanitize(n_in, adj_in, adj) != 0 || !m_out || !cnt_out || !cov_out)
        return -1;
    int n = n_in;
    uint32_t full = (1u << (uint32_t)n) - 1u;
    int pairs = n * (n - 1) / 2;
    *cnt_out = 0;
    for (int i = 0; i < KRI_WORDS; i++)
        cov_out[i] = 0;
    /* список рёбер */
    int eu[FI_MAX_N * FI_MAX_N], ev[FI_MAX_N * FI_MAX_N];
    int m = 0;
    for (int u = 0; u < n; u++) {
        uint32_t hi = adj[u] & (full & ~((1u << (uint32_t)(u + 1)) - 1u));
        for (uint32_t r = hi; r; r &= (uint32_t)(r - 1)) {
            eu[m] = u;
            ev[m] = lsb32(r);
            m++;
        }
    }
    *m_out = m;
    KriCtx cx;
    cx.adj = adj;
    cx.n = n;
    uint32_t work[FI_MAX_N];
    /* сначала — собственные мосты G: они НЕ входят в минимальные 2-разрезы */
    uint64_t isbr[KRI_WORDS];
    for (int w = 0; w < KRI_WORDS; w++)
        isbr[w] = 0;
    if (m > 0) {
        /* ВАЖНО: cov ДО этого нигде не инициализирован — без обнуления isbr
         * ловит мусор со стека и затирает настоящие мосты G-f ниже. */
        for (int w = 0; w < KRI_WORDS; w++)
            cx.cov[w] = 0;
        for (int v = 0; v < n; v++)
            cx.disc[v] = -1;
        cx.timer = 0;
        cx.R = full;
        for (uint32_t r = full; r; r &= (uint32_t)(r - 1)) {
            int v = lsb32(r);
            if (cx.disc[v] < 0)
                kri_dfs(&cx, v, -1);
        }
        for (int w = 0; w < KRI_WORDS; w++)
            isbr[w] = cx.cov[w];
    }
    for (int i = 0; i < m; i++) {
        int pp = pair_idx(n, eu[i], ev[i]);
        if ((isbr[pp >> 6] >> (pp & 63)) & 1)
            continue; /* f — мост: G-f несвязен, минимального 2-разреза с ним нет */
        for (int v = 0; v < n; v++)
            work[v] = adj[v];
        work[eu[i]] &= ~(1u << (uint32_t)ev[i]);
        work[ev[i]] &= ~(1u << (uint32_t)eu[i]);
        cx.adj = work;
        for (int w = 0; w < KRI_WORDS; w++)
            cx.cov[w] = 0;
        for (int v = 0; v < n; v++)
            cx.disc[v] = -1;
        cx.timer = 0;
        cx.R = full;
        /* обход ПО ВСЕМ компонентам: для связного G и не-моста f это одна
         * компонента, но на входе может быть и несвязный граф — тогда мосты
         * в чужих компонентах тоже честные 2-разрезы. */
        for (uint32_t r = full; r; r &= (uint32_t)(r - 1)) {
            int v = lsb32(r);
            if (cx.disc[v] < 0)
                kri_dfs(&cx, v, -1);
        }
        /* мост G-f — всегда ребро G; исключаем собственные мосты G */
        for (int w = 0; w < KRI_WORDS; w++) {
            uint64_t x = cx.cov[w] & ~isbr[w];
            while (x) {
                uint64_t b = x & (uint64_t)0 - x;
                x ^= b;
                int p = w * 64 + lsb64(b);
                if (p < pairs)
                    cov_out[p >> 6] |= (uint64_t)1 << (p & 63);
            }
        }
        cx.adj = adj;
    }
    for (int w = 0; w < KRI_WORDS; w++)
        *cnt_out += __builtin_popcountll(cov_out[w]);
    return 0;
}

/* ------------------------------------------------------------------ *
 * 11c. fi_kriesell_exh — исчерпывающий перебор ВСЕХ графов на n вершинах
 * ------------------------------------------------------------------ *
 * Случайный поиск по Kriesell бесплоден (см. work/tmp/kriesell_targeted.log):
 * tau==1 встречается сплошь и рядом, а минимальность — почти никогда. Поэтому
 * для малых n перебираем ВСЕ графы и получаем не вероятностную, а доказательную
 * границу. Граф-контрпример обязан иметь delta>=3 (1-жёсткость => delta>=2,
 * а вершина степени 2 — это как раз то, что утверждает гипотеза).
 *
 * Перебираются маски рёбер из [from, to), ребро i = (eu[i], ev[i]) в канониче-
 * ском порядке u<v. Функция возобновляемая: *pos_out = следующая маска.
 *
 * Сверху вниз, от самого дешёвого фильтра:
 *   1. pc(mask) >= ceil(n*min_deg/2)          — грубый отсев по числу рёбер
 *   2. все степени >= min_deg                 — иначе не 1-жёсткий
 *   3. tau(G) == 1                            — DP по компонентам связности за
 *                                               O(2^n): comp[R] = 1+comp[R\C(v)]
 *                                               с ранним выходом при c > |S|
 *   4. ncrit == |E|                           — Tarjan по тем же уже найденным
 *                                               R с c(R) >= |S| (без второго
 *                                               пересчёта компонент)
 */
#define EXH_MAX_N 11
#define EXH_M_MAX (EXH_MAX_N * (EXH_MAX_N - 1) / 2)

static inline int pc64(uint64_t m)
{
    return __builtin_popcountll(m);
}

/* Число компонент на R, но с ранним выходом, как только их стало > k:
 * для «не 1-жёсткий» дальнейший подсчёт бессмыслен. */
static int comp_limit(const uint32_t *adj, uint32_t mask, int k)
{
    int cnt = 0;
    uint32_t rest = mask;
    while (rest) {
        uint32_t start = lowbit(rest);
        rest ^= start;
        uint32_t front = start;
        while (front) {
            uint32_t nb = 0;
            for (uint32_t r = front; r; r &= (uint32_t)(r - 1))
                nb |= adj[lsb32(r)];
            nb &= rest;
            rest &= ~nb;
            front = nb;
        }
        if (++cnt > k)
            return cnt;
    }
    return cnt;
}

static int exh_edges(int n, int *eu, int *ev)
{
    int k = 0;
    for (int u = 0; u < n; u++)
        for (int v = u + 1; v < n; v++) {
            eu[k] = u;
            ev[k] = v;
            k++;
        }
    return k;
}

/* stat: [0] перебрано масок, [1] прошли фильтр степеней, [2] tau==1,
 *       [3] минимально 1-жёстких, [4] из них с ndeg2==0 (КОНТРПРИМЕРЫ),
 *       [5] лучший процент покрытых критичностью рёбер среди tau==1 (0..1000)
 * Возвращает число записанных в out_* результатов. */
int64_t fi_kriesell_exh(int n, int min_deg, int64_t from, int64_t to, int64_t budget,
                        uint32_t *out_adj, int64_t *out_mask, int *out_ndeg2, int out_cap,
                        int64_t *pos_out, int64_t *stat, int emin, int emax)
{
    if (n < 3 || n > EXH_MAX_N || min_deg < 1 || min_deg >= n || !pos_out || !stat)
        return -1;
    int eu[EXH_M_MAX], ev[EXH_M_MAX];
    int me = exh_edges(n, eu, ev);
    if (me >= 62)
        return -1; /* диапазон масок не влезет в int64 */
    int64_t total = (int64_t)1 << (uint32_t)me;
    if (from < 0)
        from = 0;
    if (to > total || to <= 0)
        to = total;
    if (from >= to) {
        *pos_out = to;
        for (int i = 0; i < 6; i++)
            stat[i] = 0;
        return 0;
    }

    int need_e = (n * min_deg + 1) / 2;
    if (emin < need_e)
        emin = need_e;
    if (emax <= 0 || emax > me)
        emax = me;
    uint32_t full = (1u << (uint32_t)n) - 1u;
    static uint32_t wit[1u << EXH_MAX_N]; /* маски R = G-S с c(R) >= |S| */

    /* Подмножества вершин, рассортированные по размеру — кэш на данное n.
     * Нужны, чтобы обходить S ровно размеров 1..n/2, а не все 2^n. */
    static uint32_t subbuf[1u << EXH_MAX_N];
    static int suboff[EXH_MAX_N + 2];
    static int subs_n = -1;
    if (subs_n != n) {
        int cnt[EXH_MAX_N + 2];
        for (int k = 0; k <= n + 1; k++)
            cnt[k] = 0;
        uint32_t f = full;
        for (uint32_t m = 0; m <= f; m++)
            cnt[pc32(m)]++;
        suboff[0] = 0;
        for (int k = 0; k <= n; k++)
            suboff[k + 1] = suboff[k] + cnt[k];
        int cur[EXH_MAX_N + 2];
        for (int k = 0; k <= n; k++)
            cur[k] = suboff[k];
        for (uint32_t m = 0; m <= f; m++)
            subbuf[cur[pc32(m)]++] = m;
        subs_n = n;
    }

    for (int i = 0; i < 6; i++)
        stat[i] = 0;
    int written = 0;
    int64_t best_pct = -1;
    int64_t lim = budget > 0 ? budget : (int64_t)0x7fffffffffffffffLL;
    int64_t i;
    for (i = from; i < to && lim > 0; i++, lim--) {
        stat[0]++;
        uint64_t mk = (uint64_t)i;
        int ec = pc64(mk); /* рёбра в графе: сравнение идёт с ним, не с me */
        if (ec < emin || ec > emax)
            continue;
        uint32_t adj[EXH_MAX_N] = {0};
        int deg[EXH_MAX_N] = {0};
        for (uint64_t b = mk; b; b &= (uint64_t)(b - 1)) {
            int k = __builtin_ctzll(b);
            int u = eu[k], v = ev[k];
            adj[u] |= 1u << (uint32_t)v;
            adj[v] |= 1u << (uint32_t)u;
            deg[u]++;
            deg[v]++;
        }
        int ok = 1, ndeg2 = 0;
        for (int v = 0; v < n; v++) {
            if (deg[v] < min_deg) {
                ok = 0;
                break;
            }
            if (deg[v] == 2)
                ndeg2++;
        }
        if (!ok)
            continue;
        stat[1]++;

        /* --- проход 1: ровно ли tau == 1 ---
         * Обходим ТОЛЬКО S с |S| <= n/2. Причина: c(G-S) <= |V\S| = n-|S|,
         * поэтому при |S| > n/2 всегда c < |S| — там не может быть ни нарушения
         * 1-жёсткости (c>|S|), ни ровно достижения tau (c==|S|>=2). Вдвое меньше
         * множеств, чем в v8, плюс ранний выход на первом нарушении. */
        int nw = 0, tight = 0, lt1 = 0;
        int c0 = comp_limit(adj, full, 1);
        if (c0 > 1) {
            lt1 = 1; /* S = пуст: граф несвязный */
        } else if (c0 == 1) {
            wit[nw++] = full; /* мостов в 1-жёстком графе нет, но для точности */
        }
        for (int k = 1; !lt1 && k <= n / 2; k++) {
            for (int t = suboff[k]; t < suboff[k + 1]; t++) {
                uint32_t R = full & ~subbuf[t];
                int c = comp_limit(adj, R, k);
                if (c > k) {
                    lt1 = 1; /* tau < 1: минимальность не светит */
                    break;
                }
                if (c == k) {
                    if (c >= 2)
                        tight = 1;
                    if (nw < (int)(sizeof(wit) / sizeof(wit[0])))
                        wit[nw++] = R;
                }
            }
        }
        if (lt1 || !tight)
            continue;
        stat[2]++;

        /* --- проход 2: критичность рёбер (Тарьян только по witness-маскам) --- */
        KriCtx cx;
        cx.adj = adj;
        cx.n = n;
        for (int w = 0; w < KRI_WORDS; w++)
            cx.cov[w] = 0;
        for (int t = 0; t < nw; t++) {
            uint32_t R = wit[t];
            cx.R = R;
            for (int v = 0; v < n; v++)
                cx.disc[v] = -1;
            cx.timer = 0;
            for (uint32_t r = R; r; r &= (uint32_t)(r - 1)) {
                int v = lsb32(r);
                if (cx.disc[v] < 0)
                    kri_dfs(&cx, v, -1);
            }
        }
        int ncrit = 0;
        for (int e = 0; e < me; e++) {
            int p = pair_idx(n, eu[e], ev[e]);
            if (cx.cov[p >> 6] & ((uint64_t)1 << (p & 63)))
                ncrit++;
        }
        if (ec <= 0)
            continue;
        if (best_pct < 0 || (ncrit * 1000) / ec > best_pct)
            best_pct = (ncrit * 1000) / ec;
        if (ncrit != ec) /* ВСЕ рёбра графа критичны <=> минимальность */
            continue;
        stat[3]++;
        if (ndeg2 == 0)
            stat[4]++;
        if (written < out_cap && out_adj) {
            for (int v = 0; v < n; v++)
                out_adj[(int64_t)written * n + v] = adj[v];
            if (out_mask)
                out_mask[written] = i;
            if (out_ndeg2)
                out_ndeg2[written] = ndeg2;
            written++;
        }
    }
    *pos_out = i;
    stat[5] = best_pct;
    return written;
}

/* =========================== v13: тугие разделители ==========================
 *
 * Лемма T (точная переформулировка критичности). Пусть G — 1-упорядоченный
 * (для всякого S с c(G-S) > 1 выполнено |S| >= c(G-S)). Тогда ребро e критично
 * (т.е. G-e не 1-упорядочен) ровно в двух случаях:
 *
 *   (a) e — мост в G                    (свидетель S = пуст, его 1-упорядоченность
 *                                        не ограничивает: c(G) = 1 не > 1);
 *   (b) существует S != пуст с c(G-S) = |S| (S «тугой»), в котором e — мост.
 *
 * Доказательство. e критично  <=>  есть S с c((G-e)-S) > |S|. Удаление одного
 * ребра добавляет не больше одной компоненты: c((G-e)-S) <= c(G-S) + 1. Если
 * c(G-S) <= |S| - 1, то c((G-e)-S) <= |S| — этот S не свидетель. Значит либо
 * c(G-S) = |S| и e — мост в G-S (тогда c((G-e)-S) = |S|+1 > |S|), либо S —
 * исключение из 1-упорядоченности, т.е. c(G-S) <= 1: при S = пуст это ровно
 * (a), а при |S| >= 1 имеем c(G-S) = 1 = |S|, т.е. |S| = 1 и это подслучай (b).
 * Обратные импликации очевидны. ∎
 *
 * Следствие (числовой): если G кубический, 2-связный, 1-упорядоченный и
 * минимально 1-упорядоченный, то все m = 3n/2 рёбер покрыты мостами тугих
 * наборов; для тугого S каждое ребро-мост лежит внутри компонент G-S, а
 * 2-связность даёт |C| >= 2 рёбер в S, откуда число мостов в S-остатке <=
 * (n - |S|) - c = n - 2|S| <= n - 4. Это единственное известное мне количественное
 * ограничение на «механизмы» минимальности.
 *
 * fi_tight считает ncrit НЕЗАВИСИМЫМ способом (через мосты Тарьяна в G-S по
 * тугим S), так что расхождение с fi_kriesell_fast / fi_kriesell_deficit
 * фальсифицирует лемму T. Дополнительно сообщает число тугих наборов и их
 * распределение по размерам.
 */
int fi_tight(int n_in, const uint32_t *adj_in, int *m_out, int *ncrit_out,
             int *ntight_out, int *hist_out, int hist_max)
{
    if (n_in < 1 || n_in > FI_MAX_N)
        return -1;
    int n = n_in;
    uint32_t full = (uint32_t)((1ull << n) - 1ull);
    int m = 0;
    for (int u = 0; u < n; u++) {
        uint32_t hi = adj_in[u] & (full & ~((1u << (uint32_t)(u + 1)) - 1u));
        m += pc32(hi);
    }
    if (m_out)
        *m_out = m;
    KriCtx cx;
    cx.adj = adj_in;
    cx.n = n;
    uint64_t acc[KRI_WORDS];
    for (int w = 0; w < KRI_WORDS; w++)
        acc[w] = 0;
    /* (a) собственные мосты G: критичны всегда, свидетель S = пуст */
    for (int w = 0; w < KRI_WORDS; w++)
        cx.cov[w] = 0;
    for (int v = 0; v < n; v++)
        cx.disc[v] = -1;
    cx.timer = 0;
    cx.R = full;
    for (uint32_t r = full; r; r &= (uint32_t)(r - 1)) {
        int v = lsb32(r);
        if (cx.disc[v] < 0)
            kri_dfs(&cx, v, -1);
    }
    for (int w = 0; w < KRI_WORDS; w++)
        acc[w] |= cx.cov[w];
    /* (b) тугие S: c(G-S) == |S|, непустые, оставляющие хоть одну вершину */
    int ntight = 0;
    if (hist_out)
        for (int i = 0; i < hist_max; i++)
            hist_out[i] = 0;
    for (uint32_t S = 1; S <= full; S++) {
        uint32_t R = full & ~S;
        if (!R)
            continue;
        int s = pc32(S);
        if (comp_count(adj_in, R) != s)
            continue;
        ntight++;
        if (hist_out && s < hist_max)
            hist_out[s]++;
        for (int w = 0; w < KRI_WORDS; w++)
            cx.cov[w] = 0;
        for (int v = 0; v < n; v++)
            cx.disc[v] = -1;
        cx.timer = 0;
        cx.R = R;
        for (uint32_t r = R; r; r &= (uint32_t)(r - 1)) {
            int v = lsb32(r);
            if (cx.disc[v] < 0)
                kri_dfs(&cx, v, -1);
        }
        for (int w = 0; w < KRI_WORDS; w++)
            acc[w] |= cx.cov[w];
    }
    int nc = 0;
    for (int w = 0; w < KRI_WORDS; w++)
        nc += __builtin_popcountll(acc[w]);
    if (ncrit_out)
        *ncrit_out = nc;
    if (ntight_out)
        *ntight_out = ntight;
    return 0;
}

/* ================== v14: тугие наборы ограниченного размера ==================
 *
 * fi_tight перебирает все 2^n наборов S. По данным v11 (Smin) подавляющее
 * большинство критичных рёбер имеет свидетеля с |S| <= 2-3, поэтому для
* ЭКРАНИРУЮЩЕГО прохода достаточно C(n,<=smax) наборов: на n=20 это 1351 вместо
 * 1 048 576 (в ~776 раз дешевле) и даёт
 *      ncrit_screen <= ncrit_true
 * с точностью, обратную лемме T: если ncrit_screen == m, то все рёбра критичны
 * ДОКАЗАТЕЛЬНО (каждый найденный свидетель — настоящий), т.е. это сертификат.
 *
 * cov_out — маска рёбер, покрытых мостами тугих наборов |S| <= smax (плюс
 * собственные мосты G). Возвращает также число просмотренных тугих наборов.
 */
int fi_tight_s(int n_in, const uint32_t *adj_in, int smax, int *m_out,
               int *ncrit_out, int *ntight_out, int *hist_out, int hist_max,
               uint64_t *cov_out)
{
    if (n_in < 1 || n_in > FI_MAX_N || smax < 0)
        return -1;
    int n = n_in;
    uint32_t full = (uint32_t)((1ull << n) - 1ull);
    int m = 0;
    for (int u = 0; u < n; u++) {
        uint32_t hi = adj_in[u] & (full & ~((1u << (uint32_t)(u + 1)) - 1u));
        m += pc32(hi);
    }
    if (m_out)
        *m_out = m;
    KriCtx cx;
    cx.adj = adj_in;
    cx.n = n;
    uint64_t acc[KRI_WORDS];
    for (int w = 0; w < KRI_WORDS; w++)
        acc[w] = 0;
    /* (a) собственные мосты: свидетель S = пуст, всегда годен */
    for (int w = 0; w < KRI_WORDS; w++)
        cx.cov[w] = 0;
    for (int v = 0; v < n; v++)
        cx.disc[v] = -1;
    cx.timer = 0;
    cx.R = full;
    for (uint32_t r = full; r; r &= (uint32_t)(r - 1)) {
        int v = lsb32(r);
        if (cx.disc[v] < 0)
            kri_dfs(&cx, v, -1);
    }
    for (int w = 0; w < KRI_WORDS; w++)
        acc[w] |= cx.cov[w];
    if (hist_out)
        for (int i = 0; i < hist_max; i++)
            hist_out[i] = 0;
    int ntight = 0;
    /* (b) перебор непустых S с |S| <= min(smax, n-1) по возрастанию размера */
    int lim = smax < n ? smax : n - 1;
    if (lim > n - 1)
        lim = n - 1;
    /* обход всех S фиксированного веса s («трюк Госпера»): ровно C(n,s) шагов,
     * без перебора 2^n и без рекурсии */
    for (int s = 1; s <= lim; s++) {
        uint64_t comb = (1ull << s) - 1ull; /* младшие s битов */
        /* граница: пока старший установленный бит левее b_n. Прежний вариант
         * (comb <= 1<<(n-1)) терял все наборы с занятым битом n-1, напр.
         * n=5,s=4 -> 11110b, из-за чего ncrit занижался. */
        uint64_t cap = (1ull << n);
        while (comb < cap) {
            uint32_t cm = (uint32_t)comb;
            uint32_t R = full & ~cm;
            if (R && comp_count(adj_in, R) == s) {
                ntight++;
                if (hist_out && s < hist_max)
                    hist_out[s]++;
                for (int w = 0; w < KRI_WORDS; w++)
                    cx.cov[w] = 0;
                for (int v = 0; v < n; v++)
                    cx.disc[v] = -1;
                cx.timer = 0;
                cx.R = R;
                for (uint32_t rr = R; rr; rr &= (uint32_t)(rr - 1)) {
                    int v = lsb32(rr);
                    if (cx.disc[v] < 0)
                        kri_dfs(&cx, v, -1);
                }
                for (int w = 0; w < KRI_WORDS; w++)
                    acc[w] |= cx.cov[w];
            }
            /* Gosper's hack: следующее число с тем же весом (в 64 битах,
             * иначе при старшем бите n-1 деление даёт мусор) */
            uint64_t c = comb & (~(comb) + 1ull);
            uint64_t x = comb + c;
            comb = (((x ^ comb) >> 2) / c) | x;
            if (comb == 0)
                break;
        }
    }
    int nc = 0;
    for (int w = 0; w < KRI_WORDS; w++)
        nc += __builtin_popcountll(acc[w]);
    if (ncrit_out)
        *ncrit_out = nc;
    if (ntight_out)
        *ntight_out = ntight;
    if (cov_out)
        for (int w = 0; w < KRI_WORDS; w++)
            cov_out[w] = acc[w];
    return 0;
}

/* ---------------------------------------------------------------- v15 ----
 * fi_lambda — ТОЧНАЯ рёберная связность lambda(G) (глобальный min-cut) за
 * полиномиальное время (Stoer-Wagner), плюс delta и Delta.
 *
 * Зачем (теорема v10 в KRIESELL_v12.md): если tau(G)=1 и lambda(G)=Delta(G)>=3,
 * то в G НЕТ критических рёбер. Значит контрпример Криселлу обязан иметь
 * Delta(G) >= 4 и lambda(G) <= Delta(G)-1 (для кубических — lambda=2 ровно).
 * Экран "lambda >= Delta -> отбросить" стоит O(n^3) и отбрасывает ~98% класса
 * biconnected delta>=3 ещё до дорогого 2^n-перебора на toughness.
 *
 * Реализация: матрица весов по позициям активных вершин; на каждой фазе —
 * максимальный поиск (maximum adjacency ordering), слияние последних двух.
 * Возврат: 0 = успех; -1 = неверный вход. lam_out = 0 для несвязного графа.
 * -------------------------------------------------------------------------- */
static int sw_min_cut(int m, int a[FI_MAX_N][FI_MAX_N])
{
    int best = 1 << 29;
    while (m > 1) {
        int q[FI_MAX_N];
        char used[FI_MAX_N];
        int prev = 0, sel = -1;
        for (int j = 0; j < m; j++) {
            q[j] = a[j][0];
            used[j] = 0;
        }
        used[0] = 1;
        for (int i = 1; i < m; i++) {
            sel = -1;
            for (int j = 0; j < m; j++)
                if (!used[j] && (sel < 0 || q[j] > q[sel]))
                    sel = j;
            if (i == m - 1) {
                /* sel — «t», prev — «s»: разрез, отделяющий sel, весится q[sel] */
                if (q[sel] < best)
                    best = q[sel];
                for (int j = 0; j < m; j++)
                    if (j != sel && j != prev)
                        a[j][prev] = a[prev][j] = a[j][prev] + a[j][sel];
                for (int j = sel; j < m - 1; j++)
                    for (int k = 0; k < m; k++)
                        a[j][k] = a[j + 1][k];
                for (int j = 0; j < m - 1; j++)
                    for (int k = sel; k < m - 1; k++)
                        a[j][k] = a[j][k + 1];
                break;
            }
            used[sel] = 1;
            for (int j = 0; j < m; j++)
                if (!used[j])
                    q[j] += a[j][sel];
            prev = sel;
        }
        m--;
    }
    return best;
}

int fi_lambda(int n_in, const uint32_t *adj_in, int *lam_out, int *dmin_out,
              int *dmax_out)
{
    if (n_in < 1 || n_in > FI_MAX_N || !adj_in)
        return -1;
    uint32_t adj[FI_MAX_N];
    if (sanitize(n_in, adj_in, adj) < 0)
        return -1;
    int a[FI_MAX_N][FI_MAX_N];
    int dmin = 1 << 29, dmax = 0, m = 0;
    for (int i = 0; i < n_in; i++) {
        int d = pc32(adj[i]);
        if (d < dmin)
            dmin = d;
        if (d > dmax)
            dmax = d;
        for (int j = 0; j < n_in; j++)
            a[i][j] = (adj[i] >> j) & 1u;
    }
    for (int w = 0; w < n_in; w++)
        m += pc32(adj[w]);
    m /= 2; /* число рёбер */
    int lam = (n_in == 1) ? 0 : sw_min_cut(n_in, a);
    if (lam > m)
        lam = m; /* защита от артефактов на n=1/2 */
    if (lam_out)
        *lam_out = lam;
    if (dmin_out)
        *dmin_out = dmin;
    if (dmax_out)
        *dmax_out = dmax;
    return 0;
}

/* v15 экран для охоты: годен ли граф как потенциальный контрпример?
 * Возвращает 1 = «возможно» (нужен полный перебор), 0 = «отбросить».
 * Отбрасываем ровно по теореме: tau=1 и lambda=Delta>=3 => нет критич. рёбер. */
int fi_kri_screen(int n_in, const uint32_t *adj_in, int *lam_out, int *dmax_out)
{
    int lam, dmin, dmax;
    if (fi_lambda(n_in, adj_in, &lam, &dmin, &dmax) != 0)
        return -1;
    if (lam_out)
        *lam_out = lam;
    if (dmax_out)
        *dmax_out = dmax;
    if (dmin < 3)
        return 1;         /* есть вершина степени <3 — экран молчит, решают другие */
    if (lam >= dmax)
        return 0;         /* lambda = Delta >= 3: критических рёбер нет вовсе */
    return 1;
}

int fi_multi_version(void)
{
    return 15; /* v15: + fi_lambda / fi_kri_screen (poly-экран lambda>=Delta) */
}
