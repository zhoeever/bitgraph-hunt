"""Solver-free landscape metrics: how hard is it to walk to the optimum once the
QUBO is fixed?

The claim under test is "the fall-through encoding is friendlier than a one-hot
encoding". That is only meaningful as a number, so this module measures it on the
exact term list handed to the solver, with exact double-precision energies.

For each encoding, from `starts` random initial states:

  hill_climb        strict single-flip descent (the cheapest classical walker)
  reached           it landed on the best-known energy
  illegal           it stopped on a state that does not decode to a legal answer
  escape            from that dead end, the smallest energy overshoot a pair of
                    simultaneous flips has to survive before a descent to the
                    best-known value opens up; None means no 2-flip path exists
                    within the sampled pairs, which is the one-hot wall.

`escape` is the interesting one: an encoding where single-flip descent gets stuck
but a *bounded* 2-flip move walks out is a landscape any sampler crosses easily;
an encoding where escaping requires paying a row penalty before earning anything
is the one that made T03 lose to first-fit.
"""
import random


def qubo_dict(terms):
    """Canonical {key: w} with key=(i,i) on the diagonal and (min,max) off it."""
    d = {}
    for t in terms:
        u, v, w = int(t[0]), int(t[1]), float(t[2])
        key = (u, u) if u == v else (min(u, v), max(u, v))
        d[key] = d.get(key, 0.0) + w
    return {k: v for k, v in d.items() if v != 0.0}


def energy(d, x):
    s = 0.0
    for (u, v), w in d.items():
        if u == v:
            if x[u]:
                s += w
        elif x[u] and x[v]:
            s += w
    return s


def _delta_one(d, neigh, x, i):
    """Energy change of toggling x_i, using the adjacency lists built once."""
    xi = x[i]
    s = 0.0
    for j, w in neigh[i]:
        if j == i:
            s += -w if xi else w
        elif x[j]:
            s += -w if xi else w
    return s


def neighbours(d, n):
    nb = [[] for _ in range(n)]
    for (u, v), w in d.items():
        nb[u].append((v, w))
        if v != u:
            nb[v].append((u, w))
    return nb


def hill_climb(d, nb, x):
    cur = list(x)
    e = energy(d, cur)
    n = len(cur)
    while True:
        best, bi = 0.0, -1
        for i in range(n):
            dd = _delta_one(d, nb, cur, i)
            if dd < best - 1e-12:
                best, bi = dd, i
        if bi < 0:
            return cur, e
        cur[bi] ^= 1
        e += best


def escape_cost(d, nb, x, target, pairs=120, seed=0):
    """Cheapest 2-flip overshoot that still leads downhill to `target`."""
    rng = random.Random(seed)
    n = len(x)
    base = energy(d, x)
    all_pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    if len(all_pairs) > pairs:
        all_pairs = [(rng.randrange(n), rng.randrange(n)) for _ in range(pairs)]
    best = None
    for i, j in all_pairs:
        if i == j:
            continue
        t = list(x)
        e = base + _delta_one(d, nb, x, i)
        t[i] ^= 1
        e += _delta_one(d, nb, t, j)
        if e > base + 4.0:                       # absurd walls are not measured
            continue
        t[j] ^= 1
        _s, e2 = hill_climb(d, nb, t)
        if e2 < target - 1e-9:
            over = e - base
            best = over if best is None else min(best, over)
    return best


def analyse(terms, best_known, is_illegal, starts=8, seed=1234, pair_budget=120):
    d = qubo_dict(terms)
    n = max(i for p in d for i in p) + 1
    nb = neighbours(d, n)
    rng = random.Random(seed)
    hits = illegal = 0
    gaps, escapes, unescaped = [], [], 0
    for _k in range(starts):
        x = [1 if rng.random() < 0.3 else 0 for _ in range(n)]
        state, e = hill_climb(d, nb, x)
        if is_illegal(state):
            illegal += 1
        if e <= best_known + 1e-9:
            hits += 1
        else:
            gaps.append(e - best_known)
            c = escape_cost(d, nb, state, best_known, pairs=pair_budget, seed=_k)
            if c is None:
                unescaped += 1
            else:
                escapes.append(c)
    return {
        "vars": n, "terms": len(d), "starts": starts,
        "reached": hits,
        "to_opt_frac": round(hits / float(starts), 3),
        "illegal_local_optima": illegal,
        "illegal_frac": round(illegal / float(starts), 3),
        "stuck": len(gaps),
        "mean_gap_when_stuck": round(sum(gaps) / len(gaps), 4) if gaps else 0.0,
        "escaped_by_2flips": len(escapes),
        "unescaped": unescaped,
        "median_escape_overshoot": (round(sorted(escapes)[len(escapes) // 2], 4)
                                    if escapes else None),
        "max_escape_overshoot": (round(max(escapes), 4) if escapes else None),
    }
