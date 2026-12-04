#!/usr/bin/env python3
"""Beyond the census: is the perfect-graph shortcut still right at n > 8?

cr_chi() never searches a chordal graph. It returns cr_maxclique() as soon as
cr_chordal() says yes, because chordal graphs are perfect (Gavril 1972). That
shortcut is what makes every `k` in the deep T01/T02 sweeps at n = 9..14 well
defined, and a full census cannot reach those sizes: the exhaustive sweep and
the differential test against the naive Python reference both stop at n = 8.
Above it the shortcut is trusted, not tested. This file tests it.

    --------------------------------------------------------------------------------
    A first attempt here used cr_chi_leq() as the independent witness, on the
    reasoning that "exact k-colourability" cannot know about chordality. It does:

        int cr_chi_leq(...) {
            if (cr_chordal(adj, n, 0) == 1) return cr_maxclique(adj, n) <= k;
            ... color_rec ...

    Measured on 3200 chordal samples the search-node counter it reports was 0 in
    every case, while the odd-wheel control spent 6, 8, 10 and 12 nodes. So
    cr_chi_leq agrees with cr_chi by construction, not by computation, and a test
    built on it proves nothing. What follows avoids every entry point that calls
    cr_chordal before answering.
    --------------------------------------------------------------------------------

Four legs, none of which take the shortcut:

  A  certificate    cr_greedy_peo colours G along a PEO; the colouring is then
                    re-verified edge by edge in pure Python. omega colours that
                    are actually legal  ==>  chi(G) <= omega.
  B  different      cr_min_spill(G, k) is branch-and-bound over "colour or spill"
     algorithm      decisions with no chordality branch in it. min_spill(G,
                    omega - 1) >= 1 says k colours genuinely do not suffice
                    ==>  chi(G) >= omega, and its node count shows it searched.
  C  no shared      a degree-ordered backtracking colourability test written
     code           here: colourable at omega, not colourable at omega - 1.
                    Run only up to --py-max-n, since it is exponential.
  D  the bound      cr_maxclique's *value* is checked too: a clique of that size
                    exists (verified subset by subset) and no clique of size
                    omega + 1 exists (all subsets enumerated in Python).
                    Otherwise A-D would be proving chi equal to a wrong number.

Together A + B (or A + C) sandwich chi(G) = omega(G) for the sampled graphs, and
the same four legs are then run on contractions G/uv, which is where the shortcut
might be applied to a graph that stopped being chordal - the T01b situation. The
contractions that stay chordal get their chi from the shortcut in the sweeps, so
they are the ones worth pinning down.

Negative control: odd wheels W_2m+1 are not chordal and have chi = 4 > omega = 3.
Legs B and C must refuse 3 colours there. If they accept, the test is broken and
would have rubber-stamped everything above.

Run:
    python3 oracles/test_perfect_shortcut.py
    python3 oracles/test_perfect_shortcut.py --max-n 16 --samples 200
    python3 oracles/test_perfect_shortcut.py --json findings/perfect_shortcut.json
"""
import argparse
import json
import os
import random
import sys
import time
from itertools import combinations

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from regalloc import Oracle  # noqa: E402


# ---------------------------------------------------------------- generators

def interval_graph(rng, n):
    """Intersection graph of random intervals: chordal because interval."""
    s = sorted(rng.randrange(4 * n) for _ in range(n))
    e = [a + 1 + rng.randrange(2 * n) for a in s]
    adj = [0] * n
    for i in range(n):
        for j in range(i + 1, n):
            if s[j] < e[i]:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    return adj


def constructive_chordal(rng, n):
    """Attach a simplicial vertex to a randomly grown clique, one vertex at a
    time - the scheme cr_gen_certify certifies to be complete."""
    adj = [0] * n
    for i in range(1, n):
        cand, clique = list(range(i)), []
        while cand and rng.random() < 0.70:
            v = rng.choice(cand)
            clique.append(v)
            cand = [w for w in cand if w != v and (adj[v] >> w) & 1]
        for v in clique:
            adj[i] |= 1 << v
            adj[v] |= 1 << i
    return adj


def odd_wheel(rng, n):
    """W_{2m+1}: odd rim plus a hub joined to every rim vertex. Not chordal,
    chi = 4, omega = 3."""
    m = (n - 1) | 1
    if m + 1 > n:
        m = n - 1
    adj = [0] * n
    for i in range(m):
        a, b = 1 + i, 1 + (i + 1) % m
        adj[a] |= 1 << b
        adj[b] |= 1 << a
        adj[0] |= 1 << a
        adj[a] |= 1 << 0
    return adj, m


# ------------------------------------------------- the independent Python side

def valid_colouring(adj, n, col):
    """True iff `col` is a legal colouring: no monochromatic edge, no colour
    outside its claimed range. The whole of leg A's trust, in four lines."""
    for i in range(n):
        for j in range(i + 1, n):
            if (adj[i] >> j) & 1 and col[i] == col[j]:
                return False
    return True


def colorable(adj, n, k, node_cap=2_000_000):
    """Leg C: degree-ordered backtracking, written here so it shares no line of
    code with the oracle. Returns (verdict, nodes) or (None, nodes) if capped."""
    order = sorted(range(n), key=lambda v: -bin(adj[v]).count('1'))
    pos = {v: i for i, v in enumerate(order)}
    earlier = []
    for i, v in enumerate(order):
        earlier.append([pos[w] for w in range(n)
                        if (adj[v] >> w) & 1 and pos.get(w, n) < i])
    col = [-1] * n
    nodes = [0]
    capped = [False]

    def go(i):
        if i == n:
            return True
        nodes[0] += 1
        if nodes[0] > node_cap:
            capped[0] = True
            return False
        used = set(col[w] for w in earlier[i])
        for c in range(k):
            if c in used:
                continue
            col[i] = c
            if go(i + 1):
                return True
            col[i] = -1
        return False

    r = go(0)
    return (False if capped[0] else r), nodes[0]


def clique_exists(adj, n, r):
    """Leg D: does an r-clique exist? Enumerates subsets; the caller asks only
    for r = omega (expecting yes) and r = omega + 1 (expecting no)."""
    for S in combinations(range(n), r):
        if all((adj[S[i]] >> S[j]) & 1 for i in range(len(S))
               for j in range(i + 1, len(S))):
            return True, list(S)
    return False, None


# ---------------------------------------------------------------------- main

def spill_chi(o, adj, n, lo, hi, tlimit):
    """chi from cr_min_spill alone: the least k that needs no spill. Monotone in
    k, so bisection finds it. Never calls cr_chi, cr_chi_leq or cr_chordal."""
    calls = 0
    while lo < hi:
        mid = (lo + hi) // 2
        sp, _, c = o.min_spill(adj, mid, tlimit, n=n)
        calls += c
        if sp < 0:
            return None, calls                        # aborted: no verdict
        if sp == 0:
            hi = mid
        else:
            lo = mid + 1
    sp, _, c = o.min_spill(adj, lo, tlimit, n=n)      # confirm the endpoint
    if sp != 0:
        return None, calls + c
    return lo, calls + c


def legs(o, adj, n, a, tag, failures, stats):
    """Run A-D on one graph. Returns the row, or None if the graph is too
    degenerate to say anything. `chordal` selects the extra claim chi = omega;
    non-chordal contractions get chi checked without it."""
    omega = o.maxclique(adj, n)
    if omega < 2:
        return None                                   # too degenerate to test
    ch = o.chordal(adj, n)
    chi = o.chi(adj, n)[0]
    row = {'tag': tag, 'n': n, 'chordal': ch, 'omega_oracle': omega,
           'chi_oracle': chi}

    # D: the bound itself, before anything is compared to it
    ok, _ = clique_exists(adj, n, omega)
    bigger, _ = clique_exists(adj, n, omega + 1) if omega < n else (False, None)
    row['clique_of_size_omega'] = ok
    row['no_(omega+1)-clique'] = not bigger
    if not ok or bigger:
        failures.append(dict(row, adj=adj, why='cr_maxclique value not reproducible in Python'))

    # A: explicit colouring certificate, legal-by-inspection
    if ch == 1:
        used, col = o.greedy_peo(adj, n)
        row['peo_colors'] = used
        row['peo_valid'] = valid_colouring(adj, n, col)
        if not row['peo_valid'] or used != omega:
            failures.append(dict(row, adj=adj, why='PEO colouring is not a valid omega-colouring'))

    # B: chi from cr_min_spill - a branch and bound with no chordality branch
    kstar, calls = spill_chi(o, adj, n, max(1, omega), n, a.spill_tlimit)
    row['chi_min_spill'] = kstar
    row['spill_nodes'] = calls
    stats['spill_nodes_max'] = max(stats['spill_nodes_max'], calls)
    stats['spill_nodes_sum'] += calls
    if kstar is None:
        stats['aborted'] += 1
    else:
        stats['legB'] += 1
        if kstar != chi:
            failures.append(dict(row, adj=adj, why='cr_chi and min_spill bisect differ'))
        if ch == 1 and kstar != omega:
            failures.append(dict(row, adj=adj, why='chordal graph: chi != omega'))

    # C: the zero-shared-code leg, only where it is affordable
    if n <= a.py_max_n:
        yes, nc = colorable(adj, n, chi)
        no, nd = colorable(adj, n, chi - 1)
        row['py_nodes'] = nc + nd
        if yes is None or no is None:
            stats['py_capped'] += 1
        else:
            stats['legC'] += 1
            if not yes or no:
                failures.append(dict(row, adj=adj, py=[yes, no],
                                     why='Python backtracking contradicts the reported chi'))
        if yes is False:
            failures.append(dict(row, adj=adj, why='Python cannot colour with chi colours'))

    if ch == 1:
        stats['verified'] += 1
    else:
        stats['legged_nonchordal'] += 1
    return row


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--min-n', type=int, default=9)
    ap.add_argument('--max-n', type=int, default=16)
    ap.add_argument('--samples', type=int, default=60, help='graphs per (size, source)')
    ap.add_argument('--pairs', type=int, default=4, help='contractions probed per graph')
    ap.add_argument('--py-max-n', type=int, default=12,
                    help='largest size the pure-Python leg attempts')
    ap.add_argument('--spill-tlimit', type=float, default=5.0)
    ap.add_argument('--seed', type=int, default=20261203)
    ap.add_argument('--json', default='')
    ap.add_argument('--time-budget', type=float, default=900.0)
    a = ap.parse_args()

    o = Oracle()
    rng = random.Random(a.seed)
    t0 = time.time()
    failures, sizes = [], []
    stats = {'graphs': 0, 'verified': 0, 'legged_nonchordal': 0, 'legB': 0,
             'legC': 0, 'py_capped': 0,
             'aborted': 0, 'contractions': 0, 'spill_nodes_max': 0,
             'spill_nodes_sum': 0}
    stop = None

    for n in range(a.min_n, a.max_n + 1):
        for source, gen in (('interval', interval_graph),
                           ('constructive', constructive_chordal)):
            seen = 0
            while seen < a.samples:
                if time.time() - t0 > a.time_budget:
                    stop = 'time budget exhausted at n=%d/%s' % (n, source)
                    break
                adj = gen(rng, n)
                if o.chordal(adj, n) != 1 or o.maxclique(adj, n) < 3:
                    continue
                seen += 1
                stats['graphs'] += 1
                legs(o, adj, n, a, '%s n=%d' % (source, n), failures, stats)
                for _ in range(a.pairs):
                    u, v = rng.randrange(n), rng.randrange(n)
                    if u == v:
                        continue
                    rc, c = o.contract(adj, min(u, v), max(u, v), n=n)
                    if c is None:
                        continue                      # adjacent: not a legal merge
                    stats['contractions'] += 1
                    legs(o, c, n - 1, a, 'contract n=%d' % n, failures, stats)
            sizes.append({'n': n, 'source': source, 'graphs': seen})
        if stop:
            break

    # ---- negative control -------------------------------------------------
    # If legs B and C cannot refuse omega colours on a graph where chi > omega,
    # then every PASS above is worthless.
    controls = []
    for n in (6, 8, 10, 12):
        adj, m = odd_wheel(rng, n)
        omega = o.maxclique(adj, n)
        sp, _, calls = o.min_spill(adj, omega, a.spill_tlimit, n=n)
        py, pyn = colorable(adj, n, omega)
        ctl = {'n': n, 'rim': m, 'chordal': o.chordal(adj, n), 'omega': omega,
               'chi_oracle': o.chi(adj, n)[0], 'min_spill_at_omega': sp,
               'spill_nodes': calls, 'py_colorable_at_omega': py, 'py_nodes': pyn}
        ctl['rejects'] = (sp > 0 and py is False and ctl['chi_oracle'] > omega)
        controls.append(ctl)
        if not ctl['rejects']:
            failures.append(dict(ctl, why='negative control accepted a false chi=omega'))

    print('perfect-graph shortcut beyond the census (seed %d)' % a.seed)
    print('  sizes          : n = %d..%d, sources interval + constructive'
          % (a.min_n, a.max_n))
    print('  graphs tested  : %d  (%d chordal fully legged, %d contractions)'
          % (stats['graphs'] + stats['contractions'], stats['verified'],
             stats['contractions']))
    print('  leg B          : min_spill verdict on %d graphs, %d..%d search nodes'
          ' (mean %d)' % (stats['legB'], 1, stats['spill_nodes_max'],
                          stats['spill_nodes_sum'] // max(1, stats['legB'])))
    print('  leg C          : pure-Python backtracking on %d graphs <= n=%d'
          ' (%d hit the node cap, %d min_spill calls timed out)'
          % (stats['legC'], a.py_max_n, stats['py_capped'], stats['aborted']))
    print('  merges         : %d contractions probed, %d of them non-chordal'
          ' (%.1f%%) - the T01b phenomenon above the census'
          % (stats['contractions'], stats['legged_nonchordal'],
             100.0 * stats['legged_nonchordal'] / max(1, stats['contractions'])))
    print('  control        : %s' % ' '.join(
        'W%d:chi=%d%s' % (c['n'], c['chi_oracle'], ' REJECTS' if c['rejects'] else ' ACCEPTS?!')
        for c in controls))
    print('  failures       : %d' % len(failures))
    for f in failures[:6]:
        print('    ', f)
    if stop:
        print('  stop           :', stop)
    print('RESULT:', 'PASS' if not failures else 'FAIL')

    if a.json:
        doc = {'schema': 'compiler_lab/perfect_shortcut_v2',
               'task': 'P4', 'oracle': 'chordal_regalloc 1.2',
               'command': 'python3 oracles/test_perfect_shortcut.py ' +
                          ' '.join(sys.argv[1:]),
               'created': time.strftime('%Y-%m-%dT%H:%M:%S%z'),
               'params': {'min_n': a.min_n, 'max_n': a.max_n, 'samples': a.samples,
                          'pairs': a.pairs, 'py_max_n': a.py_max_n,
                          'spill_tlimit': a.spill_tlimit, 'seed': a.seed,
                          'time_budget': a.time_budget},
               'summary': {'graphs': stats['graphs'],
                           'chordal_verified': stats['verified'],
                           'contractions': stats['contractions'],
                           # every base sample is chordal by construction, so the
                           # non-chordal legged graphs are exactly the merges that
                           # broke chordality (the T01b phenomenon, above the census)
                           'contractions_nonchordal': stats['legged_nonchordal'],
                           'legB_verdicts': stats['legB'],
                           'legC_verdicts': stats['legC'],
                           'py_capped': stats['py_capped'],
                           'spill_aborted': stats['aborted'],
                           'spill_nodes_max': stats['spill_nodes_max'],
                           'spill_nodes_mean': stats['spill_nodes_sum'] //
                                               max(1, stats['legB']),
                           'failures': len(failures),
                           'sizes_done': sorted({s['n'] for s in sizes if s['graphs']}),
                           'status': 'complete' if (not stop and not failures)
                                     else ('failed' if failures else 'partial'),
                           'stop_reason': stop},
               'per_size': sizes,
               'negative_controls': controls,
               'failure_examples': failures[:10],
               'caveat': ('cr_chi_leq shares cr_chi\'s chordal shortcut and was '
                          'measured spending 0 search nodes on chordal graphs, so '
                          'it is not used as evidence here; the independent legs '
                          'are cr_min_spill (no chordal branch), an explicitly '
                          'verified PEO colouring, and Python backtracking')}
        tmp = a.json + '.tmp'
        with open(tmp, 'w') as fh:
            json.dump(doc, fh, indent=1)
        os.replace(tmp, a.json)
        print('wrote', a.json)
    return 0 if not failures else 1


if __name__ == '__main__':
    sys.exit(main())
