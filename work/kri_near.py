#!/usr/bin/env python3
"""kri_near.py — профиль дефицита критичности D(e) у near-miss и проверка
гипотезы «у 1-жёсткого графа каждое ребро имеет D(e) <= 1».

D(e) = min over S: (e — мост в G-S)  (|S| - c(G-S)).
  e критично <=> D(e) <= 0;  miss = #{e : D(e) >= 1} = m - ncrit.

Режимы:
  --files 'work/tmp/kri_geng_n13_d34.json' ...   разбор near-miss/best из JSON
  --scan N [--min-deg D --max-deg E --biconn --reg R --limit K]   по классу geng
  --probe                                        известные графы (Petersen, Q4, ...)
"""
import argparse, glob, json, os, sys, time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import multi_hunt as M            # noqa: E402
import kriesell_geng as KG        # noqa: E402

NOEDGE = -999999


def popc(x):
    return bin(x).count('1')


def edge_connectivity(adj, n):
    """точный lambda(G) по ДП над разрезами (только маски, содержащие вершину 0)"""
    full = (1 << n) - 1
    cut = [0] * (1 << n)
    best = None
    for mask in range(1, 1 << n):
        lb = mask & -mask
        v = lb.bit_length() - 1
        prev = mask ^ lb
        c = cut[prev] + popc(adj[v]) - 2 * popc(adj[v] & prev)
        cut[mask] = c
        if not (mask & 1) or mask == full:
            continue
        if best is None or c < best:
            best = c
    return best


def in_2ec(adj, n, u, v):
    """лежит ли ребро (u,v) в каком-то 2-рёберном разрезе (G-e имеет мост)"""
    a = list(adj)
    a[u] &= ~(1 << v)
    a[v] &= ~(1 << u)
    return has_bridge(a, n)


def has_bridge(adj, n):
    """наличие моста (итеративный Тарьян)"""
    full = (1 << n) - 1
    if full and KG_comp(adj, n, full) != 1:
        return False  # G-e уже несвязен: e — мост G, а не элемент 2-разреза
    tin = {}
    low = {}
    it = []
    timer = [0]
    for s in range(n):
        if s in tin:
            continue
        stack = [(s, -1, [s])]
        tin[s] = low[s] = timer[0]
        timer[0] += 1
        while stack:
            v, parent, nbrs = stack[-1]
            if nbrs:
                u = nbrs.pop(0)
                if u == parent:
                    continue
                if u in tin:
                    if tin[u] < low[v]:
                        low[v] = tin[u]
                else:
                    tin[u] = low[u] = timer[0]
                    timer[0] += 1
                    nb = []
                    for w in range(n):
                        if (adj[u] >> w) & 1:
                            nb.append(w)
                    stack.append((u, v, nb))
            else:
                stack.pop()
                if stack:
                    pv = stack[-1][0]
                    if low[v] > tin[pv]:
                        return True
                    if low[v] < low[pv]:
                        low[pv] = low[v]
    return False


def KG_comp(adj, n, mask):
    seen = 0
    c = 0
    r = mask
    while r:
        lb = r & -r
        v = lb.bit_length() - 1
        if not (seen >> v) & 1:
            c += 1
            st = lb
            seen |= lb
            while st:
                b = st & -st
                st ^= b
                u = b.bit_length() - 1
                nb = adj[u] & mask & ~seen
                seen |= nb
                st |= nb
        r &= (r - 1)
    return c


def describe(b, n, adj, want_lam=True, want_2ec=True):
    r = b.kriesell(n, adj, node_limit=1 << 22)
    if r is None:
        return None
    num, den, m, ncrit, ex = r
    d = b.deficit(n, adj)
    if d is None:
        return None
    m2, mind, prof = d
    degs = [popc(x) for x in adj[:n]]
    delta, Dmax = min(degs), max(degs)
    hist = {}
    noncrit = []
    for (u, v), (D, smin) in prof.items():
        key = str(min(D, 30))
        hist[key] = hist.get(key, 0) + 1
        if D >= 1:
            noncrit.append((u, v, D, smin))
    lam = edge_connectivity(adj, n) if want_lam else None
    ec2 = 0
    if want_2ec:
        for (u, v, D, smin) in noncrit:
            if in_2ec(adj, n, u, v):
                ec2 += 1
    return {
        'n': n, 'm': m, 'ncrit': ncrit, 'miss': m - ncrit,
        'tau': (num, den) if den else 'inf',
        'tau1': bool(den and num == den),
        'delta': delta, 'Dmax_deg': Dmax, 'lambda': lam,
        'maxD': max([D for (u, v), (D, s) in prof.items()] or [0]),
        'minD': min([D for (u, v), (D, s) in prof.items()] or [0]),
        'hist': hist, 'noncrit': noncrit, 'noncrit_in_2ec': ec2,
        'degseq': sorted(degs),
    }


def cmd_files(b, a):
    rows = []
    for pat in a.files:
        for path in sorted(glob.glob(pat)):
            try:
                d = json.load(open(path))
            except Exception as e:
                print('!! не читается', path, e)
                continue
            if 'n' not in d:
                continue
            n = d['n']
            for tag, key in (('near', 'nearmiss_one_edge'), ('best', 'best_examples')):
                seen = set()
                for row in (d.get(key) or [])[:a.per_file]:
                    if key == 'nearmiss_one_edge':
                        miss, m, ncrit, s, ndeg2 = row[0], row[1], row[2], row[3], row[4]
                    else:
                        cov, s = row[0], row[1]
                        miss, m, ncrit, ndeg2 = None, None, None, None
                    if s in seen:
                        continue
                    seen.add(s)
                    adj = KG.g6_decode(s, n)
                    info = describe(b, n, adj)
                    if info is None:
                        continue
                    info['g6'] = s
                    info['src'] = os.path.basename(path)
                    info['tag'] = tag
                    rows.append(info)
    rows.sort(key=lambda x: (-x['maxD'], x['miss'] if x['miss'] is not None else 99))
    print('=== разобрано графов: %d ===' % len(rows))
    bad2 = 0
    for x in rows:
        mark = '' if x['maxD'] <= 1 else '  !! D>=2'
        if x['maxD'] >= 2:
            bad2 += 1
        print('n=%d %-16s tau=%s ncrit=%d miss=%s delta=%d Dmax=%d lam=%s maxD=%d '
              'hist=%s noncrit_in_2ec=%d/%d' % (
                  x['n'], x['g6'], '/'.join(map(str, x['tau'])) if isinstance(x['tau'], tuple) else x['tau'],
                  x['ncrit'], x['miss'], x['delta'], x['Dmax_deg'], x['lambda'], x['maxD'],
                  json.dumps(x['hist'], sort_keys=True), x['noncrit_in_2ec'],
                  len(x['noncrit'])), mark)
    print('графов с maxD>=2: %d из %d' % (bad2, len(rows)))
    if a.out:
        with open(a.out, 'w') as f:
            json.dump(rows, f, ensure_ascii=False, indent=1)
    return rows


def cmd_probe(b, a):
    graphs = {}
    # цикл C_n
    for n in (5, 6, 8, 10):
        adj = [0] * n
        for i in range(n):
            adj[i] |= 1 << ((i + 1) % n)
            adj[i] |= 1 << ((i - 1) % n)
        graphs['C%d' % n] = (n, adj)
    # полный
    for n in (4, 5, 6):
        adj = [(1 << n) - 1 - (1 << i) for i in range(n)]
        graphs['K%d' % n] = (n, adj)
    # гиперкуб Q_n
    for n in (3, 4):
        N = 1 << n
        adj = [0] * N
        for v in range(N):
            for k in range(n):
                adj[v] |= 1 << (v ^ (1 << k))
        graphs['Q%d' % n] = (N, adj)
    # Petersen
    adj = [0] * 10
    for i in range(5):
        adj[i] |= (1 << ((i + 1) % 5)) | (1 << ((i + 4) % 5)) | (1 << (5 + i))
    for i in range(5):
        adj[5 + i] |= (1 << (5 + (i + 2) % 5)) | (1 << (5 + (i + 3) % 5)) | (1 << i)
    for v in range(10):
        adj[v] &= (1 << 10) - 1
    graphs['Petersen'] = (10, adj)
    # снарк Снайпера / трицикл? добавим K_{3,3}, K_4-цепочки
    n = 6
    adj = [0] * n
    for i in range(3):
        for j in range(3, 6):
            adj[i] |= 1 << j
            adj[j] |= 1 << i
    graphs['K33'] = (n, adj)
    # 2-сумма двух K4 вдоль 2-рёберного разреза (кубический, lambda=2)
    def build_2sum():
        A = [0] * 4
        for i in range(4):
            for j in range(4):
                if i != j:
                    A[i] |= 1 << j
        B = list(A)
        # склеиваем: удаляем рёбра (0,1) в каждой копии и соединяем 0A-0B, 1A-1B
        for X in (A, B):
            X[0] &= ~2
            X[1] &= ~1
        nA = 4
        adj = A + [0] * 4
        for i in range(4):
            adj[nA + i] = B[i] << nA
        adj[0] |= 1 << nA
        adj[nA] |= 1 << 0
        adj[1] |= 1 << (nA + 1)
        adj[nA + 1] |= 1 << 1
        return 8, adj
    graphs['K4#K4'] = build_2sum()
    print('=== probes ===')
    for name, (n, adj) in graphs.items():
        info = describe(b, n, adj)
        if info is None:
            print('%-10s нет результата' % name)
            continue
        print('%-10s n=%2d m=%2d tau=%s ncrit=%2d miss=%2s delta=%d Dmax=%d lam=%s maxD=%d hist=%s' % (
            name, n, info['m'],
            '/'.join(map(str, info['tau'])) if isinstance(info['tau'], tuple) else info['tau'],
            info['ncrit'], info['miss'], info['delta'], info['Dmax_deg'], info['lambda'],
            info['maxD'], json.dumps(info['hist'], sort_keys=True)))


def cmd_scan(b, a):
    n = a.scan
    gargs = []
    if a.biconn:
        gargs.append('-C')
    if a.reg:
        gargs += ['-d%d' % a.reg, '-D%d' % a.reg]
    else:
        if a.min_deg:
            gargs.append('-d%d' % a.min_deg)
        if a.max_deg:
            gargs.append('-D%d' % a.max_deg)
    if a.erange:
        gargs.append('e=%s' % a.erange)
    gargs.append(str(n))
    st = {'scanned': 0, 'tau1': 0, 'checked': 0, 'maxD_hist': {}, 'maxD_worst': None,
          'D2plus': 0, 'miss_hist': {}, 'ncrit_mismatch': 0, 'noncrit_in_2ec_total': 0,
          'noncrit_total': 0}
    t0 = time.time()
    for s in KG.run_geng(gargs):
        adj = KG.g6_decode(s, n)
        st['scanned'] += 1
        r = b.kriesell(n, adj, node_limit=1 << 22, fast=True)
        if r is None:
            continue
        num, den, m, ncrit, ex = r
        if not (den and num == den):
            continue
        st['tau1'] += 1
        d = b.deficit(n, adj)
        if d is None:
            continue
        m2, mind, prof = d
        Ds = [D for (u, v), (D, s_) in prof.items()]
        miss = sum(1 for x in Ds if x >= 1)
        if miss != m - ncrit:
            st['ncrit_mismatch'] += 1
        mx = max(Ds) if Ds else 0
        k = str(min(mx, 20))
        st['maxD_hist'][k] = st['maxD_hist'].get(k, 0) + 1
        if mx >= 2:
            st['D2plus'] += 1
            if st['maxD_worst'] is None or mx > st['maxD_worst'][0]:
                st['maxD_worst'] = [mx, m, ncrit, s, json.dumps(
                    sorted([D for D in Ds if D >= 2], reverse=True)[:8])]
        st['miss_hist'][str(min(miss, 30))] = st['miss_hist'].get(str(min(miss, 30)), 0) + 1
        st['checked'] += 1
        if a.deep2ec and mx >= 2:
            for (u, v), (D, s_) in prof.items():
                if D >= 1:
                    st['noncrit_total'] += 1
                    if in_2ec(adj, n, u, v):
                        st['noncrit_in_2ec_total'] += 1
        if a.limit and st['scanned'] >= a.limit:
            break
        if a.progress and st['scanned'] % a.progress == 0:
            print('  ... %d просм, tau1=%d, D>=2: %d, %.0fs' % (
                st['scanned'], st['tau1'], st['D2plus'], time.time() - t0), file=sys.stderr, flush=True)
    st['seconds'] = round(time.time() - t0, 1)
    st['gargs'] = ' '.join(gargs)
    print(json.dumps(st, ensure_ascii=False))
    if a.out:
        os.makedirs(os.path.dirname(os.path.abspath(a.out)), exist_ok=True)
        with open(a.out, 'w') as f:
            json.dump(st, f, ensure_ascii=False, indent=1)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--files', nargs='*', default=[])
    ap.add_argument('--per-file', type=int, default=20)
    ap.add_argument('--scan', type=int, default=0)
    ap.add_argument('--min-deg', type=int, default=0)
    ap.add_argument('--max-deg', type=int, default=0)
    ap.add_argument('--reg', type=int, default=0)
    ap.add_argument('--erange', default='')
    ap.add_argument('--biconn', action='store_true')
    ap.add_argument('--limit', type=int, default=0)
    ap.add_argument('--progress', type=int, default=50000)
    ap.add_argument('--deep2ec', action='store_true')
    ap.add_argument('--probe', action='store_true')
    ap.add_argument('--out', default='')
    a = ap.parse_args()
    b = M.Bundle()
    if not b.has_deficit:
        print('!! fi_kriesell_deficit недоступен (нужна v11)')
        return 1
    if a.probe:
        cmd_probe(b, a)
    if a.files:
        cmd_files(b, a)
    if a.scan:
        cmd_scan(b, a)
    return 0


if __name__ == '__main__':
    sys.exit(main())
