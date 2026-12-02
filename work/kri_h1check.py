#!/usr/bin/env python3
'''Поверка леммы L1 (v11 deficit + v12 fi_in2ec) — БЕЗ предположения tau>=1.

  L1. Пусть {e,f} — минимальный 2-рёберный разрез простого графа G (оба ребра
      не мосты). Тогда существует вершина x, в которой e становится мостом:
          Smin(e) = 1   и   D(e) = min_S (|S| - c(G-S)) <= 0,
      т.е. e ВСЕГДА критично: tau(G-e) <= 1/2 < 1.

Контрапозиция (то, что нужно поиску контрпримеров):
  некритичное ребро не лежит ни в одном минимальном 2-рёберном разрезе.

Скрипт проверяет обе части неравенства перебором: случайные графы, все связные
графы n<=8, произвольные классы geng (--scan). Отдельно считает, сколько раз
D(e) <= 0 случается ВНЕ 2-разрезов (обратное направление не эквивалентность).
'''
import argparse, json, os, random, sys, time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import kriesell_geng as KG
import multi_hunt as MH


def check_one(b, n, adj, st, tag):
    i2 = b.in2ec(n, adj)
    d = b.deficit(n, adj)
    if i2 is None or d is None:
        st['skipped'] += 1
        return
    m, c, cut = i2
    _, _, prof = d
    st['graphs'] += 1
    st['edges'] += m
    st['cut_edges'] += c
    if c != len(cut):
        st['cnt_mismatch'] += 1
    badD, badS = [], []
    for e in cut:
        D, s_ = prof.get(e, (None, None))
        if D is None or D > 0:
            badD.append((list(e), D))
        if s_ != 1:
            badS.append((list(e), s_))
    if badD or badS:
        st['viol'] += 1
        st['viol_D'] += 1 if badD else 0
        st['viol_Smin'] += 1 if badS else 0
        if len(st['examples']) < st['maxex']:
            st['examples'].append([tag, n, list(adj), badD[:4], badS[:4]])
    extra = sum(1 for e, (D, s_) in prof.items() if D <= 0 and e not in cut)
    st['crit_D0_outside'] += extra
    st['graphs_crit_D0_outside'] += 1 if extra else 0
    smin1 = sum(1 for e, (D, s_) in prof.items() if s_ == 1)
    st['smin1_edges'] += smin1


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--random', type=int, default=2000)
    ap.add_argument('--nmin', type=int, default=6)
    ap.add_argument('--nmax', type=int, default=16)
    ap.add_argument('--seed', type=int, default=20261202)
    ap.add_argument('--geng', type=int, default=8, help='все связные графы n<=geng')
    ap.add_argument('--scan', nargs='*', default=[], help='классы: "12 -C -d3 -D4"')
    ap.add_argument('--limit', type=int, default=200000)
    ap.add_argument('--out', default='')
    a = ap.parse_args()

    b = MH.Bundle()
    if b.multi_version != MH.EXPECTED_VERSION:
        raise SystemExit('версия %s != ожидаемой %s' % (b.multi_version, MH.EXPECTED_VERSION))
    st = {'graphs': 0, 'edges': 0, 'cut_edges': 0, 'viol': 0, 'viol_D': 0,
          'viol_Smin': 0, 'examples': [], 'skipped': 0, 'cnt_mismatch': 0,
          'crit_D0_outside': 0, 'graphs_crit_D0_outside': 0, 'smin1_edges': 0,
          'maxex': 10}
    t0 = time.time()

    rng = random.Random(a.seed)
    for i in range(a.random):
        n = rng.randint(a.nmin, a.nmax)
        p = rng.choice([0.12, 0.2, 0.3, 0.4, 0.55, 0.75])
        adj = [0] * n
        for u in range(n):
            for v in range(u + 1, n):
                if rng.random() < p:
                    adj[u] |= 1 << v
                    adj[v] |= 1 << u
        check_one(b, n, adj, st, 'rand%d' % i)

    for n in range(2, a.geng + 1):
        for s in KG.run_geng(['-c', str(n)]):
            check_one(b, n, KG.g6_decode(s, n), st, 'geng%d' % n)

    for spec in a.scan:
        parts = spec.split()
        n = int(parts[0])
        gargs = parts[1:] + [str(n)]
        cnt = 0
        for s in KG.run_geng(gargs):
            check_one(b, n, KG.g6_decode(s, n), st, 'scan:' + spec)
            cnt += 1
            if a.limit and cnt >= a.limit:
                break

    st['seconds'] = round(time.time() - t0, 1)
    print(json.dumps(st, ensure_ascii=False, indent=1))
    print('L1: графов %d, рёбер в 2-разрезах %d, НАРУШЕНИЙ %d (D %d / Smin %d); '
          'D<=0 вне 2-разрезов %d рёбер в %d графах; рёбер с Smin=1 %d; %.0fs' % (
              st['graphs'], st['cut_edges'], st['viol'], st['viol_D'], st['viol_Smin'],
              st['crit_D0_outside'], st['graphs_crit_D0_outside'], st['smin1_edges'],
              st['seconds']), file=sys.stderr)
    if a.out:
        os.makedirs(os.path.dirname(os.path.abspath(a.out)), exist_ok=True)
        with open(a.out, 'w') as f:
            json.dump(st, f, ensure_ascii=False, indent=1)
    return 1 if st['viol'] else 0


if __name__ == '__main__':
    sys.exit(main())
