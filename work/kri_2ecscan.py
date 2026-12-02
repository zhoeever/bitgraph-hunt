#!/usr/bin/env python3
'''Проверка структурной гипотезы H1 на всём классе (v12 fi_in2ec + v11 deficit).

H1: если tau(G) >= 1 и ребро e лежит в МИНИМАЛЬНОМ 2-рёберном разрезе G,
    то e критично (т.е. G-e уже не 1-жёстко).
Контрапозиция: некритичные рёбра не участвуют в 2-рёберных разрезах.

Заодно считает:
  * сколько графов вообще имеют 2-разрез (лямбда <= 2);
  * есть ли в них некритичные рёбра (тогда H1 нетривиальна);
  * обратное направление: бывают ли критичные рёбра вне 2-разрезов (ожидается да);
  * распределение |in2ec| по классу.

Запуск:  python3 work/kri_2ecscan.py --n 12 --min-deg 3 --max-deg 4 --biconn
'''
import argparse, json, os, sys, time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import kriesell_geng as KG
import multi_hunt as MH


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--n', type=int, required=True)
    ap.add_argument('--min-deg', type=int, default=0)
    ap.add_argument('--max-deg', type=int, default=0)
    ap.add_argument('--reg', type=int, default=0)
    ap.add_argument('--biconn', action='store_true')
    ap.add_argument('--erange', default='')
    ap.add_argument('--limit', type=int, default=0)
    ap.add_argument('--progress', type=int, default=200000)
    ap.add_argument('--out', default='')
    ap.add_argument('--maxviol', type=int, default=12)
    a = ap.parse_args()

    b = MH.Bundle()
    assert b.has_in2ec and b.has_deficit, 'нужна библиотека v12 (fi_in2ec + deficit)'
    if b.multi_version != MH.EXPECTED_VERSION:
        raise SystemExit('версия %s != ожидаемой %s' % (b.multi_version, MH.EXPECTED_VERSION))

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
    gargs.append(str(a.n))

    st = {'scanned': 0, 'tau_ge_1': 0, 'has2ec': 0, 'tested': 0,
          'viol_graphs': 0, 'viol_edges': 0, 'viol_examples': [],
          'crit_outside_2ec': 0, 'graphs_crit_outside': 0,
          'ncrit_with_2ec': {}, 'in2ec_hist': {}, 'noncrit_exists': 0,
          'no_noncrit_with_2ec': 0, 'mt1': 0, 'h1_failures': 0}
    t0 = time.time()
    for s in KG.run_geng(gargs):
        adj = KG.g6_decode(s, a.n)
        st['scanned'] += 1
        r = b.kriesell(a.n, adj, node_limit=1 << 22, fast=True)
        if r is None:
            continue
        num, den, m, ncrit, ex = r
        if ncrit == m and den and num == den:
            st['mt1'] += 1
        if den and num < den:
            continue                      # tau < 1 — вне области действия H1
        st['tau_ge_1'] += 1
        i2 = b.in2ec(a.n, adj)
        if i2 is None:
            continue
        m2, c2, cut = i2
        if c2 != len(cut):
            st['cnt_mismatch'] = st.get('cnt_mismatch', 0) + 1
        st['in2ec_hist'][str(min(c2, 40))] = st['in2ec_hist'].get(str(min(c2, 40)), 0) + 1
        if cut:
            st['has2ec'] += 1
        d = b.deficit(a.n, adj)
        if d is None:
            continue
        _, _, prof = d
        if not cut:
            # lambda >= 3: есть ли вообще некритичные рёбра (теорема обещает нет
            # только при lambda == Delta)
            miss = sum(1 for (D, s_) in prof.values() if D >= 1)
            key = 'lam3plus_noncrit' if miss else 'lam3plus_allcrit'
            st[key] = st.get(key, 0) + 1
            st['miss_if_lam3'] = st.get('miss_if_lam3', 0) + miss
            continue
        st['tested'] += 1
        crit = set()
        noncrit = set()
        for e, (D, s_) in prof.items():
            (crit if D <= 0 else noncrit).add(e)
        if noncrit:
            st['noncrit_exists'] += 1
        else:
            st['no_noncrit_with_2ec'] += 1
        bad = cut & noncrit
        good = cut & crit
        st['cut_edges'] = st.get('cut_edges', 0) + len(cut)
        st['cut_crit_edges'] = st.get('cut_crit_edges', 0) + len(good)
        st['viol_edges'] += len(bad)
        st['crit_outside_2ec'] += len(crit - cut)
        if crit - cut:
            st['graphs_crit_outside'] += 1
        if bad:
            st['h1_failures'] += 1
            st['viol_graphs'] += 1
            if len(st['viol_examples']) < a.maxviol:
                st['viol_examples'].append([s, sorted(bad), sorted(cut), ncrit, m])
        st['ncrit_with_2ec'][str(min(ncrit, 40))] = \
            st['ncrit_with_2ec'].get(str(min(ncrit, 40)), 0) + 1
        if a.limit and st['scanned'] >= a.limit:
            break
        if a.progress and st['scanned'] % a.progress == 0:
            print('  ... %d просм, tau>=1 %d, с 2-разрезом %d, наруш. H1 %d, %.0fs' % (
                st['scanned'], st['tau_ge_1'], st['has2ec'], st['h1_failures'],
                time.time() - t0), file=sys.stderr, flush=True)
    st['seconds'] = round(time.time() - t0, 1)
    st['gargs'] = ' '.join(gargs)
    print(json.dumps(st, ensure_ascii=False, indent=1))
    if a.out:
        os.makedirs(os.path.dirname(os.path.abspath(a.out)), exist_ok=True)
        with open(a.out, 'w') as f:
            json.dump(st, f, ensure_ascii=False, indent=1)
    verdict = 'H1 держится' if st['viol_graphs'] == 0 else 'H1 ОПРОВЕРГНУТА'
    print('%s: просм %d, tau>=1 %d, с 2-разрезом %d, проверено %d, графов-нарушителей %d, рёбер-нарушителей %d; '
          'критичных рёбер ВНЕ 2-разрезов %d (в %d графах)' % (
              verdict, st['scanned'], st['tau_ge_1'], st['has2ec'], st['tested'],
              st['viol_graphs'], st['viol_edges'], st['crit_outside_2ec'],
              st['graphs_crit_outside']), file=sys.stderr)
    return 1 if st['viol_graphs'] else 0


if __name__ == '__main__':
    sys.exit(main())
