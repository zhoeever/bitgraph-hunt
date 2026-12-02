#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
work/kri_verify20.py — верификация конструкции 2-сумм на n=20 против geng.

Полный класс кубических биконт-графов на n=20 — 171.9M графов; его генерация с
 точной проверкой lambda — часы CPU, поэтому здесь проверяется ВЫБОРКА класса
(remod от geng, который режет класс на почти равномерные блоки). Смысл тот же,
что и в kri_2sum.py --verify для n<=18: каждый кубический биконт-граф с
lambda<=2 из проверенной части обязан получаться склейкой 2-полюсов/1-полюсов.

lambda берётся из библиотеки (v15, точный Stoer-Wagner). Для кубического графа
lambda==3 <=> полиномиальный экран выбрасывает граф, поэтому полноценный
перебор подмножеств не нужен и прогон остаётся дешёвым.

    python3 work/kri_verify20.py --n 20 --res 0 --mod 64
"""
import argparse
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import kriesell_geng as KG  # noqa: E402
import kri_2sum as S  # noqa: E402
from multi_hunt import Bundle  # noqa: E402

BATCH = 4000


def check_batch(cands, pool, st):
    """Канонизирует пачку кандидатов и проверяет принадлежность конструкции."""
    for g6, can in zip(cands, S.canonical(cands)):
        st['lambda_le_2'] += 1
        if can not in pool:
            st['outside'] += 1
            if len(st['outside_examples']) < 8:
                st['outside_examples'].append(g6)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--n', type=int, default=20)
    ap.add_argument('--res', type=int, default=0)
    ap.add_argument('--mod', type=int, default=64)
    ap.add_argument('--limit', type=int, default=0)
    ap.add_argument('--glue', default='')
    ap.add_argument('--out', default='')
    a = ap.parse_args()
    glue = a.glue or os.path.join(HERE, 'tmp', '2sum', 'n%d.txt' % a.n)
    if not os.path.exists(glue):
        raise SystemExit('нет кэша склеек ' + glue + ' — сначала kri_2sum.py')
    pool = set(x.strip() for x in open(glue) if x.strip())
    print('[pool] %d канонических форм склеек (%s)' % (len(pool), glue), flush=True)
    b = Bundle()
    t0 = time.time()
    st = {'n': a.n, 'res': a.res, 'mod': a.mod, 'pool': len(pool),
          'seen': 0, 'lambda_le_2': 0, 'outside': 0, 'lambda_hist': {},
          'outside_examples': [], 'partial': True, 'full_class': False}
    cands = []
    for s in KG.run_geng(['-q', '-C', '-d3', '-D3', str(a.n),
                          '%d/%d' % (a.res, a.mod)]):
        g6 = s.strip()
        n = ord(g6[0]) - 63
        adj = KG.g6_decode(g6, n)
        st['seen'] += 1
        lo = b.lambda_of(n, adj)
        if lo is None:
            continue
        lam = lo[0]
        st['lambda_hist'][str(lam)] = st['lambda_hist'].get(str(lam), 0) + 1
        if lam <= 2:
            cands.append(g6)
            if len(cands) >= BATCH:
                check_batch(cands, pool, st)
                cands = []
        if st['seen'] % 400000 == 0:
            print('  ... %d графов, lambda<=2: %d, вне конструкции: %d, %.0fs'
                  % (st['seen'], st['lambda_le_2'], st['outside'],
                     time.time() - t0), flush=True)
        if a.limit and st['seen'] >= a.limit:
            break
    if cands:
        check_batch(cands, pool, st)
    st['partial'] = bool(a.limit)
    st['seconds'] = round(time.time() - t0, 1)
    print('[verify20] %d/%d: просмотрено %d, с lambda<=2: %d, вне конструкции: %d, %.0fs'
          % (a.res, a.mod, st['seen'], st['lambda_le_2'], st['outside'],
             st['seconds']))
    print('           lambda:', st['lambda_hist'])
    for g6 in st['outside_examples']:
        print('        !! вне:', g6)
    if a.out:
        tmp = a.out + '.tmp'
        with open(tmp, 'w') as f:
            json.dump(st, f, ensure_ascii=False, indent=1)
        os.replace(tmp, a.out)
        print('[out]', a.out)


if __name__ == '__main__':
    main()
