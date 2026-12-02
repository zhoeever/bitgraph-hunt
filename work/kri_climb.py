#!/usr/bin/env python3
"""Локальный подъём к контрпримеру Kriesell (гипотеза 208).

Цель: G связный, τ(G)=1 РОВНО, δ(G)>=3 и G-e НЕ 1-жёсток для КАЖДОГО ребра e
(= «минимально 1-жёсткий без вершин степени 2»). Перебор нет-изоморфных классов
(work/kriesell_geng.py) закрыл n<=12..13 и показал узкое место:

  среди τ==1 графов с δ>=3 доля рёбер со свидетелем (ncrit/m) не поднимается
  выше ~0.42 (n=10) / ~0.47 (n=12), т.е. до минимальности не хватает 9..10 рёбер.

Значит атаковать надо НЕ «найти τ==1», а НАРАСТИТЬ ПОКРЫТИЕ: это чистая задача
локального поиска, где оракул fi_kriesell за один проход 2^n отдаёт и τ, и число
критичных рёбер. Отсюда — simulated annealing / ILS по 2-switchам (степени, а
значит и δ>=3, сохраняются) с фитнесом, в котором τ==1 всегда перевешивает.

  python3 work/kri_climb.py --n 16 --reg 3 --time 600 --seed 1
  python3 work/kri_climb.py --n 14 --from work/tmp/kri_geng_n13_d34.json --time 600

Выход: work/findings/kri_climb_n<N>.json (best, история, статистика). При находке
mt1 без вершин степени 2 — мгновенная независимая перепроверка Python-эталоном.
"""
import argparse
import json
import math
import os
import random
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import multi_hunt as M           # noqa: E402
import fi_reference as REF      # noqa: E402


def score_of(b, n, adj, nodes):
    """(score, f, tau1, mt1, ndeg2, num, den, m, ncrit, exact). score=None — отброс."""
    r = b.kriesell(n, adj, node_limit=nodes)
    if r is None:
        return None
    num, den, m, ncrit, exact = r
    if m <= 0 or ncrit < 0:
        return None
    f = ncrit / m
    deg = [bin(x).count("1") for x in adj[:n]]
    ndeg2 = sum(1 for x in deg if x == 2)
    if den == 0:                      # τ>1 без точной оценки — далеко от цели
        return (0.30 + 0.30 * f, f, False, False, ndeg2, num, den, m, ncrit, exact)
    if num == den:                    # τ==1 ровно: верхний пояс, 1.0..2.0
        return (1.0 + f, f, True, ncrit == m, ndeg2, num, den, m, ncrit, exact)
    if num > den:                     # τ>1: штраф по реальной величине превышения
        pen = min(1.0, (num - den) / den)
        return (0.55 + 0.40 * f - 0.35 * pen, f, False, False, ndeg2, num, den, m, ncrit, exact)
    pen = min(1.0, (den - num) / den)  # τ<1: не 1-жёсток вообще
    return (0.45 + 0.35 * f - 0.30 * pen, f, False, False, ndeg2, num, den, m, ncrit, exact)


def g6_encode(adj, n):
    """adj -> graph6 (то же соглашение, что читает geng/shortg6). Обратна к kriesell_geng.g6_decode."""
    bits = []
    for i in range(1, n):
        for j in range(i):
            bits.append((adj[i] >> j) & 1)
    while len(bits) % 6:
        bits.append(0)
    body = "".join(chr(63 + (sum(bits[k + t] << (5 - t) for t in range(6))))
                   for k in range(0, len(bits), 6))
    return chr(63 + n) + body


def edges_of(adj, n):
    return [(u, v) for u in range(n) for v in range(u + 1, n) if (adj[u] >> v) & 1]


def switch(adj, n, rng):
    """Один 2-switch: a-b, c-d -> a-c, b-d. Сохраняет степени; None если не вышло."""
    es = edges_of(adj, n)
    if len(es) < 2:
        return None
    for _ in range(30):
        (a, b), (c, d) = rng.sample(es, 2)
        if len({a, b, c, d}) < 4:
            continue
        if (adj[a] >> c) & 1 or (adj[b] >> d) & 1:
            continue
        out = list(adj)
        for u, v in ((a, b), (c, d)):
            out[u] &= ~(1 << v)
            out[v] &= ~(1 << u)
        for u, v in ((a, c), (b, d)):
            out[u] |= 1 << v
            out[v] |= 1 << u
        return out
    return None


def slide(adj, n, rng):
    """Сдвиг ребра: a-b -> a-x (x вне соседей a, x!=b). Меняет степени, но не их сумму."""
    es = edges_of(adj, n)
    for _ in range(30):
        (a, b) = rng.choice(es)
        x = rng.randrange(n)
        if x == a or x == b or (adj[a] >> x) & 1:
            continue
        out = list(adj)
        out[a] &= ~(1 << b)
        out[b] &= ~(1 << a)
        out[a] |= 1 << x
        out[x] |= 1 << a
        if min(bin(v).count("1") for v in out[:n]) < 3:
            return None
        return out
    return None


def load_seeds(paths, want_n=None):
    out = []
    for p in paths or []:
        if not os.path.exists(p):
            print("[seed] пропускаю (нет файла):", p)
            continue
        try:
            d = json.load(open(p))
        except Exception as e:
            print("[seed] битый JSON", p, e)
            continue
        n = int(d.get("n", 0))
        if want_n and n != want_n:
            continue
        for key in ("tau1_best_examples", "nearmiss_one_edge"):
            for row in d.get(key) or []:
                # tau1_best_examples: (cov, miss, g6, adj, ndeg2); nearmiss: (miss, m, ncrit, g6, ndeg2, adj)
                adj = row[3] if key == "nearmiss_one_edge" else row[3]
                if isinstance(adj, list) and len(adj) >= n:
                    out.append(list(adj[:n]))
        # mt1_examples: [adj, ndeg2, m, ncrit]
        for row in d.get("mt1_examples") or []:
            if isinstance(row, list) and isinstance(row[0], list) and len(row[0]) >= n:
                out.append(list(row[0][:n]))
    return out


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, required=True)
    ap.add_argument("--reg", type=int, default=3, help="r-регулярная затравка (0 — любой δ>=3)")
    ap.add_argument("--time", dest="seconds", type=int, default=600)
    ap.add_argument("--iters", type=int, default=0, help="жёсткий лимит итераций (0 — по времени)")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--nodes", type=int, default=1 << 22, help="node_limit для fi_kriesell")
    ap.add_argument("--starts", type=int, default=0, help="сколько независимых стартов (0 — пока время)")
    ap.add_argument("--kicks", type=int, default=3, help="силу ILS-пинка в 2-свичах")
    ap.add_argument("--tmax", type=float, default=0.06)
    ap.add_argument("--tmin", type=float, default=0.002)
    ap.add_argument("--slide", type=float, default=0.0, help="доля ходов «сдвиг ребра» (ломает регулярность)")
    ap.add_argument("--elites", type=int, default=12, help="размер элитного пула для рестартов")
    ap.add_argument("--elite-restart", type=float, default=0.75, help="доля стартов из элиты")
    ap.add_argument("--from", dest="frm", action="append", default=[],
                    help="JSON work/kriesell_geng.py как источник затравок (можно несколько)")
    ap.add_argument("--out", default="")
    ap.add_argument("--report-every", type=int, default=200)
    a = ap.parse_args(argv)

    n = a.n
    if n > 22:
        raise SystemExit("n>22 не поддерживает оракул (FI_MAX_N=22)")
    rng = random.Random(a.seed)
    b = M.Bundle(node_limit=a.nodes)
    t0 = time.time()
    ev = 0
    tau1_ev = 0

    best = None       # (f, m, ncrit, adj, num, den, ndeg2)
    hit = None
    # Элитный пул: без него каждый новый старт начинается с чистого случайного
    # регулярника, и найденный склон теряется — у τ==1-кубических графов ncrit=0
    # очень часто (замер n=14: 28% оценок дают τ==1, а из них с ncrit>0 меньшинство),
    # поэтому случайный рестарт почти всегда слеп.
    elites: list = []
    elite_keys = set()

    def evaluate(adj):
        nonlocal ev, tau1_ev
        s = score_of(b, n, adj, a.nodes)
        ev += 1
        if s is None:
            return None, None
        if s[2]:
            tau1_ev += 1
        return s, adj

    def note(cur, adj):
        nonlocal best, hit
        if cur is None:
            return
        sc, f, tau1, mt1, ndeg2, num, den, m, ncrit, exact = cur
        if tau1 and mt1 and ndeg2 == 0 and exact:
            print(f"!!! КАНДИДАТ n={n}: τ==1, ncrit==m=={m}, ndeg2=0, exact={exact}", flush=True)
            ok = M.minimally_tough_ref(n, adj, REF)
            print("    Python-эталон minimally_tough_ref =", ok, flush=True)
            if ok:
                hit = {"n": n, "adj": list(adj), "m": m,
                       "graph6": g6_encode(list(adj), n), "ndeg2": ndeg2}
                print("    ПОДТВЕРЖДЕНО эталоном — сохранено", flush=True)
        if tau1 and exact and (best is None or (f, -m) > (best[0], -best[1])):
            best = (f, m, ncrit, list(adj), num, den, ndeg2)
        if tau1 and exact and ncrit > 0:
            key = tuple(sorted(adj[:n]))
            if key not in elite_keys and (len(elites) < a.elites or f > elites[-1][0]):
                elite_keys.add(key)
                elites.append((f, list(adj), m, ncrit))
                elites.sort(key=lambda x: -x[0])
                for x in elites[a.elites:]:
                    elite_keys.discard(tuple(sorted(x[1])))
                del elites[a.elites:]

    seeds = load_seeds(a.frm, n)
    if seeds:
        print(f"[seed] {len(seeds)} затравок из {a.frm}", flush=True)
    if a.reg and (n * a.reg) % 2:
        raise SystemExit(f"n*r нечётно (n={n}, r={a.reg}) — регулярной затравки не бывает; "
                         "дай --reg 4 или --from с графами размера n")
    if not a.reg and not seeds:
        raise SystemExit("--reg 0 работает только вместе с --from (иначе строить старт нечем)")

    starts = 0
    while time.time() - t0 < a.seconds and (not a.iters or ev < a.iters):
        starts += 1
        # ---- старт: затравка (с адаптацией размера) или случайный регулярник
        cur = None
        if elites and rng.random() < a.elite_restart:
            cur = list(rng.choice(elites)[1])       # ILS: рестарт прямо в найденный склон
        elif seeds and rng.random() < 0.5:
            s = rng.choice(seeds)
            if len(s) == n:
                cur = list(s)
        if cur is None and a.reg:
            for _ in range(3000):
                g = M.rand_regular(n, a.reg, rng)
                if g is not None:
                    cur = g
                    break
        if cur is None:
            continue
        cur_s = evaluate(cur)[0]
        if cur_s is None:
            continue
        note(cur_s, cur)
        # ---- annealing по расписанию внутри одного старта
        span = max(20.0, a.seconds / max(1, a.starts or 40))
        te = time.time()
        while time.time() - te < span and (not a.iters or ev < a.iters):
            left = max(0.0, (t0 + a.seconds - time.time()))
            frac = 1.0 - min(1.0, (time.time() - te) / span) if span else 0.0
            T = a.tmin + (a.tmax - a.tmin) * frac * max(0.05, min(1.0, left / a.seconds))
            for _ in range(a.kicks):
                mv = slide if (a.slide and rng.random() < a.slide) else switch
                cand = mv(cur, n, rng)
                if cand is None:
                    break
                cur = cand
            cs = evaluate(cur)[0]
            if cs is None:
                continue
            note(cs, cur)
            if cs[0] >= cur_s[0]:
                cur_s = cs
                continue
            if rng.random() < math.exp((cs[0] - cur_s[0]) / max(T, 1e-9)):
                cur_s = cs
            if a.report_every and ev % a.report_every == 0:
                bs = f"{best[0]*100:.1f}% ({best[2]}/{best[1]})" if best else "нет τ==1"
                print(f"  n={n} ev {ev:,} τ==1 доля {tau1_ev/max(ev,1):.2f} "
                      f"лучшее покрытие {bs} старт {starts} T={T:.3f} "
                      f"{ev/max(time.time()-t0,1e-9):.1f}/с", flush=True)
        if a.starts and starts >= a.starts:
            break
        if hit:
            break

    el = time.time() - t0
    res = {"n": n, "reg": a.reg, "evals": ev, "tau1_evals": tau1_ev,
           "starts": starts, "seconds": round(el, 1),
           "best_cov": None if best is None else round(best[0] * 1000),
           "best_m": None if best is None else best[1],
           "best_ncrit": None if best is None else best[2],
           "best_ndeg2": None if best is None else best[6],
           "best_adj": None if best is None else best[3],
           "elite_top": None if not elites else round(elites[0][0] * 1000),
           "hit": hit, "nodes": a.nodes, "seed": a.seed}
    print(json.dumps({k: v for k, v in res.items() if k != "best_adj"}, ensure_ascii=False, indent=1))
    if best:
        print(f"[best] n={n} покрытие {best[2]}/{best[1]} = {best[0]*100:.1f}%‰, "
              f"δ>=3 (ndeg2={best[6]}), τ={best[4]}/{best[5]}")
    out = a.out or os.path.join(HERE, "findings", f"kri_climb_n{n}_r{a.reg}_{a.seed}.json")
    os.makedirs(os.path.dirname(out), exist_ok=True)
    res["elites"] = [[round(x[0], 4), x[1], x[2], x[3]] for x in elites]
    with open(out, "w") as f:
        json.dump(res, f, ensure_ascii=False, indent=1)
    print("[out]", out)
    return 0 if not hit else 2


if __name__ == "__main__":
    raise SystemExit(main())
