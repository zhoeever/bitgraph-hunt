#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""work/kri_report.py — честная сводка по exhaustive-скану Kriesell (208).

Читает state.jsonl от kriesell_exh.py и считает агрегаты только по ДИЗЪЮНКТИВНОМУ
покрытию: resume может смешивать шары разной нарезки (первый n=9 прогон делал 196
шаров по 350M масок на v8, v9-сетка — 1372 шара по ~50M), а суммировать
перекрывающиеся окна = завысить «перебрано»/«tau==1».

Проверяет, что шары основного грида накрывают [0, 2^C(n,2)) без дыр, и разбирает
примеры по категориям: цикл / не-цикл, распределение ndeg2.

Формат строки state: {"n","min_deg","lo","hi","stat":[enum,deg,tau1,mt1,viol,best_cov],
"res":[[edge_mask, ndeg2, adj[]], ...]}

Использование:
  python3 work/kri_report.py work/findings/kriesell_exh_n9_mindeg3.json.state.jsonl
"""
import argparse
import json
from collections import Counter


def connected(adj, n):
    full = (1 << n) - 1
    seen = front = 1
    while front:
        nb = 0
        for v in range(n):
            if front >> v & 1:
                nb |= adj[v]
        nb &= full & ~seen
        seen |= nb
        front = nb
    return seen == full


def is_cycle(adj, n):
    """связный и все степени ровно 2 <=> цикл C_n"""
    if len(adj) < n or n < 3:
        return False
    if not connected(adj, n):
        return False
    return all(bin(adj[i] & ((1 << n) - 1)).count("1") == 2 for i in range(n))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("state")
    ap.add_argument("--n", type=int, default=0, help="по умолчанию из первой строки")
    ap.add_argument("--min-deg", type=int, default=0)
    ap.add_argument("--examples", type=int, default=6)
    args = ap.parse_args()

    rows, bad = [], 0
    with open(args.state) as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            try:
                rows.append(json.loads(line))
            except json.JSONDecodeError:
                bad += 1          # оборванная строка = убитый прогон, игнорируем
    if not rows:
        raise SystemExit("пустой state")
    n = args.n or rows[0]["n"]
    md = args.min_deg or rows[0]["min_deg"]
    total = 1 << (n * (n - 1) // 2)

    widths = Counter(r["hi"] - r["lo"] for r in rows)
    main_w, main_c = widths.most_common(1)[0]
    keep = [r for r in rows if r["hi"] - r["lo"] == main_w]
    other = [r for r in rows if r["hi"] - r["lo"] != main_w]

    agg, best_cov = [0] * 5, 0
    for r in keep:
        for j in range(5):        # stat[5] — ЛУЧШЕЕ покрытие, не сумма
            agg[j] += r["stat"][j]
        best_cov = max(best_cov, r["stat"][5])

    ivs = sorted((r["lo"], r["hi"]) for r in keep)
    gaps, overlaps, cur = [], [], 0
    for lo, hi in ivs:
        if lo > cur:
            gaps.append((cur, lo))
        elif lo < cur:
            overlaps.append((lo, cur))
        cur = max(cur, hi)
    if cur < total:
        gaps.append((cur, total))

    print(f"n={n} min_deg={md}   файл: {args.state}")
    print(f"строк {len(rows)} (битых {bad}); основной грид: ширина {main_w:,} в {main_c} "
          f"строках; строк другой нарезки (исключены из сумм): {len(other)}")
    print(f"покрытие основного грида: {min(cur, total):,} из {total:,} масок = "
          f"{100.0 * min(cur, total) / total:.2f}%")
    print(f"  дыр {len(gaps)}" + (f", первые {gaps[:3]}" if gaps else " (нет)"))
    print(f"  наложений {len(overlaps)}" + (f", первые {overlaps[:3]}" if overlaps else " (нет)"))
    print()
    print(f"перебрано масок (дизъюнктно)     : {agg[0]:,}")
    print(f"прошли фильтр delta>={md}         : {agg[1]:,}")
    print(f"tau(G)=1 точно                    : {agg[2]:,}")
    print(f"минимально 1-жёстких (mt1)        : {agg[3]:,}")
    print(f"КОНТРПРИМЕРОВ (mt1 и ndeg2=0)    : {agg[4]:,}")
    print(f"лучшее покрытие рёбер свидетелями : {best_cov}")

    res, seen = [], set()
    for r in keep + other:
        for row in r.get("res", []):
            if row[0] in seen:
                continue
            seen.add(row[0])
            res.append(row)
    if not res:
        print("\nпримеров не записано (mt1 = 0 во всех шарах)")
        return 0
    cyc = nonc = 0
    nd = Counter()
    for row in res:
        adj = [int(x) & ((1 << n) - 1) for x in row[2]]
        nd[int(row[1])] += 1
        if is_cycle(adj, n):
            cyc += 1
        else:
            nonc += 1
    print(f"\nпримеров записано {len(res)}: циклов {cyc}, не-циклов {nonc}, "
          f"ndeg2 {dict(sorted(nd.items()))}")
    print(f"минимальный ndeg2 среди записанных: {min(nd)}")
    for row in res[: args.examples]:
        adj = [int(x) & ((1 << n) - 1) for x in row[2]]
        m = sum(bin(a).count("1") for a in adj) // 2
        print(f"  mask={row[0]:,} ndeg2={row[1]} рёбер={m} "
              f"степени={sorted(bin(a).count('1') for a in adj)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
