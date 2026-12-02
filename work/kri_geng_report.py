#!/usr/bin/env python3
"""Сводка по нет-изоморфным Kriesell-шарам (work/kriesell_geng.py).

Суммирует частичные/полные JSON по n, помечает НЕЗАВЕРШЁННЫЕ шары (в чекпойнте
нет поля "seconds"), сверяет сумму графов с ожидаемым числом из `geng -u -v` и
ищет контрпримеры. Честность: пока хоть один шар незавершён, утверждение
«перебрано всё» для этого n не выдвигается — порядок вывода geng идёт вглубь,
поэтому частичный шар НЕ равен «все графы с e<=X».

v15: если шар работал с --screen, то поле "graphs" считает только графы, дошедшие
до дорогого oвала, а ПОЛНОТА класса меряется полем "seen" (= всё, что выдал geng).
Сверка с --expect идёт по seen, если оно есть.

  python3 work/kri_geng_report.py 'work/tmp/geng11/n11_*.json' [--expect 577050233]
"""
import glob
import json
import sys

FIELDS = ("graphs", "seen", "screened_out", "tau1", "tau_gt1", "tau_lt1", "mt1",
          "violations", "ref_checked", "ref_bad", "rc_bad", "screen_fail",
          "lam_ge_delta", "lam_eq_2")


def main(argv):
    pats = [a for a in argv if not a.startswith("--")]
    expect = None
    if "--expect" in argv:
        expect = int(argv[argv.index("--expect") + 1].replace(",", ""))
    rows = []
    for pat in pats:
        for f in sorted(glob.glob(pat)):
            try:
                rows.append((f, json.load(open(f))))
            except Exception as e:  # битый/недописанный JSON
                print(f"!! {f}: {e}")
    if not rows:
        print("нет файлов по шаблону", pats)
        return 1

    by_n = {}
    for f, d in rows:
        by_n.setdefault(int(d["n"]), []).append((f, d))

    for n in sorted(by_n):
        group = by_n[n]
        print(f"=== n={n}: шаров {len(group)} ===")
        tot = {k: 0 for k in FIELDS}
        partial, best_cov, min_miss = [], -1, 10**9
        screened = any(int(d.get("screen") or 0) for _, d in group)
        for f, d in group:
            if "seconds" not in d:
                partial.append(f)
            for k in FIELDS:
                tot[k] += int(d.get(k) or 0)
            best_cov = max(best_cov, int(d.get("best_cov") or -1))
            if d.get("tau1_min_missing") is not None:
                min_miss = min(min_miss, int(d["tau1_min_missing"]))
            seen = int(d.get("seen") or d.get("graphs") or 0)
            print(f"  {d['erange'] or 'all':>7}  {seen:>12,}"
                  f"{'' if not screened else '  (oвал %s, экран %s)' % (format(int(d.get('graphs') or 0), ','), format(int(d.get('screened_out') or 0), ','))}"
                  f"  tau==1 {d['tau1']:>11,}"
                  f"  tau>1 {d['tau_gt1']:>11,}  tau<1 {d['tau_lt1']:>10,}"
                  f"  mt1 {d['mt1']:>3}  viol {d['violations']:>3}"
                  f"  покрытие {d['best_cov']:>4}‰  min_missing {d.get('tau1_min_missing')}"
                  f"{'  [ЧАСТИЧНО]' if 'seconds' not in d else ''}")
        full = tot["seen"] if tot["seen"] else tot["graphs"]
        print(f"  ИТОГО graphs {full:,}"
              + (f"  (до oвала дошло {tot['graphs']:,}, экран отбросил "
                 f"{tot['screened_out']:,} = "
                 f"{100.0 * tot['screened_out'] / max(1, full):.1f}%)" if screened else "")
              + f"  tau==1 {tot['tau1']:,}"
              f"  tau>1 {tot['tau_gt1']:,}  tau<1 {tot['tau_lt1']:,}"
              f"  mt1 {tot['mt1']}  КОНТРПРИМЕРОВ {tot['violations']}"
              f"  покрытие {best_cov}‰  min_missing {min_miss if min_miss < 10**9 else None}")
        if tot["screen_fail"] or tot["lam_ge_delta"]:
            print(f"  экран: сбоев {tot['screen_fail']}, lambda>=Delta среди прошедших "
                  f"{tot['lam_ge_delta']}, lambda=2 {tot['lam_eq_2']}")
        print(f"  сверка с Python-эталоном: проверено {tot['ref_checked']}, расхождений {tot['ref_bad']};"
              f"  отказов оракула {tot['rc_bad']}")
        if expect is not None and len(by_n) == 1:
            mark = "СОВПАЛО" if expect == full else "РАСХОЖДЕНИЕ"
            print(f"  против geng -u: ожидалось {expect:,}, получено {full:,} -> {mark}")
        if partial:
            print(f"  !! незавершённых шаров: {len(partial)} ({', '.join(partial[:3])}...) —"
                  f" результат по этому n НЕ полный")
        if tot["violations"]:
            print("  !!! ЕСТЬ КОНТРПРИМЕРЫ, см. violations_list в JSON шаров !!!")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
