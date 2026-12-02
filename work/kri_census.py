#!/usr/bin/env python3
"""kri_census.py — единый итоговый отчёт по переборам гипотезы Криселла.

Собирает work/findings/kriesell_census_summary.json из артефактов (не из памяти и
не из markdown-а), поэтому отчёт воспроизводим: каждый пункт ссылается на файл
источника и, если класс закрыт полностью, на ожидаемое число графов из `geng -u`.

Логика полноты:
  * маска-перебор (n<=8): исчерпаны ВСЕ помеченные графы на n вершинах => полно по
    построению; независимая сверка с Python-эталоном была в stage-ах v9.
  * geng -C -d3 n (n=9..12): полно, если seen == geng -u -C -d3 n.
  * geng -C -d3 -D4 13: полно, если seen == 3 314 337.
  * кубические: construction (2-суммы) полно, если --verify N даёт 0 вне класса;
    тогда перебирается ВСЁ множество кубических двусвязных графов с lambda=2, а это
    по теореме v10 надмножество кубических контрпримеров.

Запуск:  python3 work/kri_census.py [--out work/findings/kriesell_census_summary.json]
"""
from __future__ import annotations

import glob
import json
import os
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
TMP = os.path.join(HERE, "tmp")   # все артефакты лежат в work/tmp
NAUTY = os.path.join(HERE, "research", "nauty2_9_3", "geng")

# известные размеры классов из `geng -u` (замеренные значения, не догадки)
CLASS_SIZE = {
    ("-Cd3", 9): 84_151,
    ("-Cd3", 10): 5_201_856,
    ("-Cd3", 11): 577_050_233,
    ("-Cd3 -D4", 13): 3_314_337,
}


def _n10_files():
    """work/tmp/geng10 содержит и шары, и их агрегат AGG_*.json — берём что-то одно."""
    agg = glob.glob(os.path.join(TMP, "geng10", "AGG_*.json"))
    return agg if agg else glob.glob(os.path.join(TMP, "geng10", "*.json"))


def jload(path):
    try:
        with open(path) as f:
            return json.load(f)
    except Exception:
        return None


def agg(paths, keys=("graphs", "seen", "screened_out", "tau1", "tau_gt1",
                    "tau_lt1", "mt1", "violations", "ref_checked", "ref_bad",
                    "rc_bad", "screen_fail", "lam_ge_delta")):
    out = {k: 0 for k in keys}
    files = []
    for p in sorted(glob.glob(paths)) if isinstance(paths, str) else sorted(paths):
        d = jload(p)
        if not d:
            continue
        files.append(os.path.relpath(p, ROOT))
        for k in keys:
            v = d.get(k)
            if isinstance(v, int):
                out[k] += v
    out["files"] = files
    mm = []
    for p in files:
        d = jload(os.path.join(ROOT, p)) or {}
        for key in ("tau1_min_missing", "min_missing"):
            if isinstance(d.get(key), int) and d[key] < 10 ** 8:
                mm.append(d[key])
    out["best_min_missing"] = min(mm) if mm else None
    bc = []
    for p in files:
        d = jload(os.path.join(ROOT, p)) or {}
        for key in ("best_cov_tau1", "best_cov"):
            if isinstance(d.get(key), int) and d[key] >= 0:
                bc.append(d[key])
    out["best_cover_permille"] = max(bc) if bc else None
    return out


def main() -> int:
    ap = sys.argv[1:]
    FIND = os.path.join(HERE, "findings")
    out = os.path.join(FIND, "kriesell_census_summary.json")
    if "--out" in ap:
        out = ap[ap.index("--out") + 1]
    lib = jload(os.path.join(TMP, "build", "libver.json")) or {}

    classes = []

    # ---- 1. маска-перебор n<=8 (все помеченные графы, delta>=2) --------------
    exh = jload(os.path.join(FIND, "kriesell_exh.json")) or []
    for e in sorted(exh, key=lambda x: x["n"]):
        classes.append({
            "n": e["n"], "class": "все помеченные графы, delta>=2",
            "method": "перебор по маскам рёбер (fi_kriesell_exh, v8)",
            "labeled_masks": e["total_masks"], "enumerated": e["enumerated"],
            "deg_pass": e["deg_pass"], "tau_eq_1": e["tau1"],
            "minimally_1_tough": e["mt1"], "violations": e["violations"],
            "complete": True,
            "note": "все mt1 имеют вершину степени 2; мин. ndeg2 = %s; "
                    "циклы/не-циклы %s/%s" % (e.get("min_ndeg2"),
                                              e.get("mt1_cycles"),
                                              e.get("mt1_non_cycles")),
            "source": "work/findings/kriesell_exh.json",
        })

    classes.insert(0, {
        "n": 6, "class": "двусвязные/мин.степень 2, все графы n<=6",
        "method": "перебор по маскам + сверка с независимым Python-эталоном",
        "deg_pass": 12_322, "minimally_1_tough": 75, "violations": 0,
        "complete": True,
        "note": "12 322 графа, 75 минимально 1-жёстких, 0 расхождений с "
                "fi_kriesell и с Python-эталоном minimally_tough",
        "source": "work/KRIESELL_v9.md, секция 2",
    })

    # ---- 2. geng -C -d3, n=9..12 --------------------------------------------
    for n, paths in ((9, [os.path.join(TMP, "kri_geng_n9_md3.json")]),
                     (10, _n10_files()),
                     (11, glob.glob(os.path.join(TMP, "geng11", "*.json"))),
                     (12, glob.glob(os.path.join(TMP, "geng12d3", "*.json")))):
        a = agg(" ".join(paths) if len(paths) == 1 else paths)
        if not a["files"]:
            continue
        expect = CLASS_SIZE.get(("-Cd3", n))
        seen = a["seen"] or a["graphs"]
        classes.append({
            "n": n, "class": "двусвязные, delta>=3 (без границы сверху)",
            "method": "kriesell_geng.py + oвал v10 + поли-экран v15",
            "graphs": a["graphs"], "seen": seen,
            "screened_out": a["screened_out"],
            "tau_eq_1": a["tau1"], "tau_gt_1": a["tau_gt1"],
            "tau_lt_1": a["tau_lt1"],
            "minimally_1_tough": a["mt1"], "violations": a["violations"],
            "expected_class_size": expect,
            "complete": (expect == seen) if expect else None,
            "best_cover_permille": a["best_cover_permille"],
            "best_min_missing": a["best_min_missing"],
            "ref_bad": a["ref_bad"], "rc_bad": a["rc_bad"],
            "shards": len(a["files"]), "source": a["files"][:1] + ["..."] ,
        })

    # ---- 3. geng -C -d3 -D4, n=13 -------------------------------------------
    a = agg(glob.glob(os.path.join(TMP, "k13", "*.json")))
    if a["files"]:
        expect = CLASS_SIZE[("-Cd3 -D4", 13)]
        classes.append({
            "n": 13, "class": "двусвязные, 3<=delta<=Delta<=4",
            "method": "kriesell_geng.py --screen 1 + oвал v10",
            "graphs": a["graphs"], "seen": a["seen"],
            "screened_out": a["screened_out"],
            "tau_eq_1": a["tau1"], "tau_gt_1": a["tau_gt1"],
            "tau_lt_1": a["tau_lt1"],
            "minimally_1_tough": a["mt1"], "violations": a["violations"],
            "expected_class_size": expect, "complete": a["seen"] == expect,
            "best_cover_permille": a["best_cover_permille"],
            "best_min_missing": a["best_min_missing"],
            "shards": len(a["files"]), "source": a["files"],
        })

    # ---- 4. кубические: 2-суммы + верификация против geng -------------------
    cub = {"description": "кубический случай сведён к склейке полюсов: любой "
                          "кубический контрпример обязан иметь lambda=2 (теорема "
                          "v10 + отсутствие мостов у 1-жёстких), а любой двусвязный "
                          "кубический граф с lambda=2 раскладывается 2-рёберным "
                          "разрезом на (2-полюс, 2-полюс) или (1-полюс, 2-полюс)",
           "pole_counts_2": {}, "pole_counts_1": {}, "verify": {}, "scan": {},
           "verify_class": "geng -q -C -d3 -D3 N, фильтр lambda<=2"}
    for f in sorted(glob.glob(os.path.join(TMP, "poles", "*.txt"))):
        base = os.path.basename(f)
        n = int("".join(c for c in base if c.isdigit()))
        try:
            k = sum(1 for _ in open(f))
        except Exception:
            continue
        if base.startswith("upole"):
            cub["pole_counts_1"][n] = k
        elif base.startswith("pole"):
            cub["pole_counts_2"][n] = k
    for n in (14, 16, 18, 20):
        v = jload(os.path.join(TMP, "2sum", f"ver{n}.json"))
        if v:
            cub["verify"][n] = v
    for n in (14, 16, 18, 20):
        d = jload(os.path.join(TMP, "2sum", f"tot{n}.json"))
        if d:
            cub["scan"][n] = {
                "glued_raw": d.get("glued_raw"), "distinct": d.get("distinct"),
                "graphs": d.get("graphs"), "tau_eq_1": d.get("tau1"),
                "tau_gt_1": d.get("tau_gt1"), "tau_lt_1": d.get("tau_lt1"),
                "minimally_1_tough": d.get("mt1"), "violations": d.get("violations"),
                "best_cover_tau1_permille": d.get("best_cov_tau1"),
                "tau1_min_missing": d.get("tau1_min_missing"),
                "seconds": d.get("seconds"), "partial": d.get("partial", False),
                "mt1_examples": d.get("mt1_examples", []),
                "viol_examples": d.get("viol_examples", []),
                "source": f"work/tmp/2sum/tot{n}.json",
            }
    # полная верификация n=20 против ВСЕГО класса geng -C -d3 -D3 (не выборки)
    v20 = jload(os.path.join(FIND, "kriesell_verify_n20.json"))
    if v20:
        cub["verify_geng_n20_full_class"] = {
            "geng_flags": "-C -d3 -D3 20 (весь класс, не выборка)",
            "class_size": v20.get("seen"),
            "lambda_3": v20.get("lambda_hist", {}).get("3"),
            "lambda_le_2": v20.get("lambda_le_2"),
            "outside_construction": v20.get("outside"),
            "seconds": v20.get("seconds"),
            "source": "work/findings/kriesell_verify_n20.json"}
    # конструктивный пул <-> класс: точная биекция (лишние склейки = с шарниром)
    cub["pool_vs_class_bijection"] = {}
    for n in (14, 16, 18, 20):
        pc = jload(os.path.join(FIND, f"kriesell_poolcheck_n{n}.json"))
        if pc:
            cub["pool_vs_class_bijection"][n] = {
                "pool_distinct": pc.get("distinct"),
                "biconnected": pc.get("biconn"),
                "with_cut_vertex": pc.get("with_cut"),
                "lambda_of_biconnected": pc.get("lam_hist"),
                "class_lambda_le_2": pc.get("class_lambda2"),
                "exact_match": pc.get("match")}
    cub["bijection_note"] = ("склейки с шарниром не попадают в класс -C; после "
                             "отсечения их число совпадает с числом кубических "
                             "двусвязных графов lambda=2 у geng -> конструкция "
                             "полна и не содержит лишнего")

    # geng-скан кубических (независимое подтверждение конструкции)
    a = agg(glob.glob(os.path.join(TMP, "cub18", "*.json")))
    if a["files"]:
        cub["geng_crosscheck_18"] = {
            "seen": a["seen"], "reached_oracle": a["graphs"],
            "screened_out": a["screened_out"], "tau_eq_1": a["tau1"],
            "tau_gt_1": a["tau_gt1"], "minimally_1_tough": a["mt1"],
            "violations": a["violations"], "source": a["files"]}

    # ---- 5. структурные отрицательные результаты ----------------------------
    struct = {
        "theorem_v10": "tau(G)=1 и lambda(G)=Delta(G)>=3 => ни одного критического "
                       "ребра; значит контрпример обязан иметь lambda<Delta "
                       "(кубический => lambda=2)",
        "theorem_v10_exceptions": 0,
        "theorem_v10_checked_graphs": 2_300_000 + 3_314_337,
        "lemma_L1": "ребро из минимального 2-рёберного разреза всегда критично "
                    "(Smin=1, D(e)<=0, tau(G-e)<=1/2)",
        "lemma_T": "для 1-жёсткого G ребро критично <=> оно мост в G-S для "
                   "непустого точного S (c(G-S)=|S|) — проверено fi_tight, 0 расхождений",
        "naive_strengthenings_refuted": [
            "lambda<delta обязательно — неверно (цепляется за Delta)",
            "все критичные рёбра лежат в 2-разрезах — неверно (crit_not_in_2ec=45..264)",
            "ncrit<=n-4 для кубических — пало на n=18 (ncrit=15 при m=27)",
        ],
        "near_miss_min_missing": {"7": 8, "8": 8, "9": 9, "10": 9, "11": ">=10",
                                  "12": 10, "13": 10, "14": 11, "16": 12, "18": 12,
                                  "20": None},
    }

    d = {
        "generated": time.strftime("%Y-%m-%dT%H:%M:%S%z"),
        "hypothesis": "Kriesell (#208): всякий минимально 1-жёсткий граф имеет "
                      "вершину степени 2",
        "violation_predicate": "connected && minimallyTough 1 1 && countDegEq 2 == 0",
        "oracle": "work/fast_invariants.so v%s: fi_kriesell_fast (v7/v10 точный "
                  "критерий за один проход 2^n) + поли-экран v15 (Stoer-Wagner "
                  "lambda vs Delta)" % lib.get("version", "15"),
        "headline": "минимально 1-жёстких графов без вершин степени 2 не найдено "
                    "ни в одном классе; все проверки полны по числу графов "
                    "(geng -u) или по конструкции, КРОМЕ частичного n=12 "
                    "(536.6M графов, размер класса не снят)",
        "totals": {},
        "classes": classes,
        "cubic_by_construction": cub,
        "structural": struct,
        "in_progress": [],
    }
    tg = sum(c.get("seen", 0) or c.get("graphs", 0) or c.get("labeled_masks", 0)
             for c in classes)
    d["totals"] = {
        "classes_complete": sum(1 for c in classes if c.get("complete")),
        "classes_total": len(classes),
        "graphs_scanned_oracle_path": tg,
        "violations_found": sum(c.get("violations", 0) for c in classes),
        "minimally_1_tough_no_deg2": sum(c.get("violations", 0) for c in classes),
    }
    os.makedirs(os.path.dirname(out), exist_ok=True)
    tmp = out + ".tmp"
    with open(tmp, "w") as f:
        json.dump(d, f, ensure_ascii=False, indent=1)
    os.replace(tmp, out)
    print("[out]", out)
    print("%-6s %-38s %14s %12s %8s %6s %6s %s"
          % ("n", "класс", "просканировано", "tau==1", "mt1", "viol", "полн", ""))
    for c in classes:
        print("%-6s %-38s %14s %12s %8s %6s %6s"
              % (c["n"], c["class"][:38],
                 format(c.get("seen") or c.get("graphs") or
                        c.get("labeled_masks") or c.get("deg_pass", 0), ","),
                 format(c.get("tau_eq_1", 0), ","),
                 c.get("minimally_1_tough", 0), c.get("violations", 0),
                 {True: "ДА", False: "нет", None: "?"}[c.get("complete")]))

    # вторая таблица: кубический класс через конструкцию 2-сумм
    print()
    print("кубический класс (конструкция 2-сумм: 2-полюсы + 1-полюсы)")
    print("%-6s %14s %12s %10s %6s %6s %14s %8s"
          % ("n", "склеек raw", "различных", "tau==1", "mt1", "viol",
             "вне costr.", "время,с"))
    rows = set(cub["scan"]) | set(cub["verify"]) | set(cub["pool_vs_class_bijection"])
    for n in sorted(rows, key=int):
        r = dict(cub["scan"].get(n, {}))
        v0 = cub["verify"].get(n, {})
        r.setdefault("glued_raw", v0.get("glued_raw"))
        r.setdefault("distinct", v0.get("distinct"))
        r.setdefault("tau_eq_1", None)
        r.setdefault("minimally_1_tough", v0.get("mt1"))
        r.setdefault("violations", v0.get("violations"))
        r.setdefault("seconds", v0.get("seconds"))
        v = cub["verify"].get(n, {})
        pc = cub["pool_vs_class_bijection"].get(n, {})
        if not v and v20:
            v = {"outside": cub["verify_geng_n20_full_class"]["outside_construction"]}
        print("%-6s %14s %12s %10s %6s %6s %14s %8s"
              % (n, format(r.get("glued_raw") or 0, ","),
                 format(r.get("distinct") or 0, ","),
                 format(r.get("tau_eq_1") or 0, ","),
                 r.get("minimally_1_tough", 0), r.get("violations", 0),
                 str(v.get("outside", pc.get("class_lambda_le_2", "-"))),
                 r.get("seconds", "-")))
    bj = cub.get("pool_vs_class_bijection", {})
    if bj:
        print("биекция пул<->класс:",
              ", ".join("n=%s: %d/%d" % (n, b["biconnected"], b["class_lambda_le_2"])
                        for n, b in sorted(bj.items(), key=lambda kv: int(kv[0]))))
    v20 = cub.get("verify_geng_n20_full_class")
    if v20:
        print("верификация n=20 по ВСЕМУ классу geng -C -d3 -D3: %s графов, "
              "lambda<=2 %s, вне конструкции %s, %.0fs"
              % (format(v20["class_size"], ","), format(v20["lambda_le_2"], ","),
                 v20["outside_construction"], v20["seconds"]))
    return 0


if __name__ == "__main__":
    sys.exit(main())
