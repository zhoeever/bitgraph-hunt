#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
work/audit.py — финальный независимый аудит доказательства.

Делает ровно то, что нужно показать заказчику:
  1. `CC=clang lake clean` и полная сборка проекта с нуля (все модули);
  2. поиск заглушек (sorry / admit / native_decide / axiom) в коде Lean-модулей
     (комментарии вырезаются, чтобы не ловить ложные срабатывания);
  3. `#print axioms` каждого доказательства — проверяется отсутствие sorryAx;
  4. сводка из work/hunt_report.json и work/minimal_report.json.

Только стандартная библиотека. Работает в пределах lean-lab/.
"""
import json
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, ROOT)
from hunter import lean_code_only  # noqa: E402

ENV = dict(os.environ)
ENV["PATH"] = os.path.expanduser("~/.elan/bin") + os.pathsep + ENV.get("PATH", "")
ENV["CC"] = "clang"
ENV["CXX"] = "clang++"

MODULES = ["LeanLab/Graph.lean", "LeanLab/Examples.lean", "LeanLab/Counterexample.lean",
           "LeanLab/Minimal.lean", "LeanLab/Qubo.lean", "LeanLab/Basic.lean"]
PROVED = ["LeanLab/Examples.lean", "LeanLab/Counterexample.lean", "LeanLab/Minimal.lean"]
BAD = ("sorry", "sorryAx", "admit", "native_decide", "axiom",
       "implemented_by", "extern", "opaque", "partial")


def run(args, timeout=1800):
    p = subprocess.run(args, cwd=ROOT, env=ENV, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, timeout=timeout)
    return p.returncode, p.stdout.decode(errors="replace")


def main():
    report = {"ok": True, "steps": []}

    rc, out = run(["lake", "clean"])
    report["steps"].append({"cmd": "lake clean", "rc": rc})

    rc, out = run(["lake", "build"])
    clean_build = {"cmd": "CC=clang lake build (с нуля)", "rc": rc,
                   "jobs": re.findall(r"Build completed successfully \((\d+) jobs\)", out),
                   "errors": [l for l in out.splitlines() if "error" in l.lower()]}
    report["steps"].append(clean_build)
    report["clean_build_ok"] = rc == 0 and not clean_build["errors"]
    report["ok"] = report["ok"] and report["clean_build_ok"]

    placeholders = {}
    for m in MODULES:
        path = os.path.join(ROOT, m)
        if not os.path.exists(path):
            placeholders[m] = "НЕТ ФАЙЛА"
            continue
        code = lean_code_only(open(path).read())
        hits = [w for w in BAD if re.search(r"\b" + w.strip() + r"\b", code)]
        placeholders[m] = hits
    report["placeholders_by_module"] = placeholders
    report["no_placeholders"] = all(v == [] for v in placeholders.values())
    report["ok"] = report["ok"] and report["no_placeholders"]

    axioms = {}
    for m in PROVED:
        rc, out = run(["lake", "env", "lean", m])
        lines = [l for l in out.splitlines() if "depends on axioms" in l]
        names = sorted({a.strip(" []") for l in lines for a in l.split(":", 1)[1].split(",")})
        axioms[m] = {"rc": rc, "count": len(lines), "names": names,
                     "sorryAx": any("sorryAx" in a for a in names),
                     "theorems": [l.split("'")[1] for l in lines if "'" in l]}
        report["ok"] = report["ok"] and rc == 0 and not axioms[m]["sorryAx"] \
            and len(lines) > 0
    report["axioms"] = axioms

    for name in ("hunt_report.json", "minimal_report.json"):
        p = os.path.join(ROOT, "work", name)
        if os.path.exists(p):
            d = json.load(open(p))
            report[name] = {k: d.get(k) for k in
                            ("hypothesis", "verdict", "search_seconds",
                             "candidates_viewed", "minimal_n", "scan") if k in d}

    with open(os.path.join(ROOT, "work", "audit.json"), "w") as f:
        json.dump(report, f, ensure_ascii=False, indent=1)

    print("=== АУДИТ ===")
    print(f"  сборка с нуля: rc={clean_build['rc']}, {clean_build['jobs']}, "
          f"ошибок {len(clean_build['errors'])}")
    print(f"  заглушки в модулях: {placeholders}")
    for m, a in axioms.items():
        print(f"  {m}: rc={a['rc']}, доказано {a['count']}, аксиомы {a['names']}")
    for s in report.get("hunt_report.json", {}):
        print(f"  hunt: {s} = {str(report['hunt_report.json'][s])[:160]}")
    for s in report.get("minimal_report.json", {}):
        print(f"  minimal: {s} = {str(report['minimal_report.json'][s])[:160]}")
    print("\nВЕРДИКТ:", "ВСЁ ЧИСТО — доказано ядром Lean, заглушек нет"
          if report["ok"] else "ЕСТЬ ЗАМЕЧАНИЯ — см. work/audit.json")
    return 0 if report["ok"] else 2


if __name__ == "__main__":
    sys.exit(main())
