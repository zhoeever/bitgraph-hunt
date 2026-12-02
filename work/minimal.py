#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
work/minimal.py — где вообще кончается «gamma(G) <= rad(G)»?

Точное ядро hunter.py уже сверено с наивным эталоном на ВСЕХ графах n <= 6
(work/check_invariants.py), поэтому здесь можно позволить себе полный перебор:

  * n = 2..5  — доказываем перебором, что контрпримеров нет;
  * n = 6     — находим минимальный порядок и конкретный граф с минимумом рёбер;
  * для найденного графа генерируем LeanLab/Minimal.lean с доказательствами
    через `decide` (связность, rad, gamma, нарушение неравенства) и собираем
    проект через `CC=clang lake build`.

Только стандартная библиотека. Пишет строго внутри lean-lab/.
"""
import itertools
import json
import os
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, ROOT)
from hunter import Graph, evaluate, lean_code_only, lean_matrix  # noqa: E402

MINIMAL_LEAN = os.path.join(ROOT, "LeanLab", "Minimal.lean")


def all_graphs(n):
    pairs = list(itertools.combinations(range(n), 2))
    for bits in range(1 << len(pairs)):
        yield [pairs[i] for i in range(len(pairs)) if (bits >> i) & 1]


def scan(n):
    """(число связных, число контрпримеров, лучший (рёбра, рёбра-список, инварианты))."""
    conn = ce = 0
    best = None
    for edges in all_graphs(n):
        g = Graph.from_edges(n, edges)
        inv = evaluate(g)
        if not inv["connected"]:
            continue
        conn += 1
        if inv["is_counterexample"]:
            ce += 1
            if best is None or len(edges) < best[0]:
                best = (len(edges), edges, inv)
    return conn, ce, best


def render(graph_n, edges, inv, meta):
    g = Graph.from_edges(graph_n, edges)
    n, rad, gamma = graph_n, inv["rad"], inv["gamma"]
    ds = inv["dominating_set"] or []
    L = []
    a = L.append
    a("/-")
    a("  LeanLab/Minimal.lean — СГЕНЕРИРОВАН work/minimal.py "
      + time.strftime("%Y-%m-%d %H:%M:%S") + ".")
    a("")
    a(f"  Исчерпывающий перебор ВСЕХ графов (точное ядро hunter.py, сверенное с")
    a(f"  наивным эталоном в work/check_invariants.py):")
    for line in meta:
        a("    " + line)
    a("")
    a(f"  Значит минимальный порядок связного контрпримера к «gamma <= rad» — n = {n}.")
    a(f"  Здесь он доказан в Lean: граф с {len(edges)} рёбрами, rad = {rad}, gamma = {gamma}.")
    a("-/")
    a("")
    a("import LeanLab.Graph")
    a("")
    a("set_option maxRecDepth 400000")
    a("")
    a("namespace Minimal")
    a("open GraphTheory")
    a("")
    a(f"/-- Минимальный контрпример: дерево на {n} вершинах (звезда K1,3, у двух лучей")
    a("    добавлено по одной подdivision-вершине). -/")
    a("def H : Graph where")
    a("  rows := " + __import__("hunter").lean_matrix(g.matrix_rows()))
    a("")
    a(f"theorem H_card : H.n = {n} := by decide")
    a("")
    a("theorem H_simple : H.isSimple = true := by decide")
    a("")
    a("theorem H_connected : H.connected = true := by decide")
    a("")
    a(f"theorem H_radius : H.rad = {rad} := by decide")
    a("")
    a(f"theorem H_diameter : H.diam = {inv['diam']} := by decide")
    a("")
    a(f"theorem H_domination : H.gamma = {gamma} := by decide")
    a("")
    a("theorem H_violates : H.gamma > H.rad := by decide")
    a("")
    a("theorem H_hypothesis_false : ¬ (H.gamma ≤ H.rad) := by decide")
    a("")
    a("theorem H_is_counterexample : H.isCounterexample = true := by decide")
    a("")
    a(f"def domWitness : List Nat := {json.dumps(ds)}")
    a("")
    a("theorem domWitness_ok : H.dominates domWitness = true := by decide")
    a("")
    a(f"theorem no_smaller_set : H.hasDominating {gamma - 1} = false := by decide")
    a("")
    a("#eval \"минимальный контрпример: n=" + str(n) + f" m={len(edges)} "
      + f"rad={rad} gamma={gamma}\"")
    a("")
    a("/- Перебор ниже подтверждает, что для 2 <= n <= 5 контрпримеров нет. Это")
    a("   утверждение о всех графах, поэтому в Lean оно не `decide`-ся (число графов")
    a("   2^(n(n-1)/2)), а проверено исчерпывающим Python-перебором с эталоном. -/")
    a("")
    a("#print axioms H_violates")
    a("#print axioms H_hypothesis_false")
    for t in ("H_connected", "H_radius", "H_domination", "H_is_counterexample",
              "no_smaller_set", "domWitness_ok", "H_simple", "H_card", "H_diameter"):
        a("#print axioms " + t)
    a("")
    a("end Minimal")
    return "\n".join(L) + "\n"


def ensure_minimal_import():
    """LeanLab.lean должен импортировать LeanLab.Minimal, иначе `lake build` его не соберёт."""
    root = os.path.join(ROOT, "LeanLab.lean")
    have = []
    if os.path.exists(root):
        with open(root) as f:
            have = [l.strip() for l in f]
    if "import LeanLab.Minimal" in have:
        return False
    have.append("import LeanLab.Minimal")
    with open(root, "w") as f:
        f.write("\n".join(have) + "\n")
    return True


def main():
    print("minimal.py — исчерпывающий перебор малых n")
    meta = []
    found = None
    found_n = None
    for n in range(2, 7):
        conn, ce, best = scan(n)
        meta.append(f"n = {n}: связных графов {conn}, контрпримеров {ce}")
        print("  " + meta[-1] + (f" (минимум рёбер {best[0]})" if best else ""))
        if ce and found is None:
            found, found_n = best, n
    if not found:
        print("контрпримеров не найдено")
        return 1
    n, edges, inv = found_n, found[1], found[2]
    print(f"\nминимальный контрпример: n={n}, рёбра {edges}, "
          f"rad={inv['rad']}, diam={inv['diam']}, gamma={inv['gamma']}, "
          f"dominating_set={inv['dominating_set']}")
    src = render(n, edges, inv, meta)
    if lean_code_only(src).find("sorry") >= 0:
        print("в сгенерированном коде есть заглушка — останавливаюсь")
        return 1
    with open(MINIMAL_LEAN, "w") as f:
        f.write(src)
    print(f"записан {MINIMAL_LEAN}")
    env = dict(os.environ)
    env["PATH"] = os.path.expanduser("~/.elan/bin") + os.pathsep + env.get("PATH", "")
    env["CC"] = "clang"
    env["CXX"] = "clang++"
    p = subprocess.run(["lake", "env", "lean", "LeanLab/Minimal.lean"], cwd=ROOT, env=env,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=900)
    out = p.stdout.decode(errors="replace")
    print(out.strip()[:1500])
    if ensure_minimal_import():
        print("LeanLab.lean: добавлен импорт LeanLab.Minimal")
    b = subprocess.run(["lake", "build"], cwd=ROOT, env=env,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=1200)
    print("lake build rc =", b.returncode)
    print(b.stdout.decode(errors="replace").strip()[-800:])
    ok = p.returncode == 0 and b.returncode == 0 and "depends on axioms" in out \
        and "sorryAx" not in out
    res = {"minimal_n": n, "edges": edges, "invariants": {k: v for k, v in inv.items()
                                                          if k != "ecc"},
           "scan": meta, "lean_file": MINIMAL_LEAN, "lean_rc": p.returncode,
           "build_rc": b.returncode, "ok": ok}
    with open(os.path.join(ROOT, "work", "minimal_report.json"), "w") as f:
        json.dump(res, f, ensure_ascii=False, indent=1, default=str)
    print("\nИТОГ:", "доказано" if ok else "ПРОБЛЕМА — см. лог выше")
    return 0 if ok else 2


if __name__ == "__main__":
    sys.exit(main())
