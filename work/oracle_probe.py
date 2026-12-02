#!/usr/bin/env python3
"""Сверка оракула LeanLab.Multi со значениями fi_bundle (work/fast_invariants.so).

Генерирует Lean-файл, который печатает по строке `ROW <имя> <поле>=<значение>`
через IO.println, запускает его `lake env lean`, парсит stdout и печатает таблицу
расхождений. Никаких `decide` — только вычисление, поэтому один запуск даёт все
расхождения сразу.
"""
import json
import os
import re
import shutil
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
TMP = os.path.join(HERE, "tmp")
CAN = os.path.join(TMP, "canonical_c.json")
GEN = os.path.join(TMP, "oracle_probe.lean")
OUT = os.path.join(TMP, "oracle_probe.out")

BOOLS = {"conn", "c4", "ham", "cyc5", "cyc3"}

# Lean-выражения; {g} подставляется имя графа, HC_CAP — потолок подсчёта циклов
LEAN = {
    "m": "ecount {g} (full {g})",
    "conn": "connected {g}",
    "mind": "minDeg {g}",
    "maxd": "maxDeg {g}",
    "secd": "secDeg {g}",
    "rad": "rad {g}",
    "diam": "diam {g}",
    "evenmax": "evenMax {g}",
    "c4": "hasC4 {g}",
    "f": "Wow40.f {g}",
    "b": "Wow40.b {g}",
    "p": "Wow40.p {g}",
    "alpha": "alpha {g}",
    "omega": "omega {g}",
    "match": "mu {g}",
    "nalpha": "nalpha {g}",
    "tree": "tree {g}",
    "ipath": "ipath {g}",
    "kappa": "kappa {g}",
    "ham": "ham {g}",
    "hc": "hc {g} 4",
    "chi": "chi {g}",
    "tau3": "tau3 {g}",
    "nu3": "nu3 {g}",
    "burn": "burn {g}",
    "cyc5": "cycDiv {g} 5",
    "cyc3": "cycDiv {g} 3",
    "total": "totalChromatic {g}",
    "def133": "deficiency133 {g}",
    "def189": "deficiency189 {g}",
    "def199": "deficiency199 {g}",
    "def40": "deficiency40 {g}",
}


def lean_list(xs):
    return "[" + ", ".join(str(x) for x in xs) + "]"


def main():
    can = json.load(open(CAN))
    names = list(can)
    lines = [
        "import LeanLab.Multi",
        "set_option maxRecDepth 8000000",
        "set_option maxHeartbeats 4000000000",
        "set_option Elab.async false",
        "open Wow40 Multi",
        "",
    ]
    for nm in names:
        rec = can[nm]
        lines.append(f"def {nm} : BitGraph where")
        lines.append(f"  n := {rec['n']}")
        lines.append(f"  adj := {lean_list(rec['adj'])}")
        lines.append("")

    fields = [f for f in LEAN if not f.startswith("def")]
    for nm in names:
        inv = can[nm]["inv"]
        for f in fields:
            if f not in inv:
                continue
            if f == "total" and can[nm]["inv"]["n"] + can[nm]["inv"]["m"] > 10:
                continue  # chi'' на тотал-графе из >10 элементов не влезает в бюджет
            lines.append(f'#eval IO.println ("ROW {nm} {f}=" ++ toString ({LEAN[f].format(g=nm)}))')
        lines.append("")

    src = "\n".join(lines) + "\n"
    open(GEN, "w").write(src)

    lake = shutil.which("lake") or os.path.expanduser("~/.elan/bin/lake")
    proc = subprocess.run([lake, "env", "lean", GEN], cwd=ROOT,
                          capture_output=True, text=True, timeout=int(sys.argv[1]) if len(sys.argv) > 1 else 3600)
    open(OUT, "w").write(proc.stdout + "\n--- STDERR ---\n" + proc.stderr)
    rows = {}
    pat = re.compile(r"^ROW (\S+) (\S+?)=(\S+)", re.M)
    for m in pat.finditer(proc.stdout):
        rows.setdefault(m.group(1), {})[m.group(2)] = m.group(3)

    def norm(f, v):
        if f in BOOLS:
            return "true" if str(v) in ("1", "true") else "false"
        return str(v)

    bad = []
    for nm in names:
        inv = can[nm]["inv"]
        got = rows.get(nm, {})
        if not got:
            bad.append((nm, "<нет вывода>", "", ""))
            continue
        for f, lv in got.items():
            if f.startswith("def"):
                continue
            cv = norm(f, inv[f])
            if lv != cv:
                bad.append((nm, f, lv, cv))
    print(f"[probe] графов={len(names)} строк={len(pat.findall(proc.stdout))} "
          f"расхождений={len(bad)} rc={proc.returncode}")
    for nm, f, lv, cv in bad:
        print(f"  {nm:9s} {f:9s} lean={lv:6s} c={cv}")
    # производные дефициты: одна и та же формула на C-значениях и на Lean-значениях
    def derive(src):
        g = lambda k, d=0: int(src.get(k, d))
        b = lambda k: str(src.get(k)) == "true"
        out = {}
        if "ipath" in src:
            out["def133"] = g("n") * g("rad") + (g("n") if b("c4") else g("nalpha")) - g("n") * g("ipath")
        if "secd" in src:
            out["def189"] = (0 if (g("evenmax") <= 1 + g("secd") and b("ham")) else -1)
        if "tree" in src:
            out["def199"] = (0 if (g("tree") <= g("kappa") + 2 and b("ham")) else -1)
        if "p" in src:
            out["def40"] = g("p") + g("b") + 1 - 2 * g("f")
        return out

    print("[probe] дефициты (lean vs c):")
    for nm in names:
        lv = derive(rows.get(nm, {}))
        cv = derive({k: norm(k, v) for k, v in can[nm]["inv"].items()})
        flags = " ".join(f"{k}:{rows.get(nm, {}).get(k, '?')}/{cv.get(k, '?')}" for k in lv)
        print(f"  {nm:9s} {flags}")

    if proc.returncode != 0:
        print("--- stderr (хвост) ---")
        print("\n".join(proc.stderr.strip().splitlines()[-25:]))


if __name__ == "__main__":
    main()
