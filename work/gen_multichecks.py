#!/usr/bin/env python3
"""Генератор LeanLab/MultiChecks.lean.

Утверждения берутся из fi_bundle (work/fast_invariants.so), поэтому сборка Lean
падает ровно там, где оракул `LeanLab.Multi` расходится с C-ядром.
"""
import ctypes
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.dirname(HERE))
import multi_hunt as M        # noqa: E402  — формулы нарушений должны совпадать с C/Python-пулом
LIB = os.path.join(HERE, "fast_invariants.so")
NAMES = ['n', 'm', 'conn', 'mind', 'maxd', 'secd', 'rad', 'diam', 'evenmax', 'c4',
         'f', 'b', 'p', 'alpha', 'omega', 'match', 'nalpha', 'tree', 'ipath', 'kappa',
         'ham', 'hc', 'chi', 'total', 'tau3', 'nu3', 'burn', 'cyc5', 'cyc3',
         'nalpha_max', 'eccsum', 'dom', 'tdom', 'zf', 'iidom', 'sat', 'toughn', 'toughd']
NFIELDS = len(NAMES)
EXBASE = 48
FCOUNT = 112
HC_CAP = 4

lib = ctypes.CDLL(LIB)
lib.fi_bundle.restype = ctypes.c_int
lib.fi_bundle.argtypes = [ctypes.c_int, ctypes.POINTER(ctypes.c_uint32), ctypes.c_int64,
                          ctypes.c_uint32, ctypes.c_int, ctypes.POINTER(ctypes.c_int),
                          ctypes.c_int]


def bundle(edges, n, flags=0xFFFFFFFF, nodes=8_000_000):
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    buf = (ctypes.c_uint32 * n)(*adj)
    out = (ctypes.c_int * FCOUNT)()
    for i in range(FCOUNT):
        out[i] = -999999
    rc = lib.fi_bundle(n, buf, nodes, flags, HC_CAP, out, FCOUNT)
    assert rc == 0, rc
    inv = {NAMES[i]: out[i] for i in range(NFIELDS)}
    exact = [bool(out[EXBASE + i]) for i in range(NFIELDS)]
    return adj, inv, exact


V6MAXN = 7          # decide на dom/zf/sat/tough — экспонента, выше n не тянем
CHEAP = ['n', 'm', 'conn', 'mind', 'maxd', 'secd', 'rad', 'diam', 'evenmax', 'c4',
         'alpha', 'omega', 'match', 'nalpha']
V6 = ['dom', 'tdom', 'iidom', 'sat', 'zf', 'toughn', 'toughd']
FULL = (CHEAP + ['f', 'b', 'p', 'tree', 'ipath', 'kappa', 'ham', 'hc', 'chi', 'tau3',
                 'nu3', 'burn', 'cyc5', 'cyc3', 'total'] + V6)

# chi'' считается на тотал-графе из n+m элементов, поэтому decide терпим только
# для малых графов; остальные поля это не касается.
TOTAL_ITEMS_MAX = 10


def complete(n):
    return [(i, j) for i in range(n) for j in range(i + 1, n)]


def cycle(n):
    return [(i, (i + 1) % n) for i in range(n)]


def path(n):
    return [(i, i + 1) for i in range(n - 1)]


def star(n):
    return [(0, i) for i in range(1, n)]


GRAPHS = [
    ("k2", 2, complete(2), FULL),
    ("k3", 3, complete(3), FULL),
    ("k4", 4, complete(4), FULL),
    ("k5", 5, complete(5), FULL),
    ("c4", 4, cycle(4), FULL),
    ("c5", 5, cycle(5), FULL),
    ("c6", 6, cycle(6), FULL),
    ("p3", 3, path(3), FULL),
    ("p4", 4, path(4), FULL),
    ("p6", 6, path(6), FULL),
    ("s5", 5, star(5), FULL),
    ("k33", 6, [(i, 3 + j) for i in range(3) for j in range(3)], FULL),
    ("paw", 4, [(0, 1), (1, 2), (2, 0), (2, 3)], FULL),
    ("diamond", 4, [(0, 1), (1, 2), (2, 0), (0, 3), (3, 2)], FULL),
    ("bow", 7, [(0, 1), (1, 2), (1, 3), (1, 5), (5, 4), (5, 6)], FULL),
    ("k5m", 5, complete(5)[:9], FULL),
    ("cube", 8, [(0, 1), (1, 2), (2, 3), (3, 0), (4, 5), (5, 6), (6, 7), (7, 4),
                 (0, 4), (1, 5), (2, 6), (3, 7)],
     CHEAP + ['ham', 'hc', 'chi', 'cyc5', 'cyc3']),
]

LEAN = {
    'n': "{g}.n", 'm': "ecount {g} (full {g})", 'conn': "connected {g}",
    'mind': "minDeg {g}", 'maxd': "maxDeg {g}", 'secd': "secDeg {g}", 'rad': "rad {g}",
    'diam': "diam {g}", 'evenmax': "evenMax {g}", 'c4': "hasC4 {g}",
    'f': "Wow40.f {g}", 'b': "Wow40.b {g}", 'p': "Wow40.p {g}", 'alpha': "alpha {g}",
    'omega': "omega {g}", 'match': "mu {g}", 'nalpha': "nalpha {g}", 'tree': "tree {g}",
    'ipath': "ipath {g}", 'kappa': "kappa {g}", 'ham': "ham {g}",
    'hc': "hc {g} " + str(HC_CAP), 'chi': "chi {g}", 'tau3': "tau3 {g}",
    'nu3': "nu3 {g}", 'burn': "burn {g}", 'cyc5': "cycDiv {g} 5", 'cyc3': "cycDiv {g} 3",
    'total': "totalChromatic {g}",
    'dom': "dom {g}", 'tdom': "tdom {g}", 'iidom': "iidom {g}", 'sat': "sat {g}",
    'zf': "zf {g}", 'toughn': "toughNum {g}", 'toughd': "toughDen {g}",
}
BOOLISH = {'conn', 'c4', 'ham', 'cyc5', 'cyc3'}
# решето (ворота гипотез) + сами нарушения — отдельным блоком
VIOL = [
    (0, "violates40"), (133, "violates133"), (189, "violates189"), (199, "violates199"),
    (201, "violatesReed"), (202, "violatesTuza"), (203, "violatesBurn"),
    (204, "violatesDean5"), (205, "violatesSheehan"), (84, "violates84"),
    (208, "violatesKriesell"), (210, "violatesTxg3"),
]


def lean_list(xs):
    return "[" + ", ".join(str(x) for x in xs) + "]"


bundle_only_b = M.Bundle(node_limit=8_000_000)


def hyp_violated(k, inv):
    """то же решение, что принимает конвейер: берём формулу из HYPS[k]"""
    return bool(M.HYPS[k].violated(inv))


def gate_ok(k, inv):
    h = M.HYPS[k]
    return h.applies(inv) and h.certain(inv)


def main():
    head = [
        "/-",
        "  LeanLab/MultiChecks.lean — СГЕНЕРИРОВАН work/gen_multichecks.py.",
        "",
        "  Оракул `LeanLab.Multi` сверяется с `work/fast_invariants.so`: каждое",
        "  значение взято из `fi_bundle`, поэтому сборка падает ровно там, где Lean",
        "  расходится с C-ядром. Те же значения независимо подтверждает",
        "  `work/fi_reference.py`.",
        "",
        "  Запуск: lake build LeanLab.MultiChecks",
        "-/",
        "",
        "import LeanLab.Multi",
        "",
        "set_option maxRecDepth 8000000",
        "set_option maxHeartbeats 2000000000",
        "set_option Elab.async false",
        "",
        "namespace MultiChecks",
        "open Wow40 Multi",
        "",
    ]
    out = list(head)
    table = {}
    for name, n, edges, fields in GRAPHS:
        adj, inv, exact = bundle(edges, n)
        degs = [bin(a).count("1") for a in adj]
        table[name] = {"n": n, "adj": adj, "inv": inv, "exact": exact,
                       "degrees": degs, "sorted_degrees": sorted(degs), "fields": fields}
        out.append(f"def {name} : BitGraph where")
        out.append(f"  n := {n}")
        out.append(f"  adj := {lean_list(adj)}")
        out.append("")
        out.append(f"theorem {name}_degrees : degrees {name} = {lean_list(degs)} := by decide")
        for fld in fields:
            v = inv[fld]
            if v == -999999:
                continue
            if not exact[NAMES.index(fld)]:
                continue                       # C не дал точный ответ — не сертифицируем
            if fld == 'total' and n + inv['m'] > TOTAL_ITEMS_MAX:
                continue
            if fld in V6 and n > V6MAXN:
                continue
            expr = LEAN[fld].format(g=name)
            val = ("true" if v else "false") if fld in BOOLISH else str(v)
            out.append(f"theorem {name}_{fld} : {expr} = {val} := by decide")
        # ворота + нарушения: Lean-предикат обязан совпасть с формулой C
        inv['exact'] = {NAMES[i]: exact[i] for i in range(NFIELDS)}
        M.derive_tough(bundle_only_b, V6MAXN + 5, inv, n, adj)
        for k, lname in VIOL:
            if k == 208 and 'mt1' not in inv:
                continue        # минимальная жёсткость не проверялась — не сертифицируем
            if not gate_ok(k, inv):
                continue        # не все нужные поля точны
            try:
                got = bool(hyp_violated(k, inv))
            except Exception:  # noqa: BLE001 — не хватает полей, пропускаем
                continue
            out.append(f"theorem {name}_v{k} : {lname} {name} = "
                       f"{'true' if got else 'false'} := by decide")
        out.append("")
    out.append("""/-! ### согласованность индексов гипотез -/

theorem idx_agree :
    (violatesN 0 k4 = violates40 k4) ∧ (violatesN 133 k4 = violates133 k4) ∧
      (violatesN 189 k4 = violates189 k4) ∧ (violatesN 199 k4 = violates199 k4) ∧
      (violatesN 201 k4 = violatesReed k4) ∧ (violatesN 202 k4 = violatesTuza k4) ∧
      (violatesN 203 k4 = violatesBurn k4) ∧ (violatesN 204 k4 = violatesDean5 k4) ∧
      (violatesN 205 k4 = violatesSheehan k4) ∧ (violatesN 84 k4 = violates84 k4) ∧
      (violatesN 208 k4 = violatesKriesell k4) ∧
      (violatesN 210 k4 = violatesTxg3 k4) := by
  decide

theorem toy_detect : violatesToy k5 = true := by decide
theorem toy_p4 : violatesToy p4 = false := by decide
theorem toy_m5 : ecount c5 (full c5) = 5 := by decide

/-! ### инварианты v6 на известной малой серии (значения сверены с литературой)

    γ(C6)=2, γ(C7)=3, γ_t(C_n)=⌊n/2⌋+1, Z(C_n)=2, Z(P_n)=1, Z(K_n)=n−1,
    Z(K_{m,n})=m+n−2, Z(Q3)=4, s(C_n)=⌊n/3⌋, t(Petersen)=4/3, t(K_n)=∞ -/

theorem dom_c6 : dom c6 = 2 := by decide
theorem dom_p6 : dom p6 = 2 := by decide
theorem dom_s5 : dom s5 = 1 := by decide
theorem dom_k33 : dom k33 = 2 := by decide
theorem dom_p4 : dom p4 = 2 := by decide
theorem dom_k4 : dom k4 = 1 := by decide
theorem tdom_c6 : tdom c6 = 4 := by decide
theorem tdom_c5 : tdom c5 = 3 := by decide
theorem tdom_p4 : tdom p4 = 2 := by decide
theorem iidom_c6 : iidom c6 = 2 := by decide
theorem iidom_c5 : iidom c5 = 2 := by decide
theorem iidom_k33 : iidom k33 = 3 := by decide
theorem zf_c6 : zf c6 = 2 := by decide
theorem zf_p4 : zf p4 = 1 := by decide
theorem zf_p6 : zf p6 = 1 := by decide
theorem zf_k4 : zf k4 = 3 := by decide
theorem zf_k33 : zf k33 = 4 := by decide
theorem sat_c6 : sat c6 = 2 := by decide
theorem sat_k4 : sat k4 = 2 := by decide
theorem sat_p4 : sat p4 = 1 := by decide
theorem tough_c5 : toughNum c5 = 1 ∧ toughDen c5 = 1 := by decide
theorem tough_p4 : toughNum p4 = 1 ∧ toughDen p4 = 2 := by decide
theorem tough_k4 : toughDen k4 = 0 := by decide

/-! ### Vizing (гипотеза 207): γ(G)·γ(H) ≤ γ(G □ H) -/

theorem vizing_k3_k2 : dom (cartesian k3 k2) = 2 ∧ dom k3 * dom k2 = 1 := by decide
theorem vizing_p3_p3 : dom (cartesian p3 p3) = 3 ∧ dom p3 * dom p3 = 1 := by decide
theorem vizing_k4_k2 : dom (cartesian k4 k2) = 2 ∧ dom k4 * dom k2 = 1 := by decide
theorem vizing_c4_k2 : dom (cartesian c4 k2) = 2 ∧ dom c4 * dom k2 = 2 := by decide
theorem vizing_p4_k2 : dom (cartesian p4 k2) = 3 ∧ dom p4 * dom k2 = 2 := by decide
theorem vizing_sizes :
    (cartesian k3 k2).n = 6 ∧ (cartesian p3 p3).n = 9 ∧ (cartesian k4 k2).n = 8 := by decide
theorem vizing_symm : dom (cartesian k3 k2) = dom (cartesian k2 k3) := by decide
theorem vizing_no_viol :
    [violatesVizing k3 k2, violatesVizing p3 p3, violatesVizing k4 k2,
     violatesVizing c4 k2, violatesVizing p4 k2, violatesVizing c5 k2]
    == List.replicate 6 false := by
  decide
/-! ### Kriesell (гипотеза 208) и WOWII #84 / TxGraffiti #3 -/

theorem kriesell_c4 : minimallyTough c4 1 1 = true ∧ countDegEq c4 2 = 4 := by decide
theorem kriesell_c5 : minimallyTough c5 1 1 = true ∧ violatesKriesell c5 = false := by decide
theorem kriesell_k4 : minimallyTough k4 1 1 = false := by decide
theorem kriesell_c6 : minimallyTough c6 1 1 = true ∧ violatesKriesell c6 = false := by decide
theorem wow84_c6 : deficiency84 c6 = 0 ∧ violates84 c6 = false := by decide
theorem wow84_c4 : rad c4 = 2 ∧ minDeg c4 = 2 ∧ deficiency84 c4 = 0 := by decide
theorem txg3_c6 : deficiencyTxg3 c6 = 0 ∧ violatesTxg3 c6 = false := by decide
theorem txg3_k33 : deficiencyTxg3 k33 = 0 := by decide
theorem no_false_pos :
    [violates40 k4, violates133 k4, violates189 k4, violates199 k4, violatesReed k4,
     violatesTuza k4, violatesBurn k4, violatesDean5 k4, violatesSheehan k4,
     violates84 k4, violatesKriesell k4, violatesTxg3 k4,
     violates40 c6, violates133 c6, violates84 c6, violatesKriesell c6,
     violatesTxg3 c6, violatesKriesell k33, violates84 k33, violatesTxg3 k33]
    == List.replicate 20 false := by
  decide

end MultiChecks""")
    dest = os.path.join(os.path.dirname(HERE), "LeanLab", "MultiChecks.lean")
    with open(dest, "w") as fh:
        fh.write("\n".join(out) + "\n")
    with open(os.path.join(HERE, "tmp", "canonical_c.json"), "w") as fh:
        json.dump(table, fh, indent=1)
    print("wrote", dest, len(out), "lines")


if __name__ == "__main__":
    main()
