/-
  LeanLab/Minimal.lean — СГЕНЕРИРОВАН work/minimal.py 2026-11-29 15:45:15.

  Исчерпывающий перебор ВСЕХ графов (точное ядро hunter.py, сверенное с
  наивным эталоном в work/check_invariants.py):
    n = 2: связных графов 1, контрпримеров 0
    n = 3: связных графов 4, контрпримеров 0
    n = 4: связных графов 38, контрпримеров 0
    n = 5: связных графов 728, контрпримеров 0
    n = 6: связных графов 26704, контрпримеров 480

  Значит минимальный порядок связного контрпримера к «gamma <= rad» — n = 6.
  Здесь он доказан в Lean: граф с 5 рёбрами, rad = 2, gamma = 3.
-/

import LeanLab.Graph

set_option maxRecDepth 400000

namespace Minimal
open GraphTheory

/-- Минимальный контрпример: дерево на 6 вершинах (звезда K1,3, у двух лучей
    добавлено по одной подdivision-вершине). -/
def H : Graph where
  rows := [
      [false, true, true, false, false, true],
      [true, false, false, false, true, false],
      [true, false, false, true, false, false],
      [false, false, true, false, false, false],
      [false, true, false, false, false, false],
      [true, false, false, false, false, false]]

theorem H_card : H.n = 6 := by decide

theorem H_simple : H.isSimple = true := by decide

theorem H_connected : H.connected = true := by decide

theorem H_radius : H.rad = 2 := by decide

theorem H_diameter : H.diam = 4 := by decide

theorem H_domination : H.gamma = 3 := by decide

theorem H_violates : H.gamma > H.rad := by decide

theorem H_hypothesis_false : ¬ (H.gamma ≤ H.rad) := by decide

theorem H_is_counterexample : H.isCounterexample = true := by decide

def domWitness : List Nat := [0, 1, 2]

theorem domWitness_ok : H.dominates domWitness = true := by decide

theorem no_smaller_set : H.hasDominating 2 = false := by decide

#eval "минимальный контрпример: n=6 m=5 rad=2 gamma=3"

/- Перебор ниже подтверждает, что для 2 <= n <= 5 контрпримеров нет. Это
   утверждение о всех графах, поэтому в Lean оно не `decide`-ся (число графов
   2^(n(n-1)/2)), а проверено исчерпывающим Python-перебором с эталоном. -/

#print axioms H_violates
#print axioms H_hypothesis_false
#print axioms H_connected
#print axioms H_radius
#print axioms H_domination
#print axioms H_is_counterexample
#print axioms no_smaller_set
#print axioms domWitness_ok
#print axioms H_simple
#print axioms H_card
#print axioms H_diameter

end Minimal
