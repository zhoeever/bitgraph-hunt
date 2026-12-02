/-
  LeanLab/Counterexample.lean — СГЕНЕРИРОВАН hunter.py 2026-11-29 15:41:47. Руками не править: перезапишется.

  Тестовая гипотеза из истории Graffiti:
      «для любого связного графа G  gamma(G) <= rad(G)»
  Найденный контрпример (gamma(G) > rad(G)):
      n = 10, |E| = 9, степенной профиль = [4, 3, 3, 2, 1, 1, 1, 1, 1, 1],
      rad = 2, diam = 4, gamma = 4, зазор = +2.
      Режим поиска: pack; прогон: pack n=10 round=1 rank=0 E_hard=0.000 E=1.734 seed=1959540303043883386 vars=126 terms=618 runtime=1001.1396ms.
      Достаточное условие из QUBO: 2-упаковка [1, 2, 3] => gamma >= 3; rad <= 2 (свидетели ecc(0) <= 2), универсальной вершины нет => rad = 2; точно: gamma = 4, rad = 2.

  Формальная часть: инварианты определены в LeanLab/Graph.lean (связный BFS-перебор,
  минимум мощности доминирующего множества), здесь все утверждения — замкнутые
  выражения, проверяемые `decide` конечным перебором в ядре. Никаких заглушек:
  список использованных аксиом печатается в конце файла.
-/

import LeanLab.Graph

set_option maxRecDepth 400000

namespace Counterexample
open GraphTheory

/-- Контрпример: граф на 10 вершинах, матрица смежности (строка i — соседи i). -/
def G : Graph where
  rows := [
      [false, false, true, false, true, false, false, true, true, false],
      [false, false, false, false, false, false, false, false, true, false],
      [true, false, false, false, false, false, true, false, false, true],
      [false, false, false, false, true, false, false, false, false, false],
      [true, false, false, true, false, false, false, false, false, false],
      [false, false, false, false, false, false, false, false, true, false],
      [false, false, true, false, false, false, false, false, false, false],
      [true, false, false, false, false, false, false, false, false, false],
      [true, true, false, false, false, true, false, false, false, false],
      [false, false, true, false, false, false, false, false, false, false]]

/-! ### Структурные свойства -/

theorem G_card : G.n = 10 := by decide

theorem G_simple : G.isSimple = true := by decide

theorem G_connected : G.connected = true := by decide

/-! ### Инварианты и нарушение гипотезы -/

theorem G_radius : G.rad = 2 := by decide

theorem G_diameter : G.diam = 4 := by decide

theorem G_domination : G.gamma = 4 := by decide

/-- gamma(G) = 4 > 2 = rad(G): гипотеза Graffiti для этого графа ложна. -/
theorem G_violates : G.gamma > G.rad := by decide

theorem G_hypothesis_false : ¬ (G.gamma ≤ G.rad) := by decide

theorem G_graffiti_flag : G.graffiti = false := by decide

theorem G_is_counterexample : G.isCounterexample = true := by decide

/-! ### Явные свидетели -/

/-- Доминирующее множество мощности 4, найденное охотником. -/
def domWitness : List Nat := [0, 2, 3, 8]

theorem domWitness_ok : G.dominates domWitness = true := by decide

/-- Нет доминирующего множества мощности 3 — именно это и даёт gamma = 4. -/
theorem no_smaller_set : G.hasDominating 3 = false := by decide

/-- Сертификат режима pack: 2-упаковка — вершины попарно на расстоянии >= 3
    (нет ребра и нет общего соседа), откуда gamma >= |packingSet|. -/
def packingSet : List Nat := [1, 2, 3]

def packingFar : Bool := allL (fun a => allL (fun b =>
  a == b || (!G.adj a b && allL (fun c => !(G.adj a c && G.adj b c))
      G.vertices)) packingSet) packingSet

theorem packing_far : packingFar = true := by decide

#eval "counterexample: n=10 m=9 rad=2 gamma=4"
#eval G.showMatrix

/- Аксиомы доказательства: ожидаются только propext / Quot.sound / Classical.choice;
   появление sorryAx означало бы недоказанное утверждение. -/
#print axioms G_connected
#print axioms G_radius
#print axioms G_domination
#print axioms G_violates
#print axioms G_hypothesis_false
#print axioms G_is_counterexample
#print axioms no_smaller_set
#print axioms domWitness_ok

end Counterexample
