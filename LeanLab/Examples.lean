/-
  LeanLab/Examples.lean — САМОПРОВЕРКА определений из LeanLab/Graph.lean.

  Зачем этот файл: `decide` в LeanLab/Counterexample.lean доказывает равенства вида
  `G.rad = 2` по ОПРЕДЕЛЕНИЯМ из Graph.lean. Если определение неверно, решатель
  честно докажет неверное значение. Здесь же инварианты families графов сравниваются
  с независимыми textbook-формулами (path/cycle/star/clique/дополнение цикла), которые
  сюда вписаны руками, а не сгенерированы охотником.

  История: первая версия `coveredWithin` строила шар как `prev ∪ N(N(prev))` и теряла
  вершины на нечётных расстояниях — на дереве это давало `connected = false`, `rad = n+1`
  при том, что `gamma` считался правильно. Зонды path/cycle/star ниже такой класс ошибок ловят.

  Все значения — из стандартных фактов:
    P_n : rad = ⌊n/2⌋, diam = n-1, gamma = ⌈n/3⌉
    C_n : rad = ⌊n/2⌋, diam = ⌊n/2⌋, gamma = ⌈n/3⌉
    K_n : rad = 1, diam = 1, gamma = 1  (n >= 2)
    S_n : rad = 1, diam = 2, gamma = 1  (звезда на n >= 2)
-/

import LeanLab.Graph

set_option maxRecDepth 400000

namespace Examples
open GraphTheory

/-! ### Конструкторы семейств -/

/-- Матрица по заданному prédikату смежности. -/
def mk (n : Nat) (f : Nat → Nat → Bool) : Graph where
  rows := List.range n |>.map (fun i => List.range n |>.map (fun j => f i j))

def path (n : Nat) : Graph := mk n (fun i j => i + 1 == j || j + 1 == i)
def cycle (n : Nat) : Graph := mk n (fun i j =>
  if i < n && j < n then (i + 1 == j || j + 1 == i) || (i + n - j == 1 || j + n - i == 1)
  else false)
def clique (n : Nat) : Graph := mk n (fun i j => i != j)
def star (n : Nat) : Graph := mk n (fun i j => (i == 0 && j != 0) || (j == 0 && i != 0))

/-- Граф Петерсена: i ~ j в 5-угольнике, плюс спицы и звёздное пятиугольное ядро. -/
def petersen : Graph where
  rows := [
    [false, true, false, false, true, true, false, false, false, false],
    [true, false, true, false, false, false, true, false, false, false],
    [false, true, false, true, false, false, false, true, false, false],
    [false, false, true, false, true, false, false, false, true, false],
    [true, false, false, true, false, false, false, false, false, true],
    [true, false, false, false, false, false, false, true, true, false],
    [false, true, false, false, false, false, false, false, true, true],
    [false, false, true, false, false, true, false, false, false, true],
    [false, false, false, true, false, true, true, false, false, false],
    [false, false, false, false, true, false, true, true, false, false]]

/-- Минимальный контрпример (n = 6): звезда K1,3 с двумя subdivided-лучами. -/
def minSix : Graph where
  rows := [
    [false, true, true, false, false, true],
    [true, false, false, false, true, false],
    [true, false, false, true, false, false],
    [false, false, true, false, false, false],
    [false, true, false, false, false, false],
    [true, false, false, false, false, false]]

/-! ### Простейшие свойства -/

theorem path8_simple : (path 8).isSimple = true := by decide
theorem cycle7_simple : (cycle 7).isSimple = true := by decide
theorem petersen_simple : petersen.isSimple = true := by decide
theorem minSix_simple : minSix.isSimple = true := by decide

theorem path8_connected : (path 8).connected = true := by decide
theorem cycle7_connected : (cycle 7).connected = true := by decide
theorem star9_connected : (star 9).connected = true := by decide
theorem petersen_connected : petersen.connected = true := by decide

/-- Дополнение K6 к пути несвязен, когда рёбер мало: независимая проверка 2x-графа. -/
theorem disconnected_two_components :
    (mk 6 (fun i j => (i == 0 && j == 1) || (i == 1 && j == 0)
                  || (i == 2 && j == 3) || (i == 3 && j == 2)
                  || (i == 4 && j == 5) || (i == 5 && j == 4))).connected = false := by decide

/-! ### Радиус и диаметр: path/cycle/star/clique -/

theorem rad_path8 : (path 8).rad = 4 := by decide
theorem diam_path8 : (path 8).diam = 7 := by decide
theorem rad_path10 : (path 10).rad = 5 := by decide
theorem diam_path10 : (path 10).diam = 9 := by decide

theorem rad_cycle7 : (cycle 7).rad = 3 := by decide
theorem diam_cycle7 : (cycle 7).diam = 3 := by decide
theorem rad_cycle8 : (cycle 8).rad = 4 := by decide
theorem diam_cycle8 : (cycle 8).diam = 4 := by decide
theorem rad_cycle9 : (cycle 9).rad = 4 := by decide

theorem rad_star9 : (star 9).rad = 1 := by decide
theorem diam_star9 : (star 9).diam = 2 := by decide
theorem rad_clique6 : (clique 6).rad = 1 := by decide
theorem diam_clique6 : (clique 6).diam = 1 := by decide

/-! ### Число доминирования: gamma(P_n) = gamma(C_n) = ceil(n/3) -/

theorem gamma_path6 : (path 6).gamma = 2 := by decide
theorem gamma_path7 : (path 7).gamma = 3 := by decide
theorem gamma_path8 : (path 8).gamma = 3 := by decide
theorem gamma_path9 : (path 9).gamma = 3 := by decide
theorem gamma_path10 : (path 10).gamma = 4 := by decide
theorem gamma_cycle6 : (cycle 6).gamma = 2 := by decide
theorem gamma_cycle7 : (cycle 7).gamma = 3 := by decide
theorem gamma_cycle8 : (cycle 8).gamma = 3 := by decide
theorem gamma_cycle9 : (cycle 9).gamma = 3 := by decide
theorem gamma_star9 : (star 9).gamma = 1 := by decide
theorem gamma_clique6 : (clique 6).gamma = 1 := by decide

/-! ### Гипотеза Graffiti выполняется на этих семействах -/

theorem graffiti_path10 : (path 10).graffiti = true := by decide
theorem graffiti_cycle9 : (cycle 9).graffiti = true := by decide
theorem graffiti_star9 : (star 9).graffiti = true := by decide
theorem graffiti_clique6 : (clique 6).graffiti = true := by decide
theorem not_counterexample_path10 : (path 10).isCounterexample = false := by decide
theorem not_counterexample_cycle8 : (cycle 8).isCounterexample = false := by decide

/-! ### Классические контрпримеры -/

/-- Граф Петерсена: rad = 2, gamma = 3 — учебный контрпример. -/
theorem petersen_rad : petersen.rad = 2 := by decide
theorem petersen_gamma : petersen.gamma = 3 := by decide
theorem petersen_violates : petersen.gamma > petersen.rad := by decide
theorem petersen_is_ce : petersen.isCounterexample = true := by decide

/-- Минимальный по порядку контрпример: n = 6 (исчерпывающий перебор всех 2^15 графов). -/
theorem minSix_rad : minSix.rad = 2 := by decide
theorem minSix_gamma : minSix.gamma = 3 := by decide
theorem minSix_violates : minSix.gamma > minSix.rad := by decide
theorem minSix_is_ce : minSix.isCounterexample = true := by decide
theorem minSix_no_dom2 : minSix.hasDominating 2 = false := by decide
theorem minSix_dom3 : minSix.hasDominating 3 = true := by decide

#eval ((path 10).rad, (path 10).gamma)
#eval ((cycle 9).rad, (cycle 9).gamma)
#eval ((star 9).rad, (star 9).gamma)
#eval petersen.isCounterexample
#eval minSix.isCounterexample

/- Здесь тоже только propext: ни заглушек, ни Classical.choice, ни native_decide. -/
#print axioms petersen_is_ce
#print axioms petersen_violates
#print axioms minSix_is_ce
#print axioms minSix_no_dom2
#print axioms rad_path10
#print axioms gamma_cycle9
#print axioms disconnected_two_components

end Examples
