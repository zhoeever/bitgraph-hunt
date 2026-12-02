/-
  LeanLab/Graph.lean — формализация инвариантов конечного графа на bare Lean 4 (без Mathlib):
  связность, радиус, число доминирования.

  Всё вычислимо в ядре:
    * структурная рекурсия по Nat/List (никакого well-founded recursion — иначе `decide`
      упирается в неразвёрнутый `Nat.rec` и не проверяет цель);
    * граф — булева матрица смежности `List (List Bool)`;
    * индексы — `Nat`, выход за диапазон даёт `false` (матрица n×n, петель нет), поэтому
      все функции тотальные;
    * хелперы над списками свои и применяются в явной форме (`List.map f xs`), чтобы вывод
      `decide` не зависел от разрешения точечной нотации и инстансов.

  Соответствие определениям теории графов:
    * `connected g` — из каждой вершины достижима каждая (BFS-замыкание покрывает все);
    * `ecc g v`     — максимальное расстояние от v (`n+1`, если покрыт не весь граф);
    * `rad g`       — минимум эксцентриситетов; `diam g` — максимум;
    * `dominates g d` — каждая вершина либо в d, либо смежна с кем-то из d;
    * `gamma g`     — минимум мощности доминирующего множества (перебор подмножеств
                      мощности 0, 1, 2, … до первого доминирующего).

  Гипотеза из тестовой истории Graffiti: «для любого связного графа gamma(G) <= rad(G)».
  Файл LeanLab/Counterexample.lean (генерирует hunter.py) доказывает нарушение неравенства
  на конкретном графе через `decide`, без `sorry`.
-/

set_option maxRecDepth 400000

namespace GraphTheory

/-- Конечный простой граф: булева матрица смежности; строка `i` — соседи вершины `i`. -/
structure Graph where
  rows : List (List Bool)

/-! ### Хелперы над списками Nat (свои, тотальные, ядро их разворачивает) -/

def memN : Nat → List Nat → Bool
  | _, [] => false
  | a, b :: bs => b == a || memN a bs

def anyL {α : Type} : (α → Bool) → List α → Bool
  | _, [] => false
  | p, x :: xs => p x || anyL p xs

def allL {α : Type} : (α → Bool) → List α → Bool
  | _, [] => true
  | p, x :: xs => p x && allL p xs

def filterL : (Nat → Bool) → List Nat → List Nat
  | _, [] => []
  | p, x :: xs => if p x then x :: filterL p xs else filterL p xs

/-- Удаление повторений: накопление уже виденных элементов (структурная рекурсия по xs). -/
def dedupAux : List Nat → List Nat → List Nat
  | [], acc => acc
  | x :: xs, acc => if memN x acc then dedupAux xs acc else dedupAux xs (x :: acc)

/-- Множество элементов списка (порядок — обратный первому появлению; используется как набор). -/
def dedup (l : List Nat) : List Nat := List.reverse (dedupAux l [])

/-! ### Определения графа -/

namespace Graph

/-- Число вершин. -/
def n (g : Graph) : Nat := g.rows.length

/-- Вершины `0 .. n-1`. -/
def vertices (g : Graph) : List Nat := List.range g.n

/-- Элемент `(u, v)` матрицы смежности; вне диапазона — `false`. -/
def adj (g : Graph) (u v : Nat) : Bool :=
  match List.drop u g.rows with
  | row :: _ => match List.drop v row with
    | b :: _ => b
    | _ => false
  | _ => false

/-- Граф простой: матрица симметрична, петель нет. -/
def isSimple (g : Graph) : Bool :=
  allL (fun u => allL (fun v => g.adj u v == g.adj v u) (g.vertices)) (g.vertices)
    && allL (fun u => !g.adj u u) (g.vertices)

/-- Соседи вершины. -/
def nbrs (g : Graph) (u : Nat) : List Nat := filterL (fun v => g.adj u v) (g.vertices)

/-- Объединение соседей списка вершин. -/
def nbrsOf (g : Graph) : List Nat → List Nat
  | [] => []
  | u :: us => g.nbrs u ++ nbrsOf g us

/-- Новые вершины: соседи фронта, ещё не посещённые. -/
def step (g : Graph) (seen frontier : List Nat) : List Nat :=
  filterL (fun v => !memN v seen) (dedup (g.nbrsOf frontier))

/-- Вершины на расстоянии не больше `k` от `src` (слоистый BFS):
    шар радиуса `k+1` = шар радиуса `k` плюс соседи шара, которых в шаре ещё нет. -/
def coveredWithin (g : Graph) (src : Nat) : Nat → List Nat
  | 0 => [src]
  | k + 1 =>
      let prev := coveredWithin g src k
      prev ++ step g prev prev

/-- Достижимые из `src` (в графе из `n` вершин достаточно `n` слоёв). -/
def reachableFrom (g : Graph) (src : Nat) : List Nat := coveredWithin g src g.n

/-- Все ли вершины достижимы из `src`. -/
def coversAll (g : Graph) (src : Nat) : Bool :=
  allL (fun v => memN v (reachableFrom g src)) (g.vertices)

/-- Связность: из каждой вершины достижима каждая. -/
def connected (g : Graph) : Bool := allL (fun v => coversAll g v) (g.vertices)

/-- Глубина BFS: сколько непустых слоёв следует за слоем `{src}`
    (состояние `(seen, frontier)` — параметры, рекурсия по последнему аргументу). -/
def bfsDepth (g : Graph) (seen frontier : List Nat) : Nat → Nat
  | 0 => 0
  | fuel + 1 =>
      let next := step g seen frontier
      match next with
      | [] => 0
      | _ => 1 + bfsDepth g (seen ++ next) next fuel

/-- Эксцентриситет вершины; `n+1`, если из неё покрыт не весь граф. -/
def ecc (g : Graph) (src : Nat) : Nat :=
  if coversAll g src then bfsDepth g [src] [src] (g.n + 1) else g.n + 1

/-- Радиус: минимум эксцентриситетов. -/
def rad (g : Graph) : Nat :=
  List.foldl (fun acc v => min acc (ecc g v)) (g.n + 1) (g.vertices)

/-- Диаметр: максимум эксцентриситетов. -/
def diam (g : Graph) : Nat :=
  List.foldl (fun acc v => max acc (ecc g v)) 0 (g.vertices)

/-- `d` — доминирующее множество. -/
def dominates (g : Graph) (d : List Nat) : Bool :=
  allL (fun v => anyL (fun u => u == v || g.adj u v) d) (g.vertices)

/-- Все подмножества списка мощности ровно `k`. -/
def subsets : List Nat → Nat → List (List Nat)
  | [], _ + 1 => []
  | _, 0 => [[]]
  | v :: vs, k + 1 =>
      List.map (fun s => v :: s) (subsets vs k) ++ subsets vs (k + 1)

/-- Существует доминирующее множество мощности ровно `k`. -/
def hasDominating (g : Graph) (k : Nat) : Bool :=
  anyL (fun d => dominates g d) (subsets (g.vertices) k)

/-- Число доминирования: наименьшее `k <= n` с доминирующим множеством мощности `k`. -/
def gammaFrom (g : Graph) (k : Nat) : Nat → Nat
  | 0 => g.n + 1
  | fuel + 1 => if hasDominating g k then k else gammaFrom g (k + 1) fuel

def gamma (g : Graph) : Nat := gammaFrom g 0 (g.n + 1)

/-- Гипотеза Graffiti как вычислимое утверждение о данном графе. -/
def graffiti (g : Graph) : Bool := gamma g <= rad g

/-- Признак контрпримера: связный граф с `gamma(G) > rad(G)`. -/
def isCounterexample (g : Graph) : Bool := connected g && gamma g > rad g

/-- Печать матрицы смежности. -/
def showRow : List Bool → String
  | [] => ""
  | b :: bs => (if b then "1" else "0") ++ showRow bs

def showMatrix (g : Graph) : String :=
  List.foldl (fun acc r => acc ++ showRow r ++ "\n") "" (g.rows)

end Graph
end GraphTheory
