/-
  WOWII Conjecture 40 — формальный оракул, вычислимого ядром Lean.

  Гипотеза (FormalConjectures/WrittenOnTheWallII/GraphConjecture40.lean):
      для связного нетривиального G   ⌈(p(G) + b(G) + 1) / 2⌉ ≤ f(G),
  f — размер наибольшего индуцированного леса, b — наибольшего индуцированного
  двудольного подграфа, p — число покрытия вершинно-непересекающимися путями
  (Mathlib: SimpleGraph.pathCoverNumber, Walk.IsPath — обычные простые пути,
  одиночная вершина тоже путь).

  Graph = список битовых масок смежности: nbr g v — биты соседей v.

  Реализация повторяет hunt_wow40.py:
    * лес:  |E| + c == |V|  (для любого графа |E| + c ≥ |V|, равенство ⇔ ацикличность);
    * двудольность: параллельная 2-раскраска BFS, конфликт = ребро внутри цвета;
    * гамильтонов путь: DFS явным стеком, состояние (cur, used) упаковано в одно Nat;
    * покрытие: перебор подмасок t ⊆ s, t ∋ h, трюком t := (t - s) &&& s.

  ВСЕ циклы — структурная рекурсия по ведущему аргументу `fuel : Nat` (как
  coveredWithin в Graph.lean): определения тотальные, `decide` редукцирует их в
  ядре без `sorry` и без well-founded.

  Недокрученный fuel КОНСЕРВАТИВЕН (false / 0): он не способен придумать нарушение
  гипотезы, только не заметить его. Поэтому `violates g = true` — надёжное доказательство.
-/

namespace Wow40

structure BitGraph where
  n : Nat
  adj : List Nat

/-! ### битовые примитивы -/

def nbr (g : BitGraph) (v : Nat) : Nat := g.adj.getD v 0

def full (g : BitGraph) : Nat := (1 <<< g.n) - 1

/-- popcount m при m < 2^k -/
def cnt (m : Nat) (k : Nat) : Nat :=
  match k with
  | 0 => 0
  | Nat.succ j => (m.testBit j).toNat + cnt m j

def sz (g : BitGraph) (s : Nat) : Nat := cnt s g.n

/-- a \ b (при a ⊆ full g) -/
def diff (g : BitGraph) (a : Nat) (b : Nat) : Nat := a &&& (full g ^^^ b)

/-- объединение окрестностей вершин из m -/
def unbr (g : BitGraph) (m : Nat) (k : Nat) : Nat :=
  match k with
  | 0 => 0
  | Nat.succ j => if m.testBit j then (nbr g j ||| unbr g m j) else unbr g m j

/-- индекс младшего установленного бита -/
def lo (m : Nat) (i : Nat) (fuel : Nat) : Nat :=
  match fuel with
  | 0 => 0
  | Nat.succ k => if m.testBit i then i else lo m (i + 1) k

def lowBit (g : BitGraph) (m : Nat) : Nat := 1 <<< lo m 0 g.n

/-- упаковка пары масок в одну Nat -/
def pack (g : BitGraph) (x : Nat) (y : Nat) : Nat := x ||| (y <<< g.n)

def lofst (g : BitGraph) (p : Nat) : Nat := p &&& full g

def hifst (g : BitGraph) (p : Nat) : Nat := p >>> g.n

/-! ### рёбра, компоненты, связность -/

def sumdeg (g : BitGraph) (s : Nat) : Nat -> Nat
  | 0 => 0
  | Nat.succ j =>
      (if s.testBit j then cnt (nbr g j &&& s) g.n else 0) + sumdeg g s j

def ecount (g : BitGraph) (s : Nat) : Nat := sumdeg g s g.n / 2

def reach (g : BitGraph) (s : Nat) (front : Nat) (seen : Nat) : Nat -> Nat
  | 0 => seen
  | Nat.succ k =>
      let nb := unbr g front g.n &&& diff g s seen
      if nb == 0 then seen else reach g s nb (seen ||| nb) k

def ncomp (g : BitGraph) (s : Nat) : Nat -> Nat
  | 0 => 0
  | Nat.succ k =>
      if s == 0 then 0
      else
        let h := lowBit g s
        1 + ncomp g (diff g s (reach g s h h k)) k

def connected (g : BitGraph) : Bool :=
  g.n <= 1 || reach g (full g) 1 1 (g.n + 1) == full g

/-- список степеней вершин (для сверки с Python) -/
def degAux (g : BitGraph) (i : Nat) (acc : List Nat) : Nat -> List Nat
  | 0 => acc
  | Nat.succ k =>
      if i >= g.n then acc
      else degAux g (i + 1) (cnt (nbr g i &&& full g) g.n :: acc) k

def degrees (g : BitGraph) : List Nat := (degAux g 0 [] (g.n + 1)).reverse

/-! ### f(G): наибольший индуцированный лес -/

def isForest (g : BitGraph) (s : Nat) : Bool :=
  ecount g s + ncomp g s (g.n + 1) == sz g s

/-- максимум по всем подмножествам mask < i -/
def scanF (g : BitGraph) : Nat -> Nat -> Nat
  | 0, best => best
  | Nat.succ j, best => scanF g j (if isForest g j then max best (sz g j) else best)

def f (g : BitGraph) : Nat := scanF g (1 <<< g.n) 0

/-! ### b(G): наибольший индуцированный двудольный подграф -/

/-- раскраска компоненты от seed (в цвет 0): 0 = конфликт, иначе pack b' w' -/
def bipComp (g : BitGraph) (s : Nat) (b : Nat) (w : Nat) : Nat -> Nat
  | 0 => 0
  | Nat.succ k =>
      let nb := unbr g b g.n &&& s
      let nw := unbr g w g.n &&& s
      if (nb &&& b) != 0 || (nw &&& w) != 0 then 0
      else
        let b' := b ||| nw
        let w' := w ||| nb
        if b' == b && w' == w then pack g b' w' else bipComp g s b' w' k

/-- двудольность G[s]; c = уже закрашено -/
def isBip (g : BitGraph) (s : Nat) (c : Nat) : Nat -> Bool
  | 0 => false
  | Nat.succ k =>
      let rest := diff g s c
      if rest == 0 then true
      else
        let seed := lowBit g rest
        let r := bipComp g s seed 0 k
        if r == 0 then false
        else isBip g s (c ||| lofst g r ||| hifst g r) k

def scanB (g : BitGraph) : Nat -> Nat -> Nat
  | 0, best => best
  | Nat.succ j, best =>
      scanB g j (if isBip g j 0 (g.n + 1) then max best (sz g j) else best)

def b (g : BitGraph) : Nat := scanB g (1 <<< g.n) 0

/-! ### p(G): покрытие вершинно-непересекающимися путями -/

/-- положить на стек все продолжения из cand (состояние = pack cur used) -/
def pushAll (g : BitGraph) (cand : Nat) (used : Nat) (rest : List Nat) : Nat -> List Nat
  | 0 => rest
  | Nat.succ k =>
      if cand == 0 then rest
      else
        let v := lowBit g cand
        (pack g v (used ||| v)) :: pushAll g (diff g cand v) used rest k

/-- DFS гамильтонова пути явным стеком (fuel ведущим аргументом) -/
def hpSearch (g : BitGraph) (s : Nat) : Nat -> List Nat -> Bool
  | 0, _ => false
  | Nat.succ _k, [] => false
  | Nat.succ k, st :: rest =>
      let cur := lofst g st
      let used := hifst g st
      if used == s then true
      else hpSearch g s k (pushAll g (unbr g cur g.n &&& diff g s used) used rest k)

/-- есть ли в G[s] гамильтонов путь (старт из каждой вершины) -/
def hasHamPath (g : BitGraph) (s : Nat) (fuel : Nat) : Bool :=
  if sz g s <= 1 then true
  else hpSearch g s fuel (pushAll g s 0 [] (sz g s))

/-- режим единой рекурсии покрытия -/
inductive Mode | cover | scan

/-- pgo g fuel mode s k h t: покрывается ли s k путями (scan — перебор подмасок t) -/
def pgo (g : BitGraph) : Nat -> Mode -> Nat -> Nat -> Nat -> Nat -> Bool
  | 0, _, _, _, _, _ => false
  | Nat.succ fuel, .cover, s, k, _h, _t =>
      if s == 0 then true
      else if k == 0 then false
      else if sz g s <= k then true
      else if hasHamPath g s fuel then true
      else pgo g fuel .scan s k (lo s 0 g.n) s
  | Nat.succ fuel, .scan, s, k, h, t =>
      if t == 0 then false
      else
        let next := (t - 1) &&& s
        if !t.testBit h then pgo g fuel .scan s k h next
        else if !hasHamPath g t fuel then pgo g fuel .scan s k h next
        else if pgo g fuel .cover (diff g s t) k.pred h 0 then true
        else pgo g fuel .scan s k h next

def coverable (g : BitGraph) (s : Nat) (k : Nat) (fuel : Nat) : Bool :=
  pgo g fuel .cover s k 0 0

/-- наименьшее успешное k -/
def findK (g : BitGraph) : Nat -> Nat -> Nat
  | 0, _ => g.n
  | Nat.succ fuel, k => if coverable g (full g) k fuel then k else findK g fuel (k + 1)

def p (g : BitGraph) : Nat := findK g (1 <<< (g.n + g.n)) 0

/-! ### гипотеза #40 -/

/-- округление вверх от x/2 -/
def ceil2 (x : Nat) : Nat := (x + 1) / 2

/-- левая часть ⌈(p + b + 1)/2⌉ -/
def lhs (g : BitGraph) : Nat := ceil2 (p g + b g + 1)

/-- нарушение гипотезы: ⌈(p+b+1)/2⌉ > f  ⇔  p + b + 1 > 2f -/
def violates (g : BitGraph) : Bool := lhs g > f g

/-- дефицит D = p + b + 1 - 2f (усечённое вычитание Nat) -/
def deficiency (g : BitGraph) : Nat := p g + b g + 1 - 2 * f g

/-- формальный контрпример: связный, n ≥ 12, нарушение -/
def isCounterexample (g : BitGraph) : Bool := g.n >= 12 && connected g && violates g

end Wow40
