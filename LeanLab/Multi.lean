/-
  LeanLab/Multi.lean — вычислимое ядро инвариантов для мульти-охоты.

  Назначение: превращать находку work/multi_hunt.py в сертификат, который ядро
  Lean пересчитывает само (`decide` / `native_decide`) без опоры на
  C-библиотеку work/fast_invariants.so.

  Граф = `Wow40.BitGraph` — список битовых масок смежности. Все переборы идут
  рекурсией по ведущему аргументу `fuel : Nat` либо по структуре списка, поэтому
  определения тотальные (как `coveredWithin` в Wow40.lean).

  Охваченные инварианты и гипотезы (номера — FormalConjectures):
    deg/minDeg/maxDeg/secDeg/isRegular  — степени (WOWII #189, Sheehan)
    dist/ecc/rad/diam/evenCnt/evenMax   — расстояния (WOWII #133, #189)
    isIndep/alpha/omega/alphaOn/nalpha  — независимость, клики, l(G) (#133, Reed)
    hasC4                               — 4-цикл, не обязательно индуцированный (#133)
    isTreeOn/tree                       — наибольший индуцированный лес/дерево (#199)
    isPathOn/ipath                      — наибольший индуцированный путь (#133)
    kappa                               — вершинная связность (#199)
    ham                                 — гамильтонов путь (#189, #199)
    hc                                  — число гамильтоновых циклов с потолком (Sheehan)
    kColorable/chi                      — раскрашиваемость, хроматическое число (Reed)
    tau3/nu3                            — покрытие и упаковка треугольников (Tuza)
    burn                                — число сжигания (BurningNumberConjecture)
    cycDiv                              — цикл длины, кратной k (Dean, k = 5)
    totGraph/totalChromatic             — тотальная раскраска (Behzad–Vizing)
    Wow40.{f,b,p}                       — контроль: WOWII #40

  Для Behzad–Vizing годятся только малые графы: `totalChromatic` считает `chi`
  на `T(G)` с `n + m` элементами, поэтому `decide` практичен примерно до
  `n + m <= 12`.
-/

import LeanLab.Wow40

namespace Multi
open Wow40

/-! ### скан-хелперы -/

/-- максимум `f` на [0, i) -/
def scanMax (f : Nat -> Nat) : Nat -> Nat -> Nat
  | 0, best => best
  | Nat.succ j, best => scanMax f j (max best (f j))

/-- минимум `f` на [0, i) -/
def scanMin (f : Nat -> Nat) : Nat -> Nat -> Nat
  | 0, best => best
  | Nat.succ j, best => scanMin f j (min best (f j))

/-- сумма `f` на [0, i) -/
def scanSum (f : Nat -> Nat) : Nat -> Nat -> Nat
  | 0, acc => acc
  | Nat.succ j, acc => scanSum f j (acc + f j)

/-- конкатенация списков `f` на [0, i) -/
def scanCat (f : Nat -> List Nat) : Nat -> List Nat
  | 0 => []
  | Nat.succ j => scanCat f j ++ f j

/-- биты строго больше `s` (в пределах `full g`) -/
def above (g : BitGraph) (s : Nat) : Nat := full g ^^^ (((1 <<< (s + 1)) - 1) &&& full g)

/-- биты строго меньше `s` (в пределах `full g`) -/
def below (g : BitGraph) (s : Nat) : Nat := ((1 <<< s) - 1) &&& full g

/-! ### степени -/

def deg (g : BitGraph) (v : Nat) : Nat := cnt (nbr g v &&& full g) g.n

def maxDeg (g : BitGraph) : Nat := scanMax (fun v => if v < g.n then deg g v else 0) g.n 0

def minDeg (g : BitGraph) : Nat :=
  scanMin (fun v => if v < g.n then deg g v else g.n + 1) g.n (g.n + 1)

/-- число вершин со степенью ≤ m -/
def countDegLe (g : BitGraph) (m : Nat) : Nat :=
  scanSum (fun v => if v < g.n && deg g v <= m then 1 else 0) g.n 0

/-- σ(G): второй по возрастанию элемент последовательности степеней (с кратностью) -/
def secDeg (g : BitGraph) : Nat :=
  if g.n < 2 then 0
  else scanMin (fun m => if countDegLe g m >= 2 then m else g.n + 1) g.n (g.n + 1)

/-- все ли степени равны `d` -/
def isRegular (g : BitGraph) (d : Nat) : Bool :=
  g.n > 0 && scanSum (fun v => if v < g.n && deg g v == d then 1 else 0) g.n 0 == g.n

/-! ### расстояния -/

/-- BFS уровнями: состояние = (текущее расстояние, фронт, ещё не видимые) -/
def distAux (g : BitGraph) (v w : Nat) : Nat -> Nat -> Nat -> Nat -> Nat
  | 0, _, _, _ => g.n + 1
  | Nat.succ k, d, front, rest =>
      if front.testBit w then d
      else
        let nb := unbr g front g.n &&& rest
        if nb == 0 then g.n + 1
        else distAux g v w k (d + 1) nb (diff g rest nb)

/-- расстояние v → w; `g.n + 1`, если недостижимо -/
def dist (g : BitGraph) (v w : Nat) : Nat :=
  distAux g v w (g.n + 1) 0 (1 <<< v) (diff g (full g) (1 <<< v))

def ecc (g : BitGraph) (v : Nat) : Nat := scanMax (fun w => if w < g.n then dist g v w else 0) g.n 0

def rad (g : BitGraph) : Nat :=
  scanMin (fun v => if v < g.n then ecc g v else g.n + 1) g.n (g.n + 1)

def diam (g : BitGraph) : Nat := scanMax (fun v => if v < g.n then ecc g v else 0) g.n 0

/-- число вершин на чётном расстоянии от v (v считается: расстояние 0 чётно) -/
def evenCnt (g : BitGraph) (v : Nat) : Nat :=
  scanSum (fun w => if w < g.n && dist g v w % 2 == 0 then 1 else 0) g.n 0

def evenMax (g : BitGraph) : Nat := scanMax (fun v => if v < g.n then evenCnt g v else 0) g.n 0

/-! ### независимость, клики, C4 -/

/-- есть ли ребро внутри `s` -/
def hasEdgeIn (g : BitGraph) (s : Nat) : Nat -> Bool
  | 0 => false
  | Nat.succ j => if s.testBit j && (nbr g j &&& s) != 0 then true else hasEdgeIn g s j

def isIndep (g : BitGraph) (s : Nat) : Bool := !hasEdgeIn g s g.n

/-- все вершины `s` попарно смежны -/
def cliqueOk (g : BitGraph) (s : Nat) : Nat -> Bool
  | 0 => true
  | Nat.succ j =>
      if !s.testBit j then cliqueOk g s j
      else if nbr g j &&& s == diff g s (1 <<< j) then cliqueOk g s j else false

def isClique (g : BitGraph) (s : Nat) : Bool := s != 0 && cliqueOk g s g.n

/-- α(G[m]) по подмножествам маски m -/
def alphaOn (g : BitGraph) (m : Nat) : Nat :=
  scanMax (fun s => if (s &&& m) == s && isIndep g s then cnt s g.n else 0) (1 <<< g.n) 0

def alpha (g : BitGraph) : Nat := alphaOn g (full g)

/-- Кликовое число `ω(G)` -/
def omega (g : BitGraph) : Nat := scanMax (fun s => if isClique g s then cnt s g.n else 0) (1 <<< g.n) 0

/-- Число паросочетания `mu(G[s])`: перебор по младшей вершине (оставить или
сопоставить с соседом). -/
def muGo (g : BitGraph) : Nat -> Nat -> Nat
  | 0, _ => 0
  | Nat.succ _fuel, 0 => 0
  | Nat.succ fuel, s =>
    let v := lo s 0 g.n
    let rest := s ^^^ (1 <<< v)
    let cand := s &&& nbr g v &&& rest
    scanMax (fun u =>
      if u < g.n && cand.testBit u then 1 + muGo g fuel (rest ^^^ (1 <<< u)) else 0) g.n
      (muGo g fuel rest)

def mu (g : BitGraph) : Nat := muGo g (2 ^ g.n) (full g)

/-- Σ_v α(N(v)); l(G) = это число, делённое на n -/
def nalpha (g : BitGraph) : Nat :=
  scanSum (fun v => if v < g.n then alphaOn g (nbr g v &&& full g) else 0) g.n 0

/-- 4-цикл существует ⇔ найдётся пара вершин с ≥2 общими соседями -/
def hasC4 (g : BitGraph) : Bool :=
  scanMax (fun x =>
    if x < g.n &&
      scanMax (fun y => if y > x && y < g.n && cnt (nbr g x &&& nbr g y) g.n >= 2 then 1 else 0)
        g.n 0 == 1
    then 1
    else 0) g.n 0 == 1

/-! ### связность удалениями -/

/-- индуцированный подграф на `s` связен (пустой — нет, как в Mathlib `Connected`) -/
def connOn (g : BitGraph) (s : Nat) : Bool :=
  s != 0 && reach g s (lowBit g s) (lowBit g s) (g.n + 1) == s

/-- вершинная связность: минимум |S| с несвязным дополнением; полный граф — n − 1;
    n ≤ 1 — 0 -/
def kappa (g : BitGraph) : Nat :=
  if g.n <= 1 then 0
  else
    scanMin (fun s =>
      if (s &&& full g) == s && (sz g s == g.n - 1 || !connOn g (diff g (full g) s))
      then sz g s
      else g.n + 1) (1 <<< g.n) (g.n + 1)

/-! ### индуцированные деревья и пути -/

def isTreeOn (g : BitGraph) (s : Nat) : Bool := s != 0 && connOn g s && ecount g s + 1 == sz g s

def tree (g : BitGraph) : Nat := scanMax (fun s => if isTreeOn g s then sz g s else 0) (1 <<< g.n) 0

def maxDegIn (g : BitGraph) (s : Nat) : Nat :=
  scanMax (fun v => if s.testBit v then cnt (nbr g v &&& s) g.n else 0) g.n 0

/-- индуцированный подграф на `s` — путь -/
def isPathOn (g : BitGraph) (s : Nat) : Bool := s != 0 && isTreeOn g s && maxDegIn g s <= 2

def ipath (g : BitGraph) : Nat := scanMax (fun s => if isPathOn g s then sz g s else 0) (1 <<< g.n) 0

/-! ### гамильтоновы путь и цикл -/

/-- в G есть гамильтонов путь -/
def ham (g : BitGraph) : Bool := hasHamPath g (full g) (g.n * (1 <<< g.n) + 1)

/-- перебор гамильтоновых циклов через вершину 0 явным стеком; каждое циклическое
    реберное множество встречается дважды (оба направления), счёт глушится на `bound` -/
def hcRun (g : BitGraph) (bound : Nat) : Nat -> List Nat -> Nat -> Nat
  | 0, _, c => c
  | _, [], c => c
  | Nat.succ f, st :: rest, c =>
      if c >= bound then c
      else
        let cur := lofst g st
        let used := hifst g st
        if used == full g then
          hcRun g bound f rest (if (nbr g (lo cur 0 g.n)).testBit 0 then c + 1 else c)
        else
          hcRun g bound f (pushAll g (unbr g cur g.n &&& diff g (full g) used) used rest f) c

/-- число гамильтоновых циклов с точностью до переворота, не больше `cap` -/
def hc (g : BitGraph) (cap : Nat) : Nat :=
  if g.n < 3 then 0
  else hcRun g (2 * cap + 2) (g.n * (1 <<< g.n) + 2) [pack g 1 1] 0 / 2

/-! ### раскраски -/

/-- покрытие `s` не больше чем `k` блоками из `ok` (режим `.cover` / перебор `.scan`) -/
def covGo (g : BitGraph) (ok : Nat -> Bool) : Nat -> Mode -> Nat -> Nat -> Nat -> Nat -> Bool
  | 0, _, _, _, _, _ => false
  | Nat.succ fuel, .cover, s, k, _h, _t =>
      if s == 0 then true
      else if k == 0 then false
      else if sz g s <= k then true
      else if ok s then true
      else covGo g ok fuel .scan s k (lo s 0 g.n) s
  | Nat.succ fuel, .scan, s, k, h, t =>
      if t == 0 then false
      else
        let next := (t - 1) &&& s
        if !t.testBit h then covGo g ok fuel .scan s k h next
        else if !ok t then covGo g ok fuel .scan s k h next
        else if covGo g ok fuel .cover (diff g s t) k.pred h 0 then true
        else covGo g ok fuel .scan s k h next

def coverBy (g : BitGraph) (ok : Nat -> Bool) (s : Nat) (k : Nat) (fuel : Nat) : Bool :=
  covGo g ok fuel .cover s k 0 0

def findKc (g : BitGraph) (ok : Nat -> Bool) : Nat -> Nat -> Nat
  | 0, _ => g.n
  | Nat.succ fuel, k => if coverBy g ok (full g) k (1 <<< (g.n + g.n)) then k else findKc g ok fuel (k + 1)

/-- вершины раскрашиваются `k` цветами -/
def kColorable (g : BitGraph) (k : Nat) : Bool :=
  g.n == 0 || coverBy g (fun s => isIndep g s) (full g) k (1 <<< (g.n + g.n))

def chi (g : BitGraph) : Nat :=
  if g.n == 0 then 0 else findKc g (fun s => isIndep g s) (g.n + 1) 0

/-! ### треугольники: покрытие и упаковка (Tuza) -/

/-- индекс пары (u,v), u < v, в нумерации всех пар -/
def eidx (g : BitGraph) (u v : Nat) : Nat :=
  scanSum (fun x => if x < u then g.n - x - 1 else 0) u 0 + (v - u - 1)

/-- маска трёх рёбер треугольника `t` (маска из трёх вершин) -/
def triEdges (g : BitGraph) (t : Nat) : Nat :=
  let a := lo t 0 g.n
  let r1 := t ^^^ (1 <<< a)
  let b := lo r1 (a + 1) g.n
  let r2 := r1 ^^^ (1 <<< b)
  let c := lo r2 (b + 1) g.n
  ((1 <<< eidx g a b) ||| (1 <<< eidx g a c) ||| (1 <<< eidx g b c))

/-- треугольники с верхним концом ровно `c` и меньшими `a < b < c` -/
def triPair (g : BitGraph) (b c : Nat) : Nat -> List Nat
  | 0 => []
  | Nat.succ j =>
      let a := j
      if (nbr g b).testBit a && (nbr g c).testBit a then
        ((1 <<< a) ||| (1 <<< b) ||| (1 <<< c)) :: triPair g b c j
      else triPair g b c j

def triAt (g : BitGraph) (c : Nat) : Nat -> List Nat
  | 0 => []
  | Nat.succ j =>
      let b := j
      if (nbr g c).testBit b then triPair g b c b ++ triAt g c j else triAt g c j

/-- список всех треугольников -/
def triangles (g : BitGraph) : List Nat :=
  scanCat (fun c => if c < g.n then triAt g c c else []) g.n

/-! ### тотальный граф и тотальная раскраска (Behzad–Vizing)

Элементы `T(G)`: вершины `0 .. g.n - 1`, затем рёбра с индексами из `eidx`.
Два элемента конфликтуют, если вершины смежны, рёбра пересекаются, или вершина
инцидентна ребру. Отсюда `totalChromatic = chi ∘ totGraph`: перебор кликается
не на новом месте, а через уже проверенный `chi`. -/

/-- число рёбер `G[x]` с концом строго больше `x` -/
def degAbove (g : BitGraph) (x : Nat) : Nat := cnt (above g x &&& nbr g x) g.n

/-- ранг ребра `uv` (u < v) в компактной нумерации реальных рёбер -/
def edgeRank (g : BitGraph) (u v : Nat) : Nat :=
  scanSum (fun x => if x < u then degAbove g x else 0) u 0
    + cnt ((above g u) &&& (nbr g u) &&& ((1 <<< v) - 1)) g.n

/-- концы ребра с индексом `e` маской вершин; `0`, если такого ребра нет -/
def edgeEnds (g : BitGraph) (e : Nat) : Nat :=
  scanSum (fun u =>
    scanSum (fun v =>
      if u < g.n && v < g.n && v > u && (nbr g u).testBit v && edgeRank g u v == e
      then (1 <<< u) ||| (1 <<< v)
      else 0)
      g.n 0)
    g.n 0

/-- |V| + |E| -/
def totSize (g : BitGraph) : Nat := g.n + ecount g (full g)

/-- конфликт элементов тотального графа -/
def totAdj (g : BitGraph) (a b : Nat) : Bool :=
  if a == b then false
  else if a < g.n && b < g.n then (nbr g a).testBit b
  else if a < g.n then (edgeEnds g (b - g.n)).testBit a
  else if b < g.n then (edgeEnds g (a - g.n)).testBit b
  else ((edgeEnds g (a - g.n)) &&& (edgeEnds g (b - g.n))) > 0

/-- сосед элемента `a` в `T(G)` -/
def totNbr (g : BitGraph) (a : Nat) : Nat :=
  scanSum (fun b => if b < totSize g && totAdj g a b then 1 <<< b else 0) (totSize g) 0

/-- `T(G)` как `BitGraph` -/
def totGraph (g : BitGraph) : BitGraph :=
  { n := totSize g, adj := scanCat (fun a => [totNbr g a]) (totSize g) }

/-- χ″(G) -/
def totalChromatic (g : BitGraph) : Nat := chi (totGraph g)

/-- первый непокрытый треугольник (0 — если покрыты все) -/
def firstOpen (g : BitGraph) (chosen : Nat) : List Nat -> Nat
  | [] => 0
  | t :: rest => if triEdges g t &&& chosen == 0 then t else firstOpen g chosen rest

/-- τ₃: минимум рёбер, встречающих каждый треугольник -/
def tau3Go (g : BitGraph) (ts : List Nat) : Nat -> Nat -> Nat -> Nat -> Nat
  | 0, _chosen, _depth, best => best
  | Nat.succ f, chosen, depth, best =>
      if depth >= best then best
      else
        match firstOpen g chosen ts with
        | 0 => depth
        | t =>
            let a := lo t 0 g.n
            let r1 := t ^^^ (1 <<< a)
            let b := lo r1 (a + 1) g.n
            let r2 := r1 ^^^ (1 <<< b)
            let c := lo r2 (b + 1) g.n
            let x := tau3Go g ts f (chosen ||| (1 <<< eidx g a b)) (depth + 1) best
            let y := tau3Go g ts f (chosen ||| (1 <<< eidx g a c)) (depth + 1) x
            tau3Go g ts f (chosen ||| (1 <<< eidx g b c)) (depth + 1) y

def tau3 (g : BitGraph) : Nat :=
  let ts := triangles g
  if ts.isEmpty then 0 else tau3Go g ts (g.n * g.n + 2) 0 0 (ecount g (full g) + 1)

/-- ν₃: максимум попарно рёберно-непересекающихся треугольников -/
def nu3Go (g : BitGraph) (m : Nat) : List Nat -> Nat -> Nat -> Nat -> Nat
  | [], _, c, best => max c best
  | t :: rest, used, c, best =>
      let room := (m - cnt used (g.n * g.n)) / 3
      if c + room <= best then best
      else
        let e := triEdges g t
        let take := if e &&& used == 0 then nu3Go g m rest (used ||| e) (c + 1) best else best
        nu3Go g m rest used c (max take best)

def nu3 (g : BitGraph) : Nat := nu3Go g (ecount g (full g)) (triangles g) 0 0 0

/-! ### число сжигания -/

/-- рост шара шагом по шагу: b ← b ∪ N(b) -/
def ballGo (g : BitGraph) (v : Nat) : Nat -> Nat -> Nat
  | 0, b => b
  | Nat.succ k, b => ballGo g v k (b ||| (unbr g b g.n &&& full g))

/-- шар радиуса `r` вокруг v -/
def ball (g : BitGraph) (v : Nat) (r : Nat) : Nat := ballGo g v r (1 <<< v)

/-- расстановка центров: `i` — номер центра (радиус `k-1-i`), `unc` — ещё не
    покрытые вершины, `v` — текущий кандидат. Число оставшихся центров ограничено
    явно, иначе `r.pred = 0` превращал бы подбор в бесконечный сбор одиночек -/
def bstep (g : BitGraph) (k : Nat) : Nat -> Nat -> Nat -> Nat -> Bool
  | 0, _, _, _ => false
  | Nat.succ f, i, unc, v =>
      if unc == 0 then true
      else if i >= k then false
      else if sz g unc <= k - i then true
      else if v >= g.n then false
      else if !((if k - 1 - i == 0 then unc else full g).testBit v) then
        bstep g k f i unc (v + 1)
      else if bstep g k f (i + 1) (diff g unc (ball g v (k - 1 - i))) 0 then true
      else bstep g k f i unc (v + 1)

def burnable (g : BitGraph) (k : Nat) : Bool :=
  k > 0 && bstep g k (1 <<< (g.n + g.n)) 0 (full g) 0

def findBurn (g : BitGraph) : Nat -> Nat -> Nat
  | 0, _ => g.n
  | Nat.succ f, k => if burnable g k then k else findBurn g f (k + 1)

/-- b(G) — число сжигания (0 на пустом графе) -/
def burn (g : BitGraph) : Nat := if g.n == 0 then 0 else findBurn g (g.n + 1) 0

/-- ⌈√n⌉ -/
def ceilSqrt (n : Nat) : Nat :=
  if n == 0 then 0 else scanMin (fun k => if k > 0 && k * k >= n then k else n + 1) (n + 1) (n + 1)

/-! ### цикл длины, кратной k (Dean) -/

/-- путь от s через mask до cur; замыкание на s даёт цикл длины |mask| -/
def cycGo (g : BitGraph) (s k : Nat) : Nat -> Nat -> Nat -> Nat -> Bool
  | 0, _, _, _ => false
  | Nat.succ f, cur, mask, v =>
      let len := cnt mask g.n
      if len >= 3 && len % k == 0 && (nbr g cur).testBit s then true
      else if v >= g.n then false
      else if !((nbr g cur).testBit v) || !((above g s).testBit v) || mask.testBit v then
        cycGo g s k f cur mask (v + 1)
      else if cycGo g s k f v (mask ||| (1 <<< v)) 0 then true
      else cycGo g s k f cur mask (v + 1)

/-- есть ли цикл длины, кратной k -/
def cycDiv (g : BitGraph) (k : Nat) : Bool :=
  k > 0 && scanMax (fun s => if cycGo g s k (1 <<< (g.n + g.n)) s (1 <<< s) 0 then 1 else 0) g.n 0 == 1

/-! ### дефициты гипотез: 0 = граф не опровергает, >0 = нарушение -/

/-- WOWII #133: rad + l(G)^cC4 ≤ path(G);_dom_ на n, чтобы остаться в ℕ -/
def lhs133 (g : BitGraph) : Nat := g.n * rad g + if hasC4 g then g.n else nalpha g

def rhs133 (g : BitGraph) : Nat := g.n * ipath g

def deficiency133 (g : BitGraph) : Nat := lhs133 g - rhs133 g

def violates133 (g : BitGraph) : Bool := connected g && deficiency133 g > 0

/-- WOWII #189: evenMax ≤ 1 + σ(G) ⇒ гамильтонов путь -/
def antecedent189 (g : BitGraph) : Bool := evenMax g ≤ 1 + secDeg g

def violates189 (g : BitGraph) : Bool := connected g && antecedent189 g && !ham g

def deficiency189 (g : BitGraph) : Nat :=
  if violates189 g then 1 + (1 + secDeg g - evenMax g) else 0

/-- WOWII #199: tree(G) − 2 ≤ κ(G) ⇒ гамильтонов путь -/
def antecedent199 (g : BitGraph) : Bool := tree g ≤ kappa g + 2

def violates199 (g : BitGraph) : Bool := connected g && antecedent199 g && !ham g

def deficiency199 (g : BitGraph) : Nat :=
  if violates199 g then 1 + (kappa g + 2 - tree g) else 0

/-- Reed для конечных графов: 2χ ≤ ω + Δ + 2 -/
def deficiencyReed (g : BitGraph) : Nat := 2 * chi g - (omega g + maxDeg g + 2)

def violatesReed (g : BitGraph) : Bool := deficiencyReed g > 0

/-- Tuza: τ₃ ≤ 2ν₃ -/
def deficiencyTuza (g : BitGraph) : Nat := tau3 g - 2 * nu3 g

def violatesTuza (g : BitGraph) : Bool := deficiencyTuza g > 0

/-- Burning number: b(G) ≤ ⌈√n⌉ для связного G -/
def deficiencyBurn (g : BitGraph) : Nat := burn g - ceilSqrt g.n

def violatesBurn (g : BitGraph) : Bool := connected g && deficiencyBurn g > 0

/-- Dean, вариант k = 5: δ ≥ 5 ⇒ есть цикл длины, кратной 5 -/
def violatesDean5 (g : BitGraph) : Bool := minDeg g ≥ 5 && !cycDiv g 5

def deficiencyDean5 (g : BitGraph) : Nat := if violatesDean5 g then 1 + (minDeg g - 5) else 0

/-- Sheehan: 4-регулярный граф не может иметь ровно один гамильтонов цикл -/
def violatesSheehan (g : BitGraph) : Bool := connected g && isRegular g 4 && g.n ≥ 5 && hc g 2 == 1

/-- Behzad–Vizing: χ″(G) ≤ Δ(G) + 2 -/
def deficiencyTotal (g : BitGraph) : Nat := totalChromatic g - (maxDeg g + 2)

def violatesTotal (g : BitGraph) : Bool := connected g && deficiencyTotal g > 0

/-- WOWII #40 (контроль предыдущей кампании): ⌈(p + b + 1)/2⌉ ≤ f -/
def deficiency40 (g : BitGraph) : Nat := Wow40.deficiency g

def violates40 (g : BitGraph) : Bool := connected g && Wow40.violates g

/-! ### v6: паросочетания, доминирование, zero forcing, насыщенность -/

/-- `s` — доминирующее множество: каждая вершина лежит в `s` или смежна `s` -/
def domSet (g : BitGraph) (s : Nat) : Bool := (unbr g s g.n ||| s) &&& full g == full g

/-- `s` — тотально доминирующее множество: каждая вершина смежна `s` -/
def tdomSet (g : BitGraph) (s : Nat) : Bool := (unbr g s g.n) &&& full g == full g

/-- γ(G) -/
def dom (g : BitGraph) : Nat :=
  scanMin (fun s => if domSet g s then cnt s g.n else g.n + 1) (1 <<< g.n) (g.n + 1)

/-- γ_t(G) -/
def tdom (g : BitGraph) : Nat :=
  scanMin (fun s => if tdomSet g s then cnt s g.n else g.n + 1) (1 <<< g.n) (g.n + 1)

/-- i(G) — минимум независимого доминирующего множества -/
def iidom (g : BitGraph) : Nat :=
  scanMin (fun s => if domSet g s && isIndep g s then cnt s g.n else g.n + 1) (1 <<< g.n) (g.n + 1)

/-- один проход color-change по вершинам 0..v-1; `b` — множество чёрных -/
def zfPass (g : BitGraph) : Nat -> Nat -> Nat
  | 0, b => b
  | Nat.succ v, b =>
      let prev := zfPass g v b
      let w := nbr g v &&& (full g ^^^ prev)
      if v < g.n && prev.testBit v && cnt w g.n == 1 then prev ||| lowBit g w else prev

/-- замыкание zero forcing от `s` (fuel по числу проходов) -/
def zfClose (g : BitGraph) : Nat -> Nat -> Nat
  | 0, b => b
  | Nat.succ k, b =>
      let t := zfPass g g.n b
      if t == b then b else zfClose g k t

/-- `s` — множествo форсинга -/
def isZFSet (g : BitGraph) (s : Nat) : Bool := zfClose g (1 <<< g.n) s == full g

/-- Z(G) — число zero forcing -/
def zf (g : BitGraph) : Nat :=
  scanMin (fun s => if isZFSet g s then cnt s g.n else g.n + 1) (1 <<< g.n) (g.n + 1)

/-- на `s` есть совершенное паросочетание (перебор по младшей вершине) -/
def hasPM (g : BitGraph) : Nat -> Nat -> Bool
  | 0, _ => false
  | Nat.succ fuel, s =>
      if s == 0 then true
      else
        let v := lo s 0 g.n
        let rest := s ^^^ (1 <<< v)
        let cand := rest &&& nbr g v
        scanMax (fun u =>
          if u < g.n && cand.testBit u && hasPM g fuel (rest ^^^ (1 <<< u)) then 1 else 0) g.n 0 == 1

/-- μ*(G) — размер наименьшего максимального паросочетания.
    Паросочетание максимально ⇔ множество непокрытых вершин независимо, поэтому
    μ*(G) = min |V∖U|/2 по независимым U, на дополнении которых есть совершенное
    паросочетание. -/
def sat (g : BitGraph) : Nat :=
  scanMin (fun u =>
    if isIndep g u && hasPM g (2 ^ g.n) (full g ^^^ u)
    then cnt (full g ^^^ u) g.n / 2
    else g.n + 1) (1 <<< g.n) (g.n + 1)

/-- число вершин со степенью ровно `d` -/
def countDegEq (g : BitGraph) (d : Nat) : Nat :=
  scanSum (fun v => if v < g.n && deg g v == d then 1 else 0) g.n 0

/-! ### жёсткость (toughness) -/

/-- пара (num, den) как num * 64 + den; den = 0 означает ∞ -/
def tpair (num den : Nat) : Nat := num * 64 + den
def tnum (v : Nat) : Nat := v / 64
def tden (v : Nat) : Nat := v % 64

/-- τ(G) = min |S| / c(G−S) по всем S с c(G−S) ≥ 2 (для полных графов — ∞) -/
def toughScan (g : BitGraph) : Nat -> Nat -> Nat
  | 0, best => best
  | Nat.succ s, best =>
      let q := ncomp g (full g ^^^ s) g.n
      let a := cnt s g.n
      let next :=
        if q >= 2 && (tden best == 0 || a * tden best <= tnum best * q) then tpair a q else best
      toughScan g s next

/-- нормализация дроби: C-библиотека возвращает сокращённое τ -/
def toughVal (g : BitGraph) : Nat :=
  let v := toughScan g (1 <<< g.n) (tpair 0 0)
  let nu := tnum v
  let de := tden v
  if de == 0 then v
  else
    let c := Nat.gcd nu de
    if c == 0 then v else tpair (nu / c) (de / c)
def toughNum (g : BitGraph) : Nat := tnum (toughVal g)
def toughDen (g : BitGraph) : Nat := tden (toughVal g)

/-- `IsTough G (num/den)`: ∀ S, 1 < c(G−S) → (num/den) · c ≤ |S| -/
def isToughR (g : BitGraph) (num den : Nat) : Bool :=
  scanMax (fun s =>
    let q := ncomp g (full g ^^^ s) g.n
    if q >= 2 && num * q > den * cnt s g.n then 1 else 0) (1 <<< g.n) 0 == 0

/-- граф без ребра (u,v) -/
def delEdge (g : BitGraph) (u v : Nat) : BitGraph :=
  { n := g.n,
    adj := List.ofFn fun i : Fin g.n =>
      if i.val == u then g.adj.getD i.val 0 ^^^ (1 <<< v)
      else if i.val == v then g.adj.getD i.val 0 ^^^ (1 <<< u)
      else g.adj.getD i.val 0 }

/-- `HasToughness G (num/den)` ⇔ τ(G) = num/den -/
def toughEq (g : BitGraph) (num den : Nat) : Bool :=
  (den == 0 && toughDen g == 0) ||
  (den > 0 && toughDen g > 0 && toughNum g * den == num * toughDen g)

/-- обход упорядоченных пар вершин: ∀ рёбра e, ¬IsTough (G∖e) num/den -/
def minToughGo (g : BitGraph) (num den : Nat) : Nat -> Bool
  | 0 => true
  | Nat.succ idx =>
      let u := idx / g.n
      let v := idx % g.n
      if !((nbr g u).testBit v) then minToughGo g num den idx
      else if isToughR (delEdge g u v) num den then false
      else minToughGo g num den idx

/-- `IsMinimallyTough G (num/den)` -/
def minimallyTough (g : BitGraph) (num den : Nat) : Bool :=
  g.n > 0 && toughEq g num den && minToughGo g num den (g.n * g.n)

/-! ### декартово произведение (для Vizing) -/

/-- соседство вершины (i, j) в G □ H при индексации i * h.n + j -/
def cartNbr (g h : BitGraph) (i j : Nat) : Nat :=
  ((nbr h j &&& full h) <<< (i * h.n)) |||
  scanSum (fun x =>
    if x < g.n && (nbr g i).testBit x then 1 <<< (x * h.n + j) else 0) g.n 0

/-- G □ H (пустой, если один из множителей пуст) -/
def cartesian (g h : BitGraph) : BitGraph :=
  { n := g.n * h.n,
    adj := List.ofFn fun v : Fin (g.n * h.n) =>
      cartNbr g h (v.val / h.n) (v.val % h.n) }

/-! ### новые гипотезы v6 -/

/-- WOWII #84: связный, minDeg ≥ 1 ⇒ 2·rad ≤ minDeg·tree -/
def deficiency84 (g : BitGraph) : Nat := 2 * rad g - minDeg g * tree g

def violates84 (g : BitGraph) : Bool :=
  connected g && minDeg g >= 1 && deficiency84 g > 0

/-- TxGraffiti 3: r-регулярный (r ≥ 1) ⇒ i(G) ≤ μ*(G) -/
def deficiencyTxg3 (g : BitGraph) : Nat := iidom g - sat g

def violatesTxg3 (g : BitGraph) : Bool :=
  connected g && minDeg g >= 1 && isRegular g (minDeg g) && deficiencyTxg3 g > 0

/-- Kriesell: минимально 1-жёсткий граф имеет вершину степени 2 -/
def violatesKriesell (g : BitGraph) : Bool :=
  connected g && minimallyTough g 1 1 && countDegEq g 2 == 0

def deficiencyKriesell (g : BitGraph) : Nat := if violatesKriesell g then minDeg g + 1 else 0

/-- Vizing: γ(G) · γ(H) ≤ γ(G □ H) -/
def deficiencyVizing (g h : BitGraph) : Nat := dom g * dom h - dom (cartesian g h)

def violatesVizing (g h : BitGraph) : Bool := deficiencyVizing g h > 0

/-- Контрольный предикат для selftest: заведомо ложное утверждение
`|E(G)| ≤ |V(G)|`. Через него проверяется сквозной путь
«нарушение → JSON → сертификат Lean». -/
def violatesToy (g : BitGraph) : Bool := ecount g (full g) > g.n

/-- индекс нарушения по номеру гипотезы -/
def violatesN (k : Nat) (g : BitGraph) : Bool :=
  match k with
  | 0 => violates40 g
  | 133 => violates133 g
  | 189 => violates189 g
  | 199 => violates199 g
  | 201 => violatesReed g
  | 202 => violatesTuza g
  | 203 => violatesBurn g
  | 204 => violatesDean5 g
  | 205 => violatesSheehan g
  | 206 => violatesTotal g
  | 84 => violates84 g
  | 208 => violatesKriesell g
  | 210 => violatesTxg3 g
  | _ => false

end Multi
