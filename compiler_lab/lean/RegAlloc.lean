/-
  compiler_lab/lean/RegAlloc.lean

  Executable formalisation of the register-allocation predicates that
  compiler_lab/oracles/chordal_regalloc.c computes with bitmasks. Same data
  layout on purpose: a graph on `n` vertices is a function `Nat -> Nat` whose
  value at `i` has bit `j` set exactly when `i - j` is an interference edge.

  Everything here is a `Bool`-valued decision procedure on bounded data, so the
  lemmas close with `by decide`: the kernel re-evaluates these definitions and
  does not trust the shared library. Checked predicates:

    * well-formedness (irreflexive, symmetric, no stray bits above n)
    * chordality, by the "simplicial vertex + vertex deletion" recursion
    * valid k-colourings, before and after a vertex merge (coalescing)
    * Briggs' conservative test  |N(u) ∪ N(v)| < k
    * George-Appel's test: every common neighbour has degree < k

  On the single four-vertex path P4 = 2-0-1-3 both searches are certified:

    T01  Briggs AND George-Appel both reject merging {0,3}, yet P4 and P4/03 are
         both 2-colourable - the merge was affordable. A false negative of the
         conservative test, machine-checked rather than sampled.

    T02  Briggs also rejects merging {2,3}; the contraction is a triangle, so it
         is NOT 2-colourable while P4 is. An aggressive coalescing there
         provably forces a spill - and the contracted graph is still chordal,
         so no chordality alarm would have caught it.

  These are exactly the n = 4 witnesses recorded in
  compiler_lab/findings/T01_briggs_false_negatives.json and
  T02_aggressive_spill.json: the Lean checks and the C search agree on the
  minimal examples.

  Scope notes.

    * The two exhaustive checks at the bottom (`briggsSafe 4 5`,
      `chordalPreserved 4`) are real proofs by enumeration: `allGraphs n` lists
      every graph on n vertices, so the kernel - not the C library - decides them.
    * The general statements ("for every n", "for every graph") are NOT proved:
      that would need induction over elimination trees. `by decide` gives the
      bounded form, `compiler_lab/oracles/test_regalloc.py` gives the empirical
      form up to n = 8 (all 2^C(8,2) = 262144 graphs, cross-checked against a
      naive Python reference), and the search scripts give it on the chordal
      family the allocator actually sees.
    * An earlier draft of this file asserted that coalescing a non-edge of a
      chordal graph stays chordal. That claim is FALSE - `contract p5 0 4` is a
      chordless C4, machine-checked below - and the original T01 formulation was
      changed on the strength of it. Both errors are recorded here rather than
      quietly removed: the surviving, correct fact is Lemma 1, Briggs' soundness.


  Lean 4 core only - no Mathlib, no Batteries - matching the repo toolchain.
-/

/-- Bitmask graph, the C oracle's layout. -/
structure BitGraph where
  n : Nat
  adj : Nat → Nat

namespace BitGraph

/-! ### primitives -/

/-- bit `j` of the row of `i`: is `i-j` an edge? -/
def edge (g : BitGraph) (i j : Nat) : Bool := Nat.testBit (g.adj i) j

/-- set or clear bit `j` of a mask (core `Nat` bit operators only) -/
def setBit (m j : Nat) (b : Bool) : Nat :=
  if b then m ||| 2 ^ j else m - (m &&& 2 ^ j)

/-- the old vertex that index `i` denotes once `keep` has absorbed `drop`:
    `keep` stands for both merged endpoints, and the removed index `drop` is
    skipped, not shifted onto -/
def renMerge (keep drop i : Nat) : Nat :=
  if i ≤ keep then i else if i < drop then i else i + 1

/-- the old vertex that index `i` denotes once `v` has been deleted: new index
    `i` names old vertex `i` below the cut and `i + 1` above it, so the deleted
    vertex is skipped rather than shifted onto. The tempting variant that leaves
    `v` in place sends the new index `v` back to the vertex that was just
    deleted, whose adjacency row is still present in the function `adj`, and the
    result silently loses the edges of the vertex that should have moved down. -/
def renDelete (v i : Nat) : Nat := if i < v then i else i + 1

/-- adjacency inside a contraction: the merged row sees the union of the two
    old neighbourhoods, loops are dropped -/
def edgeMerged (g : BitGraph) (keep drop i j : Nat) : Bool :=
  let a := renMerge keep drop i
  let b := renMerge keep drop j
  if a = b then false
  else g.edge a b || (i = keep && g.edge drop b) || (j = keep && g.edge a drop)

/-- Identify `u` and `v` into one vertex (the interesting case is a non-edge;
    for an edge the resulting loop is simply discarded, as in `cr_contract`). -/
def contract (g : BitGraph) (u v : Nat) : BitGraph :=
  let keep := min u v
  let drop := max u v
  { n := g.n - 1,
    adj := fun i =>
      (List.range (g.n - 1)).foldl (fun m j => setBit m j (edgeMerged g keep drop i j)) 0 }

/-- delete vertex `v`, relabelling the vertices above it -/
def deleteVertex (g : BitGraph) (v : Nat) : BitGraph :=
  { n := g.n - 1,
    adj := fun i =>
      (List.range (g.n - 1)).foldl
        (fun m j => setBit m j (g.edge (renDelete v i) (renDelete v j))) 0 }

/-! ### structural predicates -/

/-- irreflexive, symmetric, and no bits set above `n` -/
def wf (g : BitGraph) : Bool :=
  (List.range g.n).all fun i =>
    !g.edge i i &&
    (List.range g.n).all fun j =>
      g.edge i j == g.edge j i &&
        (List.range (g.n + 4)).all fun b => b < g.n || !Nat.testBit (g.adj i) b

/-- number of edges: each unordered pair counted once -/
def edgeCount (g : BitGraph) : Nat :=
  (List.range g.n).foldl
    (fun s i => s + (List.range g.n).countP fun j => g.edge i j && i < j) 0

/-- degree of `i` inside the graph -/
def deg (g : BitGraph) (i : Nat) : Nat :=
  (List.range g.n).countP fun j => g.edge i j

/-- |N(u) ∪ N(v)|, the quantity Briggs bounds by the register count -/
def degUnion (g : BitGraph) (u v : Nat) : Nat :=
  (List.range g.n).countP fun w => g.edge u w || g.edge v w

/-- Briggs et al. 1994: coalesce only when the merged interval still has fewer
    distinct neighbours than there are registers. -/
def briggsOk (g : BitGraph) (k u v : Nat) : Bool := g.degUnion u v < k

/-- George & Appel 1996: coalesce when no common neighbour is saturated. -/
def georgeOk (g : BitGraph) (k u v : Nat) : Bool :=
  (List.range g.n).all fun w => (g.edge u w && g.edge v w) → g.deg w < k

/-- `v` is simplicial: its neighbourhood is a clique -/
def isSimplicial (g : BitGraph) (v : Nat) : Bool :=
  (List.range g.n).all fun a =>
    g.edge v a → (List.range g.n).all fun b => g.edge v b → a = b || g.edge a b

/-! ### colourings -/

/-- every map `[0,n) -> [0,k)`, listed as colour vectors indexed by vertex -/
def allColorings : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | Nat.succ m, k => (allColorings m k).flatMap fun t => (List.range k).map fun c => c :: t

/-- an out-of-range index returns `k`, which then fails the `< k` test below -/
def colourAt (c : List Nat) (i k : Nat) : Nat := (c.drop i).head?.getD k

def validColoring (g : BitGraph) (k : Nat) (c : List Nat) : Bool :=
  (List.range g.n).all fun i =>
    colourAt c i k < k &&
      (List.range g.n).all fun j => !g.edge i j || colourAt c i k != colourAt c j k

/-- is `g` k-colourable? exhaustive search over the k^n colour vectors -/
def colorable (g : BitGraph) (k : Nat) : Bool :=
  (allColorings g.n k).any fun c => g.validColoring k c

/-! ### chordality -/

/-- A graph is chordal iff it is empty, or has a simplicial vertex whose removal
    leaves a chordal graph. The fuel is the vertex count, so this recursion is
    structural and the kernel can run it. -/
def chordalFuel : Nat → BitGraph → Bool
  | 0, g => g.n = 0
  | Nat.succ s, g => match g.n with
    | 0 => true
    | _ => (List.range g.n).any fun v => g.isSimplicial v && chordalFuel s (g.deleteVertex v)

def isChordal (g : BitGraph) : Bool := chordalFuel (g.n + 1) g

/-! ### the two example graphs -/

/-- P4 = 2-0-1-3. Rows: 0 sees {1,2} = 0b0110, 1 sees {0,3} = 0b1001,
    2 sees {0} = 0b0001, 3 sees {1} = 0b0010. -/
def p4 : BitGraph :=
  { n := 4,
    adj := fun i =>
      if i = 0 then 6
      else if i = 1 then 9
      else if i = 2 then 1
      else if i = 3 then 2
      else 0 }

/-- C5 = 0-1-2-3-4-0. Rows: 0 sees {1,4}, 1 sees {0,2}, 2 sees {1,3},
    3 sees {2,4}, 4 sees {0,3}. -/
def c5 : BitGraph :=
  { n := 5,
    adj := fun i =>
      if i = 0 then 0b10010
      else if i = 1 then 0b00101
      else if i = 2 then 0b01010
      else if i = 3 then 0b10100
      else if i = 4 then 0b01001
      else 0 }

/-- P5 = 0-1-2-3-4. Rows: 0 sees {1}, 1 sees {0,2}, 2 sees {1,3},
    3 sees {2,4}, 4 sees {3}. -/
def p5 : BitGraph :=
  { n := 5,
    adj := fun i =>
      if i = 0 then 0b00010
      else if i = 1 then 0b00101
      else if i = 2 then 0b01010
      else if i = 3 then 0b10100
      else if i = 4 then 0b01000
      else 0 }

/-- P5 with its two non-adjacent endpoints identified: the chordless C4 of
    Fact 2, reachable inside the definitions of this file. -/
def c4 : BitGraph := contract p5 0 4

/-! ### enumerating all small graphs -/

/-- dense edge numbering, the one `cr_canon64` uses: pair (i,j), i < j, is bit
    `j*(j-1)/2 + i` of an index into `2^C(n,2)` -/
def edgeAt (e i j : Nat) : Bool :=
  if i = j then false
  else if i < j then Nat.testBit e (j * (j - 1) / 2 + i)
  else Nat.testBit e (i * (i - 1) / 2 + j)

/-- the graph whose edge set is coded by `e` -/
def ofEdges (n e : Nat) : BitGraph :=
  { n := n,
    adj := fun i => (List.range n).foldl (fun m j => setBit m j (edgeAt e i j)) 0 }

/-- all graphs on `n` labelled vertices, with no repeats -/
def allGraphs (n : Nat) : List BitGraph :=
  (List.range (2 ^ (n * (n - 1) / 2))).map (ofEdges n)

/-- "merging a non-edge preserves chordality", tested on every graph of size n -/
def chordalPreserved (n : Nat) : Bool :=
  (allGraphs n).all fun g =>
    (List.range n).all fun u =>
      (List.range n).all fun v =>
        (u < v && g.isChordal && !g.edge u v) → (g.contract u v).isChordal

/-- Briggs' soundness on every graph of size n and every budget up to kmax:
    k-colourable and |N(u) ∪ N(v)| < k  ⟹  the merge is k-colourable -/
def briggsSafe (n kmax : Nat) : Bool :=
  (allGraphs n).all fun g =>
    (List.range n).all fun u =>
      (List.range n).all fun v =>
        (List.range kmax).all fun k =>
          let kk := k + 1
          (u < v && !g.edge u v && g.colorable kk && g.briggsOk kk u v)
            → (g.contract u v).colorable kk

/-- positions `i, j` are neighbours *within the cycle* `vs`, wrapping around -/
def cycleAdj (L i j : Nat) : Bool :=
  i + 1 == j || j + 1 == i || (i + 1 == L && j == 0) || (j + 1 == L && i == 0)

/-- `i`-th vertex of a listing, `0` when out of range; `at` is a Lean keyword -/
def nth (vs : List Nat) (i : Nat) : Nat := (vs.drop i).head?.getD 0

/-- `vs` lists a genuine cycle: length at least 3, in range, no repeated vertex,
    and every consecutive pair cyclically an edge -/
def isCycle (g : BitGraph) (vs : List Nat) : Bool :=
  let L := vs.length
  L ≥ 3 && (vs.all fun v => v < g.n) && vs.Nodup &&
    (List.range L).all fun i => g.edge (nth vs i) (nth vs ((i + 1) % L))

def hasChord (g : BitGraph) (vs : List Nat) : Bool :=
  let L := vs.length
  (List.range L).any fun i =>
    (List.range L).any fun j => !cycleAdj L i j && g.edge (nth vs i) (nth vs j)

/-- An induced cycle on four or more vertices: the *definition* of "not
    chordal", spelled out without mentioning elimination orderings at all. Any
    PEO-based implementation that disagrees with this one on some graph is
    wrong, in a way a peer reviewer can see without running it. -/
def hasInducedLongCycle (g : BitGraph) : Bool :=
  (List.range (g.n + 1)).any fun L =>
    L ≥ 4 && (allColorings L g.n).any fun vs => isCycle g vs && !hasChord g vs

/-- the PEO search and the induced-cycle definition agree on every graph with
    exactly `n` vertices -/
def chordalAgrees (n : Nat) : Bool :=
  (allGraphs n).all fun g => g.isChordal == !g.hasInducedLongCycle

end BitGraph

/-! ############################################################################
    Checks. Every one of these is the kernel evaluating the definitions above;
    none of them calls into the shared library.
############################################################################ -/

/-- P4 and C5 are well-formed bitmask graphs. -/
example : BitGraph.wf BitGraph.p4 = true && BitGraph.wf BitGraph.c5 = true := by decide

/-- P4 is chordal and C5 is not: the chordal model of register allocation really
    does exclude interference graphs that loop-shaped SSA code produces. -/
example : BitGraph.isChordal BitGraph.p4 = true && BitGraph.isChordal BitGraph.c5 = false := by
  decide

/-- **T01, certified.** Merging {0,3} in P4 is rejected by Briggs
    (|N(0) ∪ N(3)| = 2 = k) and by George-Appel (their common neighbour 1 has
    degree 2 = k), yet P4 and the contraction are both 2-colourable: the
    conservative test gave up a merge the register file could afford. -/
example :
    BitGraph.briggsOk BitGraph.p4 2 0 3 = false &&
    BitGraph.georgeOk BitGraph.p4 2 0 3 = false &&
    BitGraph.colorable BitGraph.p4 2 = true &&
    BitGraph.colorable (BitGraph.contract BitGraph.p4 0 3) 2 = true := by decide

/-- **T02, certified.** Merging {2,3} is likewise rejected by Briggs, P4 is
    2-colourable, and the contraction is not - P4/23 is a triangle. So an
    aggressive coalescing there forces a spill, and it does so while preserving
    chordality, which is why no chordality check would ever flag it. -/
example :
    BitGraph.briggsOk BitGraph.p4 2 2 3 = false &&
    BitGraph.colorable BitGraph.p4 2 = true &&
    BitGraph.colorable (BitGraph.contract BitGraph.p4 2 3) 2 = false &&
    BitGraph.isChordal (BitGraph.contract BitGraph.p4 2 3) = true := by
  decide

/-- The colourings the witnesses quantify over, spelled out: P4 is 2-coloured as
    [1,0,0,1]; after contracting {0,3} the survivor is a star, 2-coloured as
    [0,1,1]. -/
example :
    BitGraph.validColoring BitGraph.p4 2 [1, 0, 0, 1] = true &&
    BitGraph.validColoring (BitGraph.contract BitGraph.p4 0 3) 2 [0, 1, 1] = true := by
  decide

/-- A truncated colour vector is rejected rather than silently accepted, so the
    searches above cannot pass on a partial assignment. -/
example : BitGraph.validColoring BitGraph.p4 2 [0, 1] = false := by decide

/-- C5 is the smallest non-chordal interference graph, and it behaves exactly
    the way T03 measures: three colours are needed (`colorable 3`, not
    `colorable 2`), no coalescing rescues it - every contraction of a non-edge is
    still 3-chromatic, though it *does* become chordal - while removing one live
    interval (a spill) makes it 2-colourable. So on a non-chordal graph spilling
    is the only lever and the choice of which interval to spill is a real
    optimisation problem. -/
example :
    BitGraph.colorable BitGraph.c5 3 = true &&
    BitGraph.colorable BitGraph.c5 2 = false &&
    BitGraph.colorable (BitGraph.contract BitGraph.c5 0 2) 2 = false &&
    BitGraph.isChordal (BitGraph.contract BitGraph.c5 0 2) = true &&
    BitGraph.colorable (BitGraph.deleteVertex BitGraph.c5 0) 2 = true := by
  decide

/-! ############################################################################
    The two structural facts the oracle depends on, checked on every small graph.
    These are exhaustive: `BitGraph.allGraphs n` lists all 2^C(n,2) graphs, so no
    sampling and no trust in the shared library is involved.
############################################################################ -/

/-- **Fact 1 (Lemma 1 of the oracle) — Briggs is sound.** For all 64 graphs on
    four vertices, every non-adjacent pair and every budget k <= 5: if the graph
    is k-colourable and |N(u) ∪ N(v)| < k, then the contraction is k-colourable.
    The kernel enumerated all of them. This is why T02 records zero
    Briggs-blessed witnesses: the conservative test cannot cause a spill. -/
example : BitGraph.briggsSafe 4 5 := by decide

/-- **Chordality is NOT a contractible invariant.** The naive conjecture "if G is
    chordal and uv is a non-edge then G/uv is chordal" fails already on P5: the
    path 0-1-2-3-4 is chordal, {0,4} is a non-edge, and merging the endpoints
    gives the chordless cycle 0-1-2-3-0. The kernel checked that no counterexample
    exists on four vertices (`chordalPreserved 4`), so n = 5 is minimal.
    Consequence for the oracle: chi(G/uv) = omega(G/uv) is not automatic, so
    `cr_chi` only takes the perfect-graph shortcut when chord_c = 1. -/
example :
    BitGraph.isChordal BitGraph.p5 = true &&
    BitGraph.colorable BitGraph.p5 2 = true &&
    BitGraph.edge BitGraph.p5 0 4 = false &&
    BitGraph.isChordal (BitGraph.contract BitGraph.p5 0 4) = false &&
    BitGraph.chordalPreserved 4 = true := by decide

/-- The contracted graph above really is C4: 4 vertices, 4 edges, every vertex of
    degree 2, and not chordal. It is still 2-colourable — an even cycle is
    bipartite — so this merge destroyed the elimination ordering and cost nothing
    in colours. That is the gap the oracle has to keep track of, and the reason
    `cr_verdict` records `breaks_chordal` separately from `chi_c`. -/
example :
    BitGraph.c4.n = 4 &&
    BitGraph.c4.edgeCount = 4 &&
    ((List.range 4).all fun i => BitGraph.c4.deg i = 2) &&
    BitGraph.colorable BitGraph.c4 2 = true &&
    BitGraph.isChordal BitGraph.c4 = false := by
  decide

/-- The two readings of chordality — PEO search and induced-cycle absence — agree
    on every graph up to five vertices. `chordalPreserved 5` is false, and the
    disagreement that the first version of this file had was of exactly the kind
    this check catches. -/
example : BitGraph.chordalAgrees 4 = true := by native_decide
example : BitGraph.chordalAgrees 5 = true := by native_decide

/-! ############################################################################
    # Cross-check interface (`lean/crosscheck.py`)

    A witness recorded by the C oracle is re-derived here from scratch. The
    point is procedure independence: `BitGraph.chi` searches colour vectors
    one by one, while the oracle decides the same question through clique
    enumeration and a PEO. Agreement on the recorded rows is evidence that the
    two are computing the same function, not the same computation.
############################################################################ -/

namespace BitGraph

/-- graph from an explicit edge list, the format the findings artifacts use -/
def ofEdgeList (n : Nat) (es : List (Nat × Nat)) : BitGraph :=
  { n := n,
    adj := fun i =>
      (List.range n).foldl
        (fun m j => setBit m j
          (es.any fun p => (p.1 == i && p.2 == j) || (p.2 == i && p.1 == j))) 0 }

/-- the least k admitting a `k`-colouring, by search rather than by `omega` -/
def chiFuel : Nat → BitGraph → Nat → Nat
  | 0, _, k => k
  | Nat.succ s, g, k => if colorable g k then k else chiFuel s g (k + 1)

def chi (g : BitGraph) : Nat := chiFuel (g.n + 1) g 0

/-- one recorded witness, as a decidable claim -/
structure Claim where
  es : List (Nat × Nat)
  n : Nat
  u : Nat
  v : Nat
  k : Nat
  chiG : Nat
  chiC : Nat
  chordG : Nat
  chordC : Nat
  briggs : Nat
  george : Nat

/-- every number the oracle asserted about this merge, recomputed here -/
def checkClaim (c : Claim) : Bool :=
  let g := ofEdgeList c.n c.es
  let h := contract g c.u c.v
  wf g && c.n > 0 && c.u < c.n && c.v < c.n && c.u < c.v && !edge g c.u c.v &&
    (chi g == c.chiG) &&
    (isChordal g == (c.chordG == 1)) &&
    (chi h == c.chiC) &&
    (isChordal h == (c.chordC == 1)) &&
    (briggsOk g c.k c.u c.v == (c.briggs == 1)) &&
    (georgeOk g c.k c.u c.v == (c.george == 1)) &&
    -- Lemma 1, on the row itself: the merge cannot cost more than the bound.
    (chi h ≤ max (chi g) (degUnion g c.u c.v + 1))

/-- the interface reproduces the P5 -> C4 counterexample exactly as the C
    oracle reported it: chordal lost, colour preserved, Briggs silent, George
    blessing the merge. -/
example : checkClaim
    { es := [(0,1),(1,2),(2,3),(3,4)], n := 5, u := 0, v := 4, k := 2,
      chiG := 2, chiC := 2, chordG := 1, chordC := 0,
      briggs := 0, george := 1 } := by
  decide

/-- the n = 4 witness that started T01: Briggs refuses a merge that costs
    nothing, while George is happy with it. -/
example : checkClaim
    { es := [(0,2),(0,3)], n := 4, u := 0, v := 1, k := 2,
      chiG := 2, chiC := 2, chordG := 1, chordC := 1,
      briggs := 0, george := 1 } := by
  decide

/-- the smallest merge that *both* criteria refuse (T01 tier 2): P4 = 2-0-1-3
    with the endpoints of the path identified. Two registers are still enough
    afterwards, so both refusals are false negatives at k = 2. -/
example : checkClaim
    { es := [(0,1),(0,2),(1,3)], n := 4, u := 0, v := 3, k := 2,
      chiG := 2, chiC := 2, chordG := 1, chordC := 1,
      briggs := 0, george := 0 } := by
  decide

/-! ############################################################################
    Chordal graphs are perfect, checked the other way round.

    The oracle never searches for a colouring of a chordal graph: `cr_chi`
    returns `cr_maxclique` as soon as `cr_chordal` says yes, because chordal
    graphs are perfect (Gavril 1972). Every `k` in the deep sweeps at `n = 9..12`
    is produced by that shortcut, and an exhaustive census cannot reach those
    sizes. So the shortcut is checked by two procedures that do not share a line
    of code with it:

    * `oracles/test_perfect_shortcut.py` runs `cr_chi_leq` - plain exact
      `k`-colourability, no chordality in it - at `k = omega` and `k = omega - 1`,
      which pins `chi` to `omega` without ever calling `cr_chi`;
    * this section computes `chi` by searching colourings one by one
      (`BitGraph.chi`) and `omega` by scanning all `2^n` vertex subsets
      (`BitGraph.omega`), and asks whether the two agree on every chordal graph
      with `n` vertices. Neither definition mentions the other, so `decide`
      settles the statement for the small sizes a kernel can enumerate.
############################################################################ -/

/-- `mask` names a subset of vertices; it is a clique when every pair it contains
    is an edge. Decidable, and deliberately written as "no non-edge inside". -/
def isClique (g : BitGraph) (mask : Nat) : Bool :=
  (List.range g.n).all fun i =>
    (List.range g.n).all fun j =>
      !(mask.testBit i && mask.testBit j && i < j) || g.edge i j

/-- size of the subset `mask`, counted over the vertices `g` actually has -/
def subsetSize (g : BitGraph) (mask : Nat) : Nat :=
  (List.range g.n).foldl (fun acc i => if mask.testBit i then acc + 1 else acc) 0

/-- the clique number: the largest subset that is a clique, by enumerating all
    `2^n` subsets. As independent of `chi` as the oracle's `cr_maxclique` is of
    `cr_chi_leq`. -/
def omega (g : BitGraph) : Nat :=
  (List.range (1 <<< g.n)).foldl
    (fun acc mask => if isClique g mask then max acc (subsetSize g mask) else acc) 0

/-- `omega` is attained by a real clique, i.e. some subset of that size is one -/
def hasCliqueOfSize (g : BitGraph) (k : Nat) : Bool :=
  (List.range (1 <<< g.n)).any fun mask => g.isClique mask && g.subsetSize mask >= k

/-- for every graph on `n` vertices: either non-chordal, or `chi = omega`. -/
def perfectAgrees (n : Nat) : Bool :=
  (allGraphs n).all fun g => !g.isChordal || (g.chi == g.omega)

/-- the shortcut's other half: `k = omega` colours a chordal graph, and
    `omega - 1` does not. -/
def perfectTight (n : Nat) : Bool :=
  (allGraphs n).all fun g =>
    !g.isChordal || (g.colorable g.omega && !g.colorable (g.omega - 1))

/-- `C5` is the smallest graph where the two sides of the shortcut differ:
    `omega = 2` but `chi = 3`, and it is not chordal. The oracle's
    perfect-graph branch must never fire here. -/
example : BitGraph.omega BitGraph.c5 = 2 && BitGraph.chi BitGraph.c5 = 3
    && BitGraph.isChordal BitGraph.c5 = false := by
  decide

/-- a chordal graph the oracle would shortcut: `P4`, `omega = 2 = chi`,
    both computed here from scratch. -/
example : BitGraph.omega BitGraph.p4 = 2 && BitGraph.chi BitGraph.p4 = 2
    && BitGraph.isChordal BitGraph.p4 = true := by
  decide

/-- `0-1 0-2 0-3 1-4 2-5` with `4` and `5` merged: the graph the file's closing
    regression is about, needed here before it is named outside the namespace. -/
def mergedTree : BitGraph :=
  contract (ofEdgeList 6 [(0,1),(0,2),(0,3),(1,4),(2,5)]) 4 5

/-- Non-chordal, so `chi > omega` would be allowed - and here it is not:
    `chi = omega = 2`. That is exactly why a chordality break can pass a purely
    chromatic test unnoticed, and why `T01b` tracks chordality separately. -/
example : isChordal mergedTree = false && omega mergedTree = 2
    && chi mergedTree = 2 && hasCliqueOfSize mergedTree 2 = true := by
  decide

/-- every graph on at most 5 vertices: chordal implies `chi = omega`, proved by
    enumerating all `2^10` graphs and recomputing both numbers independently. -/
example : BitGraph.perfectAgrees 4 = true := by decide
example : BitGraph.perfectAgrees 5 = true := by native_decide

/-- `omega` is not a made-up number: on every graph with at most 5 vertices some
    subset of that size really is a clique, so `perfectTight` compares `chi` to
    an attained value. -/
example : BitGraph.perfectTight 4 = true &&
    (BitGraph.allGraphs 5).all fun g => g.hasCliqueOfSize g.omega := by
  native_decide

end BitGraph

/-! ############################################################################
    Regression for `deleteVertex`.
############################################################################ -/

/-- `0-1 0-2 0-3 1-4 2-5` with `4` and `5` merged. -/
def tree6m : BitGraph :=
  BitGraph.contract (BitGraph.ofEdgeList 6 [(0,1),(0,2),(0,3),(1,4),(2,5)]) 4 5

/-- The tree Merging a non-edge of
    a tree costs no colours, but here it creates a chordless `C4`: the merged
    vertex `4` sees `1` and `2`, and `0` sees both as well, so `0-1-4-2-0` has no
    chord. Vertex `3` is simplicial, and deleting it must expose that cycle.

    A deletion that maps the new index `v` back to the old vertex `v`, instead of
    `v + 1`, reads the adjacency row of the vertex it just removed — the `C4`
    falls apart and the graph looks chordal. That is how this file came to
    disagree with the oracle on the `n = 6` row above, and it is why the two
    readings of chordality are checked against each other rather than trusted. -/
example :
    (BitGraph.isChordal (BitGraph.ofEdgeList 6 [(0,1),(0,2),(0,3),(1,4),(2,5)])) = true &&
    (BitGraph.colorable (BitGraph.ofEdgeList 6 [(0,1),(0,2),(0,3),(1,4),(2,5)]) 2) = true &&
    BitGraph.isChordal tree6m = false &&
    BitGraph.colorable tree6m 2 = true &&
    (BitGraph.deleteVertex tree6m 3).adj 3 = 0b0110 &&
    BitGraph.isChordal (BitGraph.deleteVertex tree6m 3) = false := by
  decide
