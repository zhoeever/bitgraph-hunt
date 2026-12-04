# compiler_lab

A self-contained playground for **computational testing of compiler-theory
claims**: register allocation, interference graphs, coalescing criteria, and
spills. It is deliberately isolated from the `bitgraph-hunt` preprint in this
repository — different objects, different claims, no shared code paths. What is
shared is the method: a dependency-free C oracle as the source of truth for
small cases, a naive reference implementation to catch oracle bugs, JSON
artifacts as the only record of what was observed, and a Lean file that
re-derives some of the same facts by a genuinely different procedure.

Everything here is finite. Every "no smaller example exists" statement is a
bounded search, not a proof about all graphs.

---

## Mathematical model

**Interference graph.** A program point range set gives vertices
`V = {0..n-1}` (live ranges) and edges `E` (two ranges overlap ⇒ cannot share a
register). A register budget of `k` registers is a `k`-colouring of `G`.
A *spill* is an uncoloured vertex. So:

```
k registers available  <=>  chi(G) <= k
minimum spills at k    =  min over S of |S| s.t. chi(G - S) <= k
```

**Coalescing.** A move `x := y` whose live ranges `u, v` do **not** interfere
can be removed by identifying `u` and `v`. Write `G/uv` for the result:

* the merged vertex is `min(u,v)`, the other label disappears;
* a vertex is adjacent to the merged one iff it was adjacent to `u` **or** `v`;
* the loop that `u`'s adjacency to `v` would create is discarded (only relevant
  for `u,v` adjacent, which is not a coalescing at all).

Coalescing is the copy-removal step of a register allocator; *colouring* is the
allocation step. The interaction is the whole subject: criteria that reject
coalescing protect the colourability assumption, and every rejection that was
not necessary costs a register copy that has to be materialised and can, under
pressure, turn into a spill.

**Chordality.** `G` is chordal if every cycle of length ≥ 4 has a chord;
equivalently `G` has a *perfect elimination ordering* (PEO) — an ordering whose
later neighbours of each vertex form a clique. Chordal graphs are perfect, so

```
chi(G) = omega(G)   for chordal G,
```

and greedy colouring in reverse-PEO order is optimal. This is why the oracle can
answer the T01 predicate without backtracking: for chordal inputs `chi = omega`,
computed by LexBFS/PEO plus a maximum-clique scan.

**Coalescing criteria — four predicates, two of them named Briggs.**

| predicate | accepts the merge of non-adjacent `u,v` at budget `k` iff |
|---|---|
| `cr_briggs_ok` (shipped, the **size rule**) | `\|N(u) ∪ N(v)\| < k` |
| Briggs 1994 as published (**simplified**) | fewer than `k` vertices of `N(u) ∪ N(v)` have degree `>= k` **in `G`** |
| Briggs 1994 as published (**full**) | the same count, with degrees taken **in `G/uv`** |
| `cr_george_ok` (**George–Appel**) | no common neighbour of `u,v` has degree `>= k` |

The shipped `cr_briggs_ok` is *not* Briggs et al.'s rule. The published test
counts neighbours of **significant** degree (degree `>= K`); the lab ships the
strict size shortcut under the same name. `criteria_audit` (see `C02`) settles
the relationships exhaustively over every labelled chordal graph up to `n = 8`,
`473,641,028` pairs at the top size:

```
size  <=  simplified  <=  full          (containments, both proper)
size  vs  George      -- incomparable
Briggs(published) vs George -- incomparable
```

The containments hold for a trivial reason: fewer than `k` vertices in the union
means fewer than `k` significant ones, and contracting only *lowers* a common
neighbour's degree. Counterexample counts in the reverse direction are exactly
zero (`size_bless_simpl_refuse = size_bless_full_refuse = 0`), and the strictness
witnesses are small — `simplified` accepts `0-1 0-2` with `u,v = 0,3` where the
size rule refuses, so the chain really does widen.

**The implication the earlier version of this file asserted is false.** It read
"`|N(u) ∪ N(v)| < k` implies each common neighbour has degree `< k`, so
Briggs-accept ⇒ George-accept". Three vertices refute it:

```
P3 = 1-0-2,   u,v = 1,2,   k = 2
|N(u) u N(v)| = |{0}| = 1 < k    ->  the size rule ACCEPTS
deg(0) = 2 >= k                  ->  George REFUSES
```

A small union says nothing about how *high-degree* its members are; the one
vertex in the union can be the hub of the whole graph. This is not a corner
case: `size_blesses_george_refuses` fires **64,823,080** times at `n = 8`, and
the opposite direction **117,834,472** times. The two criteria are simply
incomparable, and neither is the other's refinement.

**"Tier 2" is about the shipped pair, not the published family.** The census
defines tier 2 as *`cr_briggs_ok` and `cr_george_ok` both refuse*, and an earlier
draft of this file described that as "the entire conservative family loses the
same coalescing". Measured directly (`tier2_blessed_*` in `C02`, and independently
by `theorems/tier2_smallest.py` through `ctypes` — the two agree on every size):

| `n` | tier 2 (both shipped refuse) | published *simplified* accepts | published *full* accepts | **all four refuse** |
|---|---|---|---|---|
| 4 | 24 | 24 | 24 | **0** |
| 5 | 1,140 | 1,020 | 1,140 | **0** |
| 6 | 53,820 | 45,180 | 52,740 | **1,080** |
| 7 | 3,149,790 | 2,467,290 | 2,871,330 | 278,460 |
| 8 | 240,485,448 | 175,528,248 | 201,695,928 | **38,789,520** |

At `n = 4` and `n = 5` the published Briggs rule blesses **every single** tier-2
merge, and at `n = 8` it still blesses **83.9%** of them. The smallest tier-2
witness in this file, `P4`, is one of those: the size rule and George refuse it,
Briggs-as-published accepts it, and it is free (`chi 2 → 2`). The smallest merge
that *all four* criteria refuse is larger — `n = 6`, `G = 0-2 0-4 0-5 1-2 1-3`,
`u,v = 2,4`, `k = 2`. So tier 2 is the right number for "what this lab's
allocator leaves on the table" and the wrong number for "what any conservative
criterion must leave on the table".

### Structural facts actually used

**Lemma 1 (why the size rule is sound).** For non-adjacent `u, v` in any graph,

```
chi(G/uv) <= max(chi(G), |N(u) ∪ N(v)| + 1).
```

*Proof sketch.* Colour `G` with `chi(G)` colours. If `u` and `v` receive the
same colour, that colour is legal for the merged vertex. Otherwise recolour the
merged vertex: its neighbourhood is `N(u) ∪ N(v)`, at most `|N(u) ∪ N(v)|`
vertices, so at most `|N(u) ∪ N(v)| + 1` colours are ever needed.
The sharper reading of the same fact is the spare-colour argument: in any
`k`-colouring, `N(u) ∪ N(v)` shows at most `k-1` colours when its size is `< k`,
so some colour is free for *both* `u` and `v` at once; give it to them and the
merge is colour-preserving. Hence

```
|N(u) ∪ N(v)| < k   and   chi(G) <= k      =>      chi(G/uv) <= k
```

for every graph, chordal or not: **the size rule never blesses a merge that
forces a spill.** That is why `briggs_blessed = 0` is a theorem, not a sample.

**Fact 2 (the naive intuition is wrong).** Coalescing a non-edge of a chordal
graph does **not** in general preserve chordality. Smallest counterexample:

```
P5 = 0-1-2-3-4   is chordal (PEO 0,4,1,3,2), chi = 2.
Merge the non-adjacent endpoints {0,4}:  C4 = 0-1-2-3-0,  which is NOT chordal.
```

In the oracle's own labelling the same shape is recorded as
`G: 0-1 0-2 1-3 2-4`, pair `(3,4)` — the path `3-1-0-2-4`, endpoints merged.
Chordality is *destroyed* while `chi` is preserved (2 → 2), so the PEO shortcut
stops being available after such a merge even though the colouring cost did not
rise. `CrWitness.breaks_chordal` records exactly this; `T01b` hunts it.

**Corollary (spill-forcing merges, per criterion).** Every spill-forcing merge
(T02) has `|N(u) ∪ N(v)| >= k` by Lemma 1, i.e. the size rule always rejects it —
and the sweep agrees: over 3038 recorded T02 witnesses and `62,428,856` exact
pairs at `n = 8`, `briggs_blessed = 0`.

The published Briggs rule survives the same test, though the one-line argument
no longer covers it. If `chi` rises because the merged vertex completes a
`(k+1)`-clique, then that clique's `k` members all sit in `N(u) ∪ N(v)` and all
have degree `>= k` — their `k-1` clique-mates plus one of `u, v` — so the
significant-degree count reaches `k` and Briggs refuses. Exhaustively, both
published forms bless **zero** of the `62,428,856` spill-forcing merges at
`n <= 8` (`t02_blessed_simplified = t02_blessed_full = 0`).

**George–Appel fails this test, and not marginally.** It looks only at *common*
neighbours, while a coalescing raises `chi` by welding the neighbourhoods
together — a clique inside `N(u) ∪ N(v)` needs no vertex of `N(u) ∩ N(v)` at
all. The minimal case is the lab's own T02 shape:

```
P4 = 3-1-0-2,   u,v = 2,3   (the endpoints),   k = chi(G) = 2
N(u) n N(v) = {}              ->  George accepts, vacuously
G/uv  =  K3                   ->  chi = 3 > k,  a spill is forced
```

It generalises without bound: for **every even `n >= 4`**, the path `P_n` is a
tree (so chordal) with `chi = 2`, its endpoints are at distance `n-1 >= 3` and
share no neighbour, so George accepts, and merging them yields the odd cycle
`C_(n-1)` with `chi = 3`. Verified against the oracle for `n = 4, 6, ..., 20`.
In the exhaustive sweep George blesses `12 / 360 / 11,370 / 480,900 /`
**`28,375,256`** spill-forcing merges at `n = 4..8` — **45.5%** of all of them at
the top size. George is a *cheaper* test, not a safer one, and a register
allocator that trusts it to protect a budget will ship spills it could have
predicted.

### The claims being tested

| id | predicate (all quantified over generated chordal `G`, non-adjacent `u,v`) | reading |
|---|---|---|
| **T01** | `chordal(G)`, `k := max(chi(G), chi(G/uv))`, `\|N(u) ∪ N(v)\| >= k`, `chi(G) <= k`, `chi(G/uv) <= k` | Briggs rejects a merge that provably costs nothing: a **false negative** of the conservative criterion |
| **T01 tier 2** | T01 **and** `cr_briggs_ok` **and** `cr_george_ok` both reject | the two criteria this lab ships lose the same coalescing — *not* the published conservative family, see the tier-2 note below |
| **T01b** | `chordal(G)` **and** `G/uv` is not chordal (no constraint on `chi`); since oracle 1.3 this is `cr_scan` task `3`, not a client-side filter on T01 hits | a merge whose harm is structural, not colouring: allocators that rely on "chordal stays chordal" are wrong. The P5 endpoint merge shows the predicates are genuinely different: it is a T01b witness **and** a T01 false negative, but not a T02 |
| **T02** | `chordal(G)`, `k := chi(G)`, `chi(G/uv) > k` | **aggressive** coalescing (no criterion at all) raises the chromatic number above the budget ⇒ a spill is guaranteed |
| **T03** | non-chordal `G`, budget `k` | compares three spill decision procedures: exact branch-and-bound, first-fit greedy, and a QUBO annealer |

T01 and T02 are complementary, not redundant: T01 says the conservative test is
*incomplete*, T02 says the permissive test is *unsound*. Together they bracket
the whole design space of "merge first, colour later".

---

## Layout

```
compiler_lab/
├── README.md                        this file
├── registry.json                    machine-readable index: checks, verification, toolchain
├── oracles/
│   ├── chordal_regalloc.c           C11, libc-only, no heap: the source of truth
│   ├── chordal_regalloc.so          built artifact
│   ├── regalloc.py                  ctypes bridge (imports nothing outside stdlib)
│   ├── test_regalloc.py             differential test vs a naive Python reference
│   ├── test_perfect_shortcut.py     chi = omega at n = 9..16, without the shortcut
│   ├── chordal_census.c             INDEPENDENT chordal census: subset DP, set-label
│   │                                LexBFS, cardinality labels; shares no code with the oracle
│   ├── oracle_census.c              same census through the production cr_chordal
│   ├── oeis_control.py              live OEIS retrieval vs. the pinned literals (C01)
│   ├── sampling_control.py          pinned graph drawing vs. the exact fraction (V01)
│   ├── guard_check.py               guard-page ABI / bounds harness
│   └── build_sanitized.sh           ASan/UBSan build (unavailable on this host, see Verification)
├── theorems/
│   ├── lablib.py                    shared plumbing: budgets, resume, atomic artifacts, audit
│   ├── c00_independent_census.py    runs/collects the two census binaries -> C00 artifact
│   ├── c02_criteria_audit.py        containment of the four criteria, exhaustive n<=8
│   ├── c03_nine_term.py             the n=9 term, four independent legs
│   ├── tier2_smallest.py            smallest merge each criterion family really loses
│   ├── t01_briggs_false_negatives.py
│   ├── t02_aggressive_spill.py
│   ├── t03_qubo_vs_heuristic.py     one-hot colouring QUBO (T03)
│   ├── t04_qubo_vs_layout_greedy.py fall-through layout QUBO vs greedy vs exact (T04)
│   ├── t04_landscape.py             soft vs exactly-one encoding, no solver in the loop (T04b)
│   ├── t04_encoding_audit.py        structural audit of both encodings: support, grid,
│   │                                flip algebra, infeasible witnesses (T04c)
│   ├── t05_adversarial_cfg.py       worst-case CFGs for LLVM MBP / BOLT ExtTSP / live llc,
│   │                                exports the counterexamples as LLVM IR (T05)
│   └── t05_audit.py                 re-proves every exported T05 claim from the artifact
├── solvers/
│   ├── qubo_regalloc.py             QUBO encoding + bridge to the qbsolve binary (T03)
│   ├── qubo_layout.py               layout generator, fall-through QUBO, decoder, DP, LS/ILS
│   ├── llvm_bolt_heuristics.py      MBP + ExtTSP ports, .ll emitter, llc order reader (T05)
│   ├── verify_layout.py             independent oracles: enumeration + Z3 ordering polytope
│   │                                independent coefficient scan, no solver
│   └── landscape.py                 solver-free landscape metrics (hill climb, 2-flip escape)
├── findings/                        JSON artifacts (the only record of results)
│   ├── T01_briggs_false_negatives.json
│   ├── T01b_chordality_breaking.json
│   ├── T02_aggressive_spill.json
│   ├── T03_qubo_vs_heuristic.json
│   ├── T04_qubo_vs_layout_greedy.json
│   ├── T04_landscape.json
│   ├── T04_encoding_audit.json
│   ├── T05_adversarial_cfg.json
│   ├── T05_audit_report.json       independent re-derivation of the exported T05 claims
│   ├── t05_cases/                  exported counterexample IR: case01..05 x {rpo,mbp,opt}.ll
│   ├── T01_deep_n12.json            deep probe, --max-n 12: exact n<=8, n=9 cut (partial)
│   ├── T02_deep_n12.json            idem: exact n<=9, n=10 cut (partial)
│   ├── T01_deep_n13.json            --slice-cap 120: reaches n=13, every size cut at 120 s
│   ├── T02_deep_n13.json            idem, n=13
│   ├── T01b_deep_n12.json           first oracle-1.3 artifact: native task-3 stream to n=12
│   ├── T01_exhaustive_n7.json       all labelled graphs n<=7, exact T01 census
│   ├── T02_exhaustive_n7.json       idem, T02
│   ├── T01_exhaustive_n8.json       all labelled graphs n<=8, exact T01 census
│   ├── T01b_exhaustive_n8.json      idem, exact break census
│   ├── T02_exhaustive_n8.json       idem, T02 (Briggs-blessed 0 over 2^28 graphs)
│   │                                (the five censuses carry an `oracle_compat` note:
│   │                                counts and rows re-certified under `1.4`)
│   ├── T01_exhaustive_n6_v14.json   `1.4` re-sweep of the T01 census, n<=6
│   ├── T01b_exhaustive_n8_v14.json  `1.4` re-sweep of the full T01b census
│   ├── T02_exhaustive_n6_v14.json   `1.4` re-sweep of the T02 census, n<=6
│   ├── perfect_shortcut.json        chi=omega audit at n=9..16, independent legs
│   ├── C00_independent_census.json  chordal counts re-counted three other ways + OEIS
│   ├── C01_oeis_control.json        the OEIS numbers re-fetched, not transcribed
│   ├── C02_criteria_audit.json      which criterion is inside which, n=1..8 exhaustive
│   ├── C03_nine_term.json           the n=9 term: independent + production + OEIS + EGF
│   ├── TIER2_smallest.json          smallest merge each criterion family really loses
│   ├── V00_differential.json        the differential run's own record (checks, mismatches)
│   ├── V01_sampling_control.json    random-draw control against the exact fraction
│   └── crosscheck_summary.json      written by lean/crosscheck.py
├── registry_build.py                regenerates registry.json from findings/
└── lean/
    ├── RegAlloc.lean                executable formalisation, Lean core only
    ├── crosscheck.py                findings -> Lean examples -> typecheck
    ├── lakefile.toml                standalone Lake project (not the repo root one)
    └── lean-toolchain               pinned to the repo's toolchain
```

## Build

```sh
cd compiler_lab/oracles
cc -O3 -march=native -std=c11 -fPIC -shared -Wall -Wextra -o chordal_regalloc.so chordal_regalloc.c
python3 regalloc.py            # prints the version and a smoke verdict

# the independent census (shares no code with the oracle) and the production re-count
cc -O3 -march=native -std=c11 -Wall -Wextra -o chordal_census chordal_census.c
cc -O2 -std=c11 -o oracle_census oracle_census.c chordal_regalloc.so -Wl,-rpath,'$ORIGIN'
```

`regalloc.py` honours `CR_ORACLE_SO` to point at an alternative build, and
otherwise rebuilds the `.so` automatically if it is missing or older than the
`.c`. No third-party Python packages are used anywhere in this directory, with one
scoped exception: the Z3 leg of T04 (`solvers/verify_layout.py`) imports `z3-solver`,
which is not in the system interpreter. It runs from `../.z3env/bin/python` (a `uv`
venv, z3-solver 5.4.2), and every script treats it as optional — without it the import
fails, `verify_layout` degrades to enumeration plus the subset DP, and the `z3_*`
counters in the artifact stay at zero rather than being silently skipped.

`oracle_census` must be linked against the bare soname `chordal_regalloc.so` with
`-Wl,-rpath,'$ORIGIN'`; linking it as `./chordal_regalloc.so` bakes the `./` into
`DT_NEEDED` and the binary then only runs from the directory it lives in.

---

## The C oracle

`chordal_regalloc` models graphs as arrays of `uint32_t` bitmasks, `n <= 20`
(`CR_MAXN`). Adjacency is symmetric with a zero diagonal, validated by
`cr_check`. Population and iteration use `__builtin_popcount` / `__builtin_ctz`.
**Nothing is allocated**: all working storage is on the stack or in caller-owned
buffers, so the oracle has no allocator state to leak, no locks, and no failure
mode other than a returned error code.

| entry point | meaning |
|---|---|
| `cr_check`, `cr_version`, `cr_max_n` | input validation, identity |
| `cr_chordal(adj,n,peo)` | LexBFS + PEO verification; optionally writes the ordering. Since `1.4` the labels are the *sets* of already-numbered neighbours, which is LexBFS; before that they were set *sizes*, which is maximum cardinality search (see Verification) |
| `cr_maxclique` | `omega`, branch and bound |
| `cr_chi`, `cr_chi_leq` | `chi`, with backtracking-node counter |
| `cr_color_exact` | an optimal colouring, not just its size |
| `cr_greedy_ord`, `cr_greedy_peo` | first-fit in a given order / in reverse-PEO order |
| `cr_contract` | `G/uv` (keeps `min(u,v)`, drops loops) |
| `cr_deg_union`, `cr_briggs_ok`, `cr_george_ok` | the two criteria |
| `cr_spill_greedy` | spills left by first-fit |
| `cr_min_spill` | exact minimum spills at budget `k`, with an optional time limit |
| `cr_canon64`, `cr_canon_pair64` | isomorphism keys; the marked version keys `(G,{u,v})` (exact for `n <= 8`) |
| `cr_degeneracy`, `cr_is_connected` | misc invariants used by the tests |
| `cr_verdict(adj,n,u,v,task,kfix,...)` | re-derives one whole witness row, and answers "does this row satisfy the predicate for `task`?" (`1` = T01, `2` = T02, `3` = T01b) |
| `cr_scan(mode,n,task,...)` | bulk enumeration over one `task` predicate; `mode` = exhaustive over labelled graphs (`n <= 8`) or constructive over chordal graphs. The per-pair counters (`breaks_chordal`, `conservative`) are filled for *every* examined pair, whatever the task |
| `cr_certify(n)` | generator certificate: does the constructive mode hit every unlabelled chordal class? |

Error convention: `CR_OK = 0`, `CR_ERR_ARG = -1`, `CR_ERR_EDGE = -2`
(an adjacent pair is not a coalescing), `CR_ERR_RANGE = -3`
(legal input beyond the routine's supported range). `CR_SPILL = -1000` marks an
uncoloured vertex in a colouring output.

### Artifact schema

A findings file is one JSON object, written atomically (`tmp` + `rename`) after
each size, and resumable. Real keys (this list is what `registry_build.py` reads):

```
{ "schema": "compiler_lab/finding/1",
  "theorem", "title", "oracle", "created", "status",   # status: complete|partial
  "params": { "max_n", "time_budget", "mode", "kmin", "kmax", ...,
              "cap", "per_n" },                        # the exact argv
  "sweep":  [ { "n", "graphs", "chordal", "pairs", "hits", "retained",
                "truncated", "prefix_only", "cap_used", "cap_escalated",
                "distinct_raw_marks", "new_raw_marks", "unmarked",
                "spread_sampled", "chi_backtrack_nodes", "complete", "secs",
                "tier2_hits" | "briggs_blessed_hits", "breaks_chordal_pairs" } ],
  "witnesses": [ { "n","u","v","k","chi_g","chi_c","om_g","om_c",
                   "deg_union","deg_u","deg_v","chordal_g","chordal_c",
                   "briggs_ok","george_ok","slack","strict","breaks_chordal",
                   "both_reject", "edges","contracted_edges","canon","mark" } ],
  "audit":  { "reverified", "mismatched", "searched" },
  "summary":{ "witnesses_recorded", "tier2_recorded", "breaks_chordal_recorded",
              "strict_chi_preserving", "minimal_n", "minimal_witness",
              "minimality", "smallest", "sweep_complete", "predicate",
              "oracle_version", "elapsed_secs" } }
```

`audit.mismatched` must be 0 for an artifact to be trusted: `lablib.reverify`
feeds every recorded row back through `cr_verdict` and the sweep drops rows the
oracle no longer confirms. `status` is `complete` only when every size finished
its enumeration without truncation.

**What `hits` and `retained` do not mean.** `hits` is an exact count of witness
*pairs* found at that size. `retained` is the number of rows written into the
artifact, after two filters, and is deliberately not a count of anything:

* rows are deduplicated by `mark`, the `cr_canon_pair64` key of the marked graph
  `(G,{u,v})`, minimised so that adding irrelevant vertices does not create a new
  key. So `retained` counts distinct *patterns*, one representative each;
* `cr_canon_pair64` is only defined for `n <= 8`, so at larger `n` the mark is
  `None` (`unmarked` rows) and no deduplication happens;
* `cr_scan` fills its caller-supplied buffer in enumeration order and stops, so a
  size with `prefix_only: true` reports the distinct marks inside that prefix, not
  inside the whole size. `new_raw_marks: 0` therefore means "no new pattern among
  the first `cap` hits", never "no new pattern at this size". The counts in
  `hits` are exact; the *absence* of a pattern beyond a prefix is not certified.

`--per-n` bounds how many rows each size may contribute (spread sampling, not a
prefix), so one large size cannot dominate the recorded sample.

---

## Results

All numbers below are from the artifacts in `findings/`. The canonical T01 / T01b
/ T02 / T03 records were produced with `chordal_regalloc 1.2`; the oracle is now
`1.4`. Two changes sit between them, and neither is supposed to move a count. `1.3`
added task `3` (T01b) to `cr_verdict` / `cr_scan` and changed the `k` rule so that
T01b shares T01's `k := max(chi(G), chi(G/uv))` instead of T02's. `1.4` changed
`cr_lexbsf`'s label from the *number* of already-numbered neighbours to the *set* of
them — see Verification for why that is the algorithm the oracle claims to run. Both
claims are checked rather than asserted: the full differential run on the `1.4` build
reports **6,628,964 comparisons / 0 mismatches** (the 1.2 run was 6,281,051; the extra
347,913 checks are the task-3 loop, so the `1.4` count equals the `1.3` one exactly, as
it should when no predicate changed), the Lean cross-check re-derived **323 stored rows
from twelve artifacts with 0 rejections** on the `1.4` build, the four deep probes (all
built on `1.2`) reproduce the canonical exact counts digit for digit on the sizes they
share — T01 `n <= 8`: 15,351,670 hits and 9,250,337 tier-2, T02 `n <= 8`:
1,716,978 hits — and the five exhaustive labelled censuses, built on `1.3`, were
re-swept under `1.4` column for column with nothing moving (`T01b_exhaustive_n8_v14`,
`T01_exhaustive_n6_v14`, `T02_exhaustive_n6_v14`). `T01b_deep_n12.json` was
built entirely on `1.3`. One artifact straddles a rebuild — `T01_deep_n13.json` ran
its first `n = 9` pass on `1.2` and its resume plus final audit on `1.3` — and the
registry records both (`oracle_version` from the sweep header,
`oracle_version_at_finalise` from the summary) instead of smoothing that over.

| check | recorded | minimal `n` | completeness | audit |
|---|---|---|---|---|
Counts below are *witness pairs*, and they are exact for every size the sweep
finished (`complete: true`); `n = 9` was cut by the wall clock and is quoted
separately as a lower bound. The stored rows are one representative per distinct
`(G,{u,v})` pattern, so "recorded" is small on purpose — see the schema note above.

| id | witness pairs, sizes `1..8` (exact) | recorded rows | minimal `n` | audit |
|---|---|---|---|---|
| T01 Briggs false negatives | **15,351,670** (9,250,337 also rejected by George); the labelled census counts **363,390,930** over every graph of size 4..8 | 290 | **4** | 290 re-verified, 0 mismatched, 190,021,226 pairs examined |
| T01b chordality-breaking merges | **21,122** (8 at `n=5`, 451 at `n=6`, 20,663 at `n=7`; none for `n <= 4`) — extended to **1,004,953** exact through `n = 8` by `T01b_deep_n12.json`; **46,601,070** in the labelled census | 60 | **5** | 60 re-verified, 0 mismatched, 8,622,603 pairs |
| T02 aggressive coalescing spills | **1,716,978**, Briggs-blessed **0**; **63,323,048** in the labelled census, still Briggs-blessed **0** | 288 | **4** | 288 re-verified, 0 mismatched, 311,924,534 pairs |
| T03 QUBO vs greedy vs exact | 55 rows / 27 instances | 55 | — | exact spill counts re-derived by branch and bound |
| T04 layout QUBO vs greedy vs exact | 133 instances / 798 annealer answers | — | — | 97 proved optima (subset DP + enumeration + Z3), 0 recheck failures |
| T04b landscape of two encodings | 16 instances / 32 solver runs / 192 hill climbs | — | — | bribe and legality computed in exact arithmetic, 0 oracle mismatches, 0 unsound legal minima |
| T04c encoding audit | 133 instances / 12,428 coefficients scanned | — | — | identical term support 133/133, 0 float32 failures, DP cross-checked vs full enumeration |
| T05 adversarial CFGs | **892** of 1606 live-`llc` rows lose fall-through weight (worst **91.304 %**; port arms worst 96.519 % MBP / 59.627 % ExtTSP over 2538 instances) | 5 cases / 15 `.ll` (+300 rows) | **5** | 558 independent audit checks, 0 failures; every optimum DP-proved, `opt+1` refuted by Z3 |

`n = 9` adds at least 103,498,747 further T01 pairs and 14,606,914 further T02
pairs before the budget stopped that sweep; a longer T02 probe (below) later
**finished** `n = 9` and the exact figure there is 68,858,572, so treat the
canonical number as what a budget cut leaves behind, not as the count. Pattern coverage (the dedup) is exact
only where the witness buffer stayed open: `n <= 5` for T01, `n <= 6` for T02; at
larger sizes the sweep reports `prefix_only: true` and the absence of a new
pattern is *not* certified.

Five further *deep* probes ran to their budgets in the background while this document
was being written; they are separate artifacts and do **not** overwrite the canonical
`n <= 9` records:

| artifact | status | stored rows | audit | reached |
|---|---|---|---|---|
| `findings/T01_deep_n12.json` | `partial` | 240 = 40 marked (`n = 4,5,6`) + 200 unmarked `n = 9`; 13 tier2, 1 breaks-chordal | 240 re-verified, 0 mismatched, 861,298,823 pairs examined | exact through `n = 8`; `n = 9` cut at 1,452 s having examined 837,783,016 of the pairs (40.2 M graphs) → **572,928,481** hits, a lower bound; `n = 10` never entered (budget 1,500 s) |
| `findings/T02_deep_n12.json` | `partial` | 438 = 38 marked (`n = 4..7`) + 200 `n = 9` + 200 `n = 10`; 1 breaks-chordal | 438 re-verified, 0 mismatched, 1,689,684,248 pairs examined | exact through **`n = 9`** (that census alone: 41,946,319 graphs, 876,152,281 pairs, **68,858,572** hits, 794 s, Briggs-blessed among them **0**), then `n = 10` cut at 23.8 M graphs / 790 M pairs → 26,648,674 hits as a lower bound |
| `findings/T01_deep_n13.json` | `partial` | 1,240 = 40 marked (`n = 4,5,6`) + 1,200 unmarked (`n = 9..13`, 400 at `n = 9` because the run was resumed once and `--per-n` applied per pass) | 1,240 re-verified, 0 mismatched, 463,710,079 pairs examined | `--slice-cap 120` held every size to 120 s, so the sweep walked to **`n = 13`**: exact `n <= 8` reproduces the canonical figures digit for digit (15,351,670 hits, 9,250,337 tier-2), and `n = 9..13` add **>= 167,320,589** hits / **>= 24,293,876** tier-2 / **>= 2,060,229** chordality-breaking as lower bounds |
| `findings/T02_deep_n13.json` | `partial` | 1,038 = 38 marked + 1,000 unmarked (`n = 9..13`); 1 breaks-chordal, 790 `chi`-preserving of them | 1,038 re-verified, 0 mismatched, 668,374,263 pairs examined | same 120 s ceiling, reached **`n = 13`**; exact `n <= 8` = 1,716,978 (canonical match), `n = 9..13` add **>= 10,483,074** spill-forcing merges; **Briggs-blessed 0** across every examined pair, `max delta chi = 1`, `max spill after = 1` |
| `findings/T01b_deep_n12.json` | `partial` | 828, **all** with `breaks_chordal = 1`; 790 of them leave `chi` unchanged | 828 re-verified, 0 mismatched, 427,946,669 pairs examined | first artifact built on the `1.3` oracle: task `3` streams chordality-breaking merges directly, so the exact generator census now runs through **`n = 8`** (8, 451, 20,663, **983,831** = **1,004,953** pairs) with `n = 9..12` adding **>= 3,680,874**; 124,810 of the `n = 8` breaks are also rejected by George |

So a 25-minute `--max-n 12` run buys *`n = 9` as a lower bound* (T01) or *`n = 10`
entered* (T02), while the same wall clock with `--slice-cap 120` walks to
**`n = 13`**: pair volume grows about 37x per size — 0.76 M at `n = 7`, 22.7 M at
`n = 8`, 876 M at `n = 9` — so `n = 12` is ~10^11 pairs and is not a single-machine
target at any sane budget. The ceiling is what turns an unreachable census into a
reachable existence proof; without it one size eats the budget and the later sizes
are never entered at all. What the deeper runs buy is persistence, not new shapes —
but note that they **cannot** certify "no new pattern": above `n = 8` the stored rows
carry `canon = null` and `mark = null`
(200 of the 240 T01 rows and 400 of the 438 T02 rows, and all 1,200 unmarked T01
`n = 9..13` rows), because the canonical
contraction mark needs the labelled-graph enumeration. The deeper runs say "the
phenomenon is still here at `n = 9, 10` and every sampled row re-verifies"; they do
not say anything about pattern novelty.

The exhaustive `mode=exhaustive` runs turn all three claims (`T01`, `T01b`, `T02`)
into exact counts over **every labelled graph** through `n = 8` (2^28 = 268,435,456 of them),
where the canonical contraction marks are still computable:

| predicate | `n=4` | `n=5` | `n=6` | `n=7` | `n=8` | total `n = 4..8` |
|---|---|---|---|---|---|---|
| chordal labelled graphs | 61 | 822 | 18,154 | 617,675 | 30,888,596 | 31,525,308 |
| non-edge pairs on chordal `G` | 186 | 4,270 | 144,450 | 7,003,647 | 473,641,028 | 480,793,581 |
| `T01` Briggs false negatives | 48 | 2,120 | 91,380 | 4,977,462 | 358,319,920 | **363,390,930** |
| `T01` refused by George too (tier 2: *shipped* pair) | 24 | 1,140 | 53,820 | 3,149,790 | 240,485,448 | **243,690,222** |
| tier 2 blessed by Briggs *as published* (full form) | 24 | 1,140 | 52,740 | 2,871,330 | 201,695,928 | **204,621,162** |
| refused by **all four** criteria | 0 | 0 | 1,080 | 278,460 | 38,789,520 | **39,069,060** |
| `T01b` breaking merges | 0 | 60 | 5,580 | 474,390 | 46,121,040 | **46,601,070** |
| `T01b` merge also refused by George | 0 | 0 | 360 | 54,180 | 7,595,280 | **7,649,820** |
| `T02` spill-forcing merges | 12 | 420 | 16,590 | 877,170 | 62,428,856 | **63,323,048** |
| `T02` blessed by Briggs | 0 | 0 | 0 | 0 | 0 | **0** |

All three artifacts — `findings/T01_exhaustive_n8.json`, `T01b_exhaustive_n8.json`,
`T02_exhaustive_n8.json` — carry `finished_all_sizes: true` and a clean audit
(40 / 10 / 15 rows re-verified, 0 mismatched, 480,793,594 pairs each). `n = 8` cost
1,182 s for `T01`, 612 s for `T01b`, 632 s for `T02`. The stored rows are deduplicated
pattern representatives, not the census itself — the counts above live in the `sweep`
rows, which is why a `--per-n 250` retention budget and 46,601,070 breaking merges are
different numbers describing the same run.

The rates are the interesting part. On chordal graphs with 8 vertices, **75.7 %** of all
non-adjacent pairs are merges Briggs refuses although both `G` and `G/uv` fit in `k`
registers, and **two thirds of those** are refused by George-Appel as well — so on this
family the entire conservative-criterion machinery discards the majority of available
copy elimination, not a rare corner of it. Only **12.9 %** of the refused merges actually
destroy chordality, which is why `T01b` reads as a caveat rather than as the main cost.

The two census kinds differ in scale and both are correct: the constructive mode at
`n = 8` found 983,831 breaking pairs, the labelled mode 46,121,040. The first walks
unlabelled chordal classes with their attachment multiplicities, the second counts each
vertex labelling separately. Every "exact count" claim in this lab is therefore tagged
with the mode that produced it.

Smallest witnesses:

```
T01   G = 0-2 0-3           (P3 + isolated),  u,v = 0,1   k = 2
      |N(u) u N(v)| = 2 >= k  ->  Briggs refuses, yet chi stays 2.
      George accepts, so this one only costs Briggs.

T01 tier2  G = 0-1 0-2 1-3  (P4),  u,v = 0,3   k = 2
      the two SHIPPED criteria refuse; chi(G/uv) = 2. NOT the whole conservative
      family: both published Briggs forms ACCEPT this merge (see the tier-2 note).

T01b  G = 0-1 0-2 1-3 2-4   (P5),  u,v = 3,4   k = 2
      chi 2 -> 2, chordal 1 -> 0. Fact 2, minimal.
      59 of 60 recorded rows keep chi exactly; the harm is invisible to any
      chromatic-number test. One row (n=7) raises chi 2 -> 3 and breaks
      chordality at the same time.

T02   G = 0-1 0-2 1-3       (P4),  u,v = 2,3   k = chi(G) = 2
      chi(G/uv) = 3 > 2 -> at 2 registers a spill is unavoidable.
      Briggs blessed 0 of 288 recorded rows (and 0 of 1,716,978 exact pairs).
```

The T02 shape is worth dwelling on: the *same* graph `P4` is the minimal witness
for T01 tier 2 and for T02, with different pairs. On a path of four vertices,
one non-edge is a free merge the shipped criteria refuse by mistake, and another
non-edge is a merge they must refuse because it genuinely costs a register.
Re-checked against the oracle on this exact graph: the shipped size rule refuses
**both** (`|N(u) ∪ N(v)| = 2 >= k` either way), so at this size it carries no
signal about which is which — while Briggs *as published* does separate them,
accepting the free pair and refusing the spill-forcing one, and George runs the
other way, accepting the spill-forcing pair and refusing the free one. T01 says
the shipped test is too careful; T02 says carefulness of that particular shape
buys nothing.

`max_delta_chi = 1` across every recorded T02 row, and `max_spill_after = 1`:
within the swept range a coalescing of a non-edge never raises `chi` by more than
one on a chordal graph, so a single merge costs at most one register. That is an
observation about the swept range, not a proved bound. A note against an earlier
draft here: the 10 rows out of 288 where George *also refuses* a spill-forcing
merge were described as George being sound in the sample. It is not — the same
288 rows contain **278** George-blessed spill-forcing merges, and the exact sweep
gives `28,375,256` of them at `n = 8`. Refusing sometimes is not a safety
property; blessing a forced spill is a soundness failure, and George commits it at
every even size.

### T03: what a budgeted annealer is actually worth

`solvers/qubo_regalloc.py` builds one-hot colouring penalties
(`P` per violated constraint), optional per-vertex spill columns with a positive
cost (`+SPILL_WEIGHT`, so spilling is *paid for*), optional pin/merge clauses,
and hands the QUBO to `qbsolve --json`. Decoded solutions are re-checked in
Python against the raw adjacency — an annealer answer is never trusted from its
reported energy alone.

Findings (`findings/T03_qubo_vs_heuristic.json`, 55 rows on wheels with odd
rims, Mycielski graphs, Petersen, and random graphs):

* first-fit exceeds the exact minimum spill count on **8** rows — so the greedy
  baseline is genuinely beatable, and that is the interesting column;
* the annealer beats first-fit on up to 4 rows (best setting `2000 ms x 64`
  replicas), ties on 43, and *loses* on 8 — an annealer with a small budget is
  not a free upgrade over a greedy heuristic;
* `infeasible = 0` for all three settings, but the reported optimum was
  occasionally one unit above the true one at low replica counts (found while
  cross-checking `Petersen` by brute force), which is why T03 records tallies per
  setting instead of a single "annealer result".

The honest reading: QUBO annealing is usable as a *search heuristic* for
register allocation, and the encoding is cheap (a few hundred binary variables
for `n <= 12`), but any claim about optimality has to be re-derived exactly.

### T04: profile-guided block layout — the encoding with no penalty pits

T03 left one question open: did the annealer lose because annealing is weak, or
because one-hot colouring puts a penalty wall between every pair of states a walk
can visit? **Profile-guided basic-block layout** is the control experiment, and it
is a different shape of problem: the decision is not *which colour* but *which
control transfer stops being a taken branch*, so it wants one binary per edge, not
one per vertex.

Four candidates were on the table (2025-2026 activity in LLVM/MLIR/Cranelift, and
the equality-saturation and scheduling literature): *E-graph extraction* is exactly
a min-cost subtree problem and would be the most natural fit, but its natural QUBO
is e-node-selection with dependency rows, which reintroduces the one-hot shape T03
just lost on; *instruction scheduling* needs a time-slot grid (`n x T` one-hot by
construction); *phase ordering* is a sequence choice with no quadratic structure to
exploit; *block layout* is the one where the binary variable means something
independent — "this edge stops costing a branch" — and where the constraints are
at-most-one rather than exactly-one. The lab also had a draft layout script already,
which made it the cheapest honest A/B against T03.

```
x_e = 1  <=>  edge e = (u,v) is emitted as fall-through (v immediately after u)
cost  =  sum_e f_e * (1 - x_e)      dynamic taken branches: what a layout buys
reward: -f_e * x_e                  diagonal only, no auxiliary columns
penalty: +P * x_i * x_j             only where two transfers cannot both be fall-through
```

`solvers/qubo_layout.py::layout_qubo` has three properties `qubo_regalloc.py` lacks.
`x = 0` everywhere is **legal and unpenalised** (the all-branches-taken layout), so
there is no constraint row that must be satisfied and no infeasible state that is a
local minimum by construction. The constraints are at-most-one, and `P = 2 + 1/64`
is chosen to exceed the largest reward two edges can add together, so a conflict can
never pay for itself. What remains is a *relaxation gap*, not a wall: the QUBO
optimum is a path **cover**, and a cover can contain a cycle, which no layout
realises. That is a decoding problem, and it is where all of the annealer's residual
loss lives — 413 cycle events across 798 answers, 0 conflict events.

Why greedy is beatable here: LLVM's `MachineBlockPlacement` extends a chain along the
heaviest hot successor, and that choice is irrevocable — taking the 0.9 edge out of
`u` spends both `u`'s fall-through slot and `v`'s incoming slot, which kills two
medium-weight edges that would otherwise have chained through `v`. Layout is a global
path-cover problem wearing a local-decision costume, and a walk over the `x` vector
sees the whole cover at once. `x` is therefore *decoded*, not read: a bounded beam
(`BEAM = 6`) branches over skip/displace/cycle-break choices, ranks partial covers by
captured weight, orders the surviving chains with an exact subset DP
(`SPLICE_CAP = 12`), and then runs the same local search the greedy arm gets.
Frequencies are normalised and snapped to a 1/64 grid so that `w/4` — the coupling
qbsolve derives when it maps QUBO to Ising — stays exactly representable in float32;
`quant_grid: 64` is that choice and `float32_rounded_rows: 0` is its evidence. Because the
reward sits on the diagonal (`u == v`), all 798 runs draw qbsolve's *expected* note —
"qubo terms with u==v - treated as the linear term w*x_u" — and that is the only warning
they emit: `rounding_warnings_total: 0` is the counter that separates an accepted
representation from the float32 complaints T03 produced.

Findings (`findings/T04_qubo_vs_layout_greedy.json`, 133 instances over six
CFG-shaped families — chain-of-diamonds, loop nests, switch, short-circuit,
hot/cold, random — `n <= 26` blocks, 3 budgets x 2 seeds = 6 answers each):

| arm (per proved row, of 97) | reaches the optimum | median ms |
|---|---|---|
| greedy, LLVM-shaped, best of 3 starts | 29 / 97 | not timed separately |
| greedy + local search | 69 / 97 | 2.3 (the polish only) |
| greedy + multi-start ILS (4 campaigns x 120 kicks) | 97 / 97 | 1075 |
| anneal + beam repair + LS, 200 ms budget | 94 / 97 | 328 wall / 201 solver |
| anneal + beam repair + LS + top-4, 200 ms budget | **97 / 97** | 328 wall / 201 solver |

The clean claim: **on this encoding the annealer is never infeasible and always
optimal once its top-k candidates are scored, while the shipped-style heuristic is
optimal on 30% of rows and needs 15x more time to reach the same plateau as ILS.**
The paired per-instance statistics agree — against greedy+LS the annealer wins on 48
instances, ties 84, loses 1, mean gain 0.0242 taken-branch weight, sign test
p < 1e-4 — and the wins are structural, not noise: all 6 `hotcold` variants (a hot
chain interrupted by a cold block, where greedy wastes a fall-through slot on the
cold edge), the `short-circuit` chain at k = 6 (mean gain 0.172), and 246 of 570
random answers.

The limits, stated before anyone has to ask:

* **the budget axis is dead weight.** On 132 of 133 instances the answers at 200 ms,
  1 s and 3 s, for both seeds, were *identical* — PT finds this relaxation's ground
  state almost immediately. `best_config: 200x8` is not a preference but the
  observation that 15x more annealing changes nothing. Any "longer helps" claim would
  be unsupported here, and it also means the 798 answers carry only ~133 distinct
  decisions, not 798 samples;
* **against a strong baseline it only ties.** Give the classical side multi-start ILS
  and it is optimal on all 97 proved rows; apply the same ILS to the annealer arm and
  the paired result is 1 win / 131 ties / 1 loss, mean -0.0004, p = 1.0. The friendlier
  encoding buys parity with a tuned classical pipeline, not a new best algorithm;
* **`deterministic: false`** is qbsolve's own report, because the run is budget-driven
  rather than `rounds`-driven, and 2 of 798 answers overran their own runtime budget
  (one at 7.6 s against a 3 s budget). The wall-clock numbers above include process
  startup, which is why a 200 ms budget costs 328 ms of wall;
* **36 of 133 rows have no proved optimum**, so against those the comparison is with
  the best value any arm found, which `exact_source` records per row.

Exactness is three-legged and it earned its keep: Held-Karp over `2^n * n^2` layout
states with the entry block pinned (`n <= 15`), all permutations for `n <= 8`
(15 rows, 0 disagreements), and a Z3 model of the ordering polytope — `pos` as
distinct integers, `x_e <-> pos[v] = pos[u] + 1`, weights scaled to the 64-grid and
reasoned in `Int` — which proves optimality by UNSAT at incumbent+1 and extends the
proved set 28 rows past the DP. Z3 disagreeing on one `n = 10` row is what exposed the
random generator emitting parallel arcs that the DP was *max-ing* instead of *summing*;
the generator canonicalises now, and `arcs_collapsed: 3` is the residue of that fix.

### T04b: the same decisions encoded twice, measured without a solver

`theorems/t04_landscape.py` builds both encodings over **identical variables**: the
soft at-most-one above, and `layout_qubo_onehot`, which adds the
"exactly one successor per block" row that T03 used. `solvers/landscape.py` then
measures the landscape in exact double arithmetic with no solver in the loop — single-flip
hill climbs from random starts, and for each stuck state the cheapest 2-flip that
strictly lowers energy. `bribe` is the headline: (minimum energy over real layouts)
minus (best energy the encoding admits). Positive means the QUBO pays for an infeasible
state.

| metric, 16 instances `n = 9..15` | soft at-most-one | hard exactly-one |
|---|---|---|
| bribe, mean | **0.002** | **0.518** |
| rows with a positive bribe | 1 / 16 | 14 / 16 |
| hill-climb runs ending infeasible | **0 / 96** | **92 / 96** |
| gap to optimum when stuck, mean | 0.84 | 2.72 |
| largest coupling | 2.03 | 6.09 |
| decoder drop, mean | 0.019 | 0.151 |
| mean annealed cost | 4.647 | 4.734 |

`bribe` needs a sound reference, and the first version of this run did not have one:
`legal_min_energy` charged the hard encoding an *extra* `P` for the tail block's
unsatisfiable row, but the encoder already pays for that row through the constant it
drops per row. The DP therefore returned a value above the true minimum. Full
permutation enumeration on the `n <= 8` rows found 6 hard-side disagreements out of 14
(`-8.28125` against `-8.09375` and worse), which is what localised it; removing the
tail correction gives 0 disagreements and moves the headline from 0.543 to 0.518. The
invariant `legal_min_unsound_rows` now guards the direction — a proved legal minimum
above any legal energy the solver actually returned is a bug in the reference, not a
finding — and it reads 0. Nothing else in the table moved, so the effect was a
measurement error of 5% on one column, not a different story.

That is T03's defeat reproduced deliberately inside a single problem with one thing
changed. The row constraint is what manufactures states cheaper than any legal answer,
separated from each other by penalty walls: the hard encoding's bribe is a whole
penalty, 96% of its local optima are infeasible, its hill climbs sit 3x further from
the optimum when they stall, and its answer needs 8x more repair. Both encodings are
*hard* for a bare hill climb — 11/96 and 9/96 runs reach the optimum — so the encodings
do not differ in how easy the walk is, they differ in whether the places the walk gets
stuck are answers at all.

The caveat that keeps this honest: qbsolve's raw output was legal in **both** encodings
(0 of 32 runs illegal), because PT does find the true minimum of the hard QUBO — which
is a cyclic path cover rather than a layout. The penalty pit is not under the annealer.
It is under anyone who hill-climbs, which is what a sampler-free classical heuristic,
or a low-temperature quench, does.

### T04c: is the story in the coefficients? Auditing both encodings structurally

`theorems/t04_encoding_audit.py` runs in 8.5 s and never invokes qbsolve. T04 and T04b
made claims about a landscape; this checks the part of those claims that is a property
of the emitted QUBO, where the answer is exact and does not depend on what a sampler
happened to do. The instance set is identity-matched to the T04 sweep on
`(name, n, m, total_freq)` — 133 rows, 0 mismatches — because an earlier revision ran
the wrong generator seed and still printed "133 instances".

| check | soft at-most-one | hard exactly-one |
|---|---|---|
| nonzero terms / penalty clauses, 133 instances | 6214 / 3188 | 6214 / 3188 |
| identical term support | 133 / 133 rows | 133 / 133 rows |
| coefficients failing float32 exactness (`w`, `w/4`) | 0 / 6214 | 0 / 6214 |
| rows failing penalty dominance `P > 2·max_freq` | 0 / 133 | 0 / 133 |
| tightest penalty margin | 0.03125 | 0.03125 |
| largest single-flip barrier | 2.03125 | 6.09375 |
| largest coefficient dynamic range | 130.0 | 3.0 |
| energy delta of an in-degree-collision flip | **+1.03125 min** | **−1.0 max** |
| DP layout minimum vs full enumeration | 15 / 15 agree | 15 / 15 agree |

Three things fall out.

**The dynamic-range explanation is false.** Soft has a 43x wider spread of coefficient
magnitudes than hard (130 against 3: hard shifts every diagonal by `−P`, so nothing gets
small), and T04b found soft *easier* — 0/96 infeasible hill-climb stops against 92/96.
If roughness came from stiffness of scale, soft would be the hard one.

**One flip's sign is the mechanism, and it differs by exactly `P`.** With `u` claiming
nothing and `v` already heading a claimed edge, adding `e = (u,v)` is illegal either way
and changes the energy by `P − f` under soft, always positive for `f ≤ 1 < P`, and by
`−f` under hard, always negative. A descent that is never paid to enter an infeasible
state cannot stop in one; a descent that is always paid to enter it will. 133/133 rows
in each direction.

**The two encodings fail for different, non-overlapping reasons.** Two infeasible states
are scored against the proved legal minimum on the 74 rows small enough to DP:

* *functional assignment* — every block claims its own heaviest out-edge, the thing a
  naive layout heuristic does without thinking: zero unsatisfied rows, maximum in-degree
  collisions. It beats the best legal layout on **23/74** hard rows (mean 0.9803 below,
  worst **2.7188**, i.e. 1.34 whole penalties) and on **0/74** soft rows. Under hard, the
  pit is not some adversarial corner; it is the state a greedy compiler naturally writes
  down.
* *longest directed cycle* — a length ≥ 3 cycle leaves every block on it with exactly
  one claimed predecessor and one claimed successor, so **no soft clause fires at all**
  (verified: 0 of the 99 instances containing such a cycle trip one): that state's only
  cost is the rewards it forgoes. It beats the legal minimum on **9/52** soft rows (mean
  0.6580, max 0.7656) and **0/52** hard rows — under hard, every block *outside* the cycle
  still owes its exactly-one row, and those penalties are what cancel the gain. This is
  the path-cover relaxation gap, and it is the entire residual loss of the soft encoding:
  99 of 133 instances contain such a cycle, and it is what T04's beam decoder pays for
  with 413 cycle events and 0 conflict events.

The split is not an artifact of which rows got proved. Widening `--dp-cap` grows the
proved set and the counts move together: functional witness below the hard legal minimum
on 16/48, 22/64, 23/74 and 26/87 rows at caps 12, 14, 16, 18, against **0** soft rows at
every cap; cycle witness below the soft minimum on 9 rows at every cap and **0** hard.

Same term support, same variables, same float32 exactness, same penalty margin — so
neither the bribe nor the illegality is an artifact of how the QUBO was spelled to the
solver. Limits: the witness comparison needs a proved legal minimum, so it covers 74 of
133 rows at the shipped `--dp-cap 16` (`logs/T04_encoding_audit_dp12.json` holds the 48-row
cap-12 run), and none of this is a statement about parallel tempering's dynamics, which is
what T04b measures.

---

### T05: adversarial CFGs — how much fall-through production layout really gives up

**The question inverted from T04.** T04 asked how well the annealer solves the
fall-through QUBO and found that it solves it essentially perfectly at 200 ms: no penalty
pits, no float32 rounding, `annealed == exact` almost everywhere. That demotes the QUBO
from contestant to reference and promotes the *heuristic* to the object of study: which
profile-weighted CFG makes a production block layout leave the most fall-through weight on
the table? Everything is billed in T04's ground metric on the same dyadic grid
(`QUANT = 64`), identically for every arm:

```
fall(order) = Σ  f(u,v) · [ pos(v) = pos(u) + 1 ]        loss = (opt − arm) / opt
opt         = max fall over every permutation with the entry block pinned first
```

A fall-through is the edge the execution takes for free — the next instruction address
already *is* the target, so no taken branch, no fetched target block, no predictor event.
It is the cheapest control transfer a layout can buy, which is why both production
algorithms spend their effort on it.

**Profiles, not bare graphs.** Each instance is a single-entry CFG in one of five
structural modes (`loop`, `diamond`, `ladder`, `irreducible`, `random`); every non-exit
block ends in one `br i1` with exactly two distinct successors, no self-loops, everything
reachable from `entry` and drainable to an exit. Back edges are legal — they are the whole
point, since loops and irreducible regions are where layout decisions interact. Weights
are not sampled: a per-branch taken probability `p(u)` defines a stationary visit vector
solved exactly as a linear system over the CFG, and the result is snapped to `q/64`. The
same integers go out verbatim as LLVM `branch_weights` metadata, so the annealer, the
ports and `llc` are all handed one identical profile — and the snapping never leaves its
budget: worst per-instance flow imbalance over the run is `0.03125`, exactly the `2/64`
ceiling the generator enforces, recorded per row rather than hidden.

**Three arms, and only one of them is production.** `llvm_mbp` and `bolt_ext_tsp` in
`solvers/llvm_bolt_heuristics.py` are reference ports of the published algorithms: MBP as
a priority-class chain walk (builtin > best > fallback-best > fallback-heuristic >
heuristic > bad, `ComparePriority` = lowest class then heaviest edge, loop headers and hot
successors weight-gated so a structural boost cannot outbid a much heavier branch,
best-position chain splicing, entry pinned first); ExtTSP as Newell–Pothier chain merging
over the extended-TSP objective

```
R_ext(order) = Σ f(u,v) · ρ(Δ),    Δ = pos(v) − pos(u)

ρ(1)   = 1.0                  fall-through: free, and the only reward at Δ = 1
ρ(Δ>1) = β · exp(−(Δ−1)/L)    forward jump, decaying with the distance in blocks
ρ(Δ<0) = β · exp(−|Δ|/L)      backward jump (a loop latch taken upwards in memory)

L = 4 blocks   (ext-tsp-distance-factor),  β ∈ {0.0, 0.5, 1.0} reported as sensitivity
```

`β = 0` collapses the model onto pure fall-through, i.e. the objective MBP optimises.
The ports are **models**, and the artifact measures the gap rather than asserting it: over
the 1200 instances carrying both a port verdict and a live measurement, the MBP port claims
more loss than installed `llc` actually incurred on **691** rows, less on **270**, and hits
production's exact number on only **239**. Median gap `live − port = −0.068`, i.e. the port
is typically a little *harder* on the heuristic than the binary is, while the largest
single-row disagreement runs the other way (`+72.9` pp: production lost far more than the
port predicted). A component uncalibrated in both directions cannot carry a worst-case
claim, so the ports are reported as such and every headline number comes from the binary.
`llvm-bolt` / `perf2bolt` are not on this host and there is no network, so **no BOLT claim
is made** — ExtTSP is a published-model port, not a measurement.

**The live result.** `llc -O2` was run **1606** times over the searched CFGs; on every one
of them the machine CFG survived placement intact — all `n` IR blocks still appear exactly
once among the `.LBB0_*: # %name` labels, so the binary optimised the graph that was scored
rather than a folded version of it (0 rows folded, which is the failure that would make the
comparison meaningless). On **892** of those rows production loses fall-through weight
against the DP-proved optimum, worst **91.304 %**. The minimal counterexample is already at
`n = 5`, and it is a reducible, fully structured loop — no irreducible region needed:

```
entry = 0, exit = 3, loop back edges 2→1 and 4→1     (findings/t05_cases/case01_*.ll)

 edge   0→1  0→3  1→3  1→4  2→1  2→3  4→1  4→2
 q/64     1    4    1   64    1    1   63     1

 optimum [0, 3, 1, 4, 2]  captures 0→3 (4) + 1→4 (64) + 4→2 (1) = 69/64
 llc     [0, 3, 4, 2, 1]  captures 0→3 (4) + 2→1 (1) + 4→2 (1) =  6/64   →  91.304 % lost
```

Blocks 1 and 4 *are* the hot cycle — `1→4` carries 64/64 of a visit and its latch `4→1`
carries 63/64 — and production separates them in memory, so it forfeits **both** directions
of the hottest cycle in the function and ends the layout with that block last. It is not
inherited from the input order: the same profile is exported three times, with the blocks
written in RPO order, in the port's order and in the *proved optimal* order, and installed
`llc` returns the identical machine order `[0,3,4,2,1]` from all three files — the layout
decision is the binary's own.

The five exports are not cherry-picked wins. `case01` and `case05` are sibling `n = 5` loops
whose 91.304 % loss `llc` reproduces; `case03` is the `n = 5` diamond where ExtTSP is the arm
that hurts (59.627 % at β = 1.0, 0.0 at β ∈ {0, 0.5} — the distance-decay term is what buys
the loss, which is why the β grid is reported); `case04` (98.4 % RPO / 33.2 % MBP) and
`case02` (95.6 % on a 6-block random CFG) are the honest disagreements — the ports lose
heavily there and `llc` loses nothing. Those ship in the same directory as the wins so the
disagreement is readable in the files instead of being summarised away.

**Certification and audit.** All **2538** evaluated rows carry a Held-Karp subset-DP
optimum (`--dp-cap 14`, 100 % proved), the exported cases additionally by full enumeration
and by Z3 over the ordering polytope in integer grid units, with the negative control
(`∃ order ≥ opt+1`) *refuted* so the proof cannot be vacuous. `t05_audit.py` then re-derives
the exported claims from the artifact alone, without the search code: re-enumerates the
optimum, re-parses each `.ll`, checks the emitted `branch_weights` equal the scored `q/64`
profile exactly, re-runs `opt -verify` / `llvm-as` (15/15 valid) and `llc -O2` twice for
determinism and machine-CFG intactness, and recomputes the loss — **558 checks, 0 failures**
(`findings/T05_audit_report.json`). The artifact also carries what the search re-derived
about itself: `audit.reverified = 10` (5 brute force + 5 Z3 against the DP answer),
`audit.mismatched = 0`, 15/15 emitted files valid, 15/15 machine CFGs intact.
The same qbsolve annealed layout reaches the proved optimum on **5/5** exported cases, and
greedy+ILS on **5/5**, so the loss belongs to the layout heuristics and not to the solver.

Live coverage is budget-bound: the screen walks sizes upward, so `llc` measurements exist
for `n = 5..8` only (`n=5` 180/438 rows losing, `n=6` 513/867, `n=7` 115/176, `n=8` 84/125).
`n = 9..14` are **unmeasured by the binary**, not clean — there the artifact reports the
ports only, and the port worst cases at those sizes (up to 96.519 %) must be read as
model output. Per-mode the ports lose in every shape (worst: random 96.5 %, irreducible
96.4 %, ladder 91.4 %, diamond 91.0 %, loop 90.9 %), so nothing here depends on a trick
structure. Minimality is over the searched population, not over all CFGs.

```bash
# reproduce (first pass is deliberately capped at ~4 min of search + 90 s of llc)
../.z3env/bin/python theorems/t05_adversarial_cfg.py --selfcheck
../.z3env/bin/python theorems/t05_adversarial_cfg.py --time-budget 240 \
    --sizes 5,6,7,8,9,10,11,12,13,14 --dp-cap 14 --live-secs 90 --live-screen 1200 --cases 5
../.z3env/bin/python theorems/t05_audit.py --json          # 558 checks -> T05_audit_report.json
../.z3env/bin/python registry_build.py
```

---

## Lean

`lean/RegAlloc.lean` is core-Lean only (no Mathlib) and mirrors the C bitmask
representation: `adj : Nat -> Nat` with `edge i j := Nat.testBit (adj i) j`.
Definitions are executable and total by fuel, so everything is checked by
`decide` / `native_decide` rather than assumed:

* `contract` (with the `renMerge` relabelling that keeps `min(u,v)`),
  `deleteVertex`, `colorable`, `isChordal` (fuelled PEO search),
  `briggsOk`, `georgeOk`, `degUnion`;
* `allGraphs n` / `chordalPreserved n`: **`chordalPreserved 4` is true** —
  through 4 vertices no coalescing destroys chordality, so `T01b`'s minimal
  witness at `n = 5` is exactly the threshold. The C exhaustive labelled-graph
  census agrees rather than merely failing to contradict it, and pushes the
  boundary up: 0 breaking merges among the 61 chordal graphs on 4 vertices, 60
  among 822 on 5, 5,580 among 18,154 on 6, 474,390 among 617,675 on 7 and
  46,121,040 among 30,888,596 on 8 — every labelled graph examined, not a
  generator image, so `n = 5` is minimal over all graphs and not just over the
  classes the generator happens to emit;
* `briggsSafe 4 5` by `decide`: on every graph with `n <= 4` and every budget
  `k <= 5`, a Briggs-accepted merge keeps the graph `k`-colourable — Lemma 1 at
  finite scope, and the reason `T02` never reports a Briggs-blessed witness;
* the `P5 -> C4` counterexample stated as a decidable proposition, plus the
  `C5` lemmas showing that deleting a vertex is not the same as merging one;
* a `Claim` / `checkClaim` interface that recomputes, from an edge list alone,
  every number an artifact claims about one merge;
* `omega` by enumerating all `2^n` vertex subsets, `chi` by searching colour
  vectors, and `perfectAgrees n` — chordal implies `chi = omega` — decided true
  for `n = 4` by `decide` and `n = 5` by `native_decide`. Neither Lean definition
  mentions the other, so this is the kernel checking the same statement the
  `n > 8` sweeps rely on, at a size where it can enumerate everything;
* `perfectTight n` — chordal implies `omega` colours suffice and `omega - 1` do
  not — and `hasCliqueOfSize`, which stops `omega` from being a number nothing
  attains;
* the merged tree `0-1 0-2 0-3 1-4 2-5` with `4` and `5` identified: not chordal,
  yet `chi = omega = 2`. The witness that a chordality break can be invisible to
  a purely chromatic test, which is why `T01b` tracks it separately.

`crosscheck.py` feeds artifact rows through that interface:

```sh
cd compiler_lab/lean && python3 crosscheck.py --max-n 6 --limit 40
```

The value of this step is procedure independence, not extra assurance: the C
oracle answers colourability through `omega` and a PEO, the Lean `chi` searches
colour vectors. `checkClaim` also re-asserts the Lemma 1 bound row by row.

The harness was negative-controlled before being believed: ten deliberately
corrupted rows (flipped `chi`, chordality, and each criterion bit; an adjacent
pair; `u == v`; an out-of-range index; a wrong edge list) are all rejected by
Lean, while the true rows pass. A cross-check that only ever prints
"ALL AGREED" is not evidence of anything.

What Lean does **not** do: it verifies no property of the C code. There is no
extraction, no refinement proof. Lean agrees with the oracle on the checked
range; that is a strong bug-hunting argument and nothing more.

---

## Verification

| check | command | outcome |
|---|---|---|
| differential | `python3 oracles/test_regalloc.py --level full --json findings/V00_differential.json` | 6,628,964 comparisons on the `1.4` build, **0 mismatches** vs the naive Python reference (chordality, `omega`, `chi`, contraction, both criteria, exact spill, verdicts, canon, generator, error paths; the task-3 loop added 347,913 of those checks over the `1.2` run) |
| exhaustive census | `cr_scan(mode=exhaustive, n <= 8)` | over **every labelled graph**, not a generator sample: `complete: true` at **every** size `n = 1..8`, chordal graphs 8 / 61 / 822 / 18,154 / 617,675 / **30,888,596** at `n = 3..8`, chordality-breaking merges 0 / 0 / 60 / 5,580 / 474,390 / **46,121,040**, spill-forcing merges 12 / 420 / 16,590 / 877,170 / **62,428,856** with **Briggs-blessed 0** at every size; the naive Python reference reproduces every count exhaustively through `n = 6` and on random draws at `n = 7,8`, the independent C census and OEIS A058862 carry the total to `n = 8`, and the Lean cross-check re-derives the rows these censuses stored. `n = 8` = 2^28 graphs cost 1,182 s (`T01`), 612 s (`T01b`), 632 s (`T02`) |
| independent re-count | `oracles/chordal_census.c`, `oracles/oracle_census.c`, `python3 theorems/c00_independent_census.py --collect logs` | chordality written three more times sharing **no code** with the oracle — `A` the subset DP “has a simplicial vertex whose deletion is chordal”, `B` LexBFS with set labels, `C` the cardinality labels `1.3` carried — over *every* labelled graph: at `n = 8` all three give **30,888,596** with `disagree = 0` in 1,739 s, and the production oracle re-counted the same 2^28 graphs under `1.4` to the same number in 255 s. `findings/C00_independent_census.json` (status `complete`, contiguous agreement to `n = 8`) |
| external controls | OEIS A058862 · A007134 · A048193 | nothing in this repository agrees with itself by construction, so the census is checked against published mathematics: labelled chordal graphs `n = 1..8` = 1, 2, 8, 61, 822, 18,154, 617,675, 30,888,596 (A058862); the same enumeration with a trailing `conn` argument counts the *connected* ones = 1, 1, 4, 35, 541, 13,302, 489,287, 25,864,897 (A007134); `mode U` runs Burnside's lemma over the same graphs and returns the *unlabelled* classes = 1, 2, 4, 10, 27, 94, 393, 2,119 (A048193). 8 sizes match all three. `findings/C01_oeis_control.json` and `logs/oeis_control_fetch.log` record the retrieval, not just the claim |
| external control, live | `python3 oracles/oeis_control.py --json findings/C01_oeis_control.json` | the three sequences above are transcribed literals in the census script, and a literal is the one thing no internal cross-check can catch, so they are re-fetched from `oeis.org` and compared: A058862 18 terms, A007134 18 terms, A048193 20 terms (pages as of 2026-07-11), **28** pinned-literal comparisons and **24** measured-column comparisons, all matching. The script adds a check that enumerates nothing at all: labelled structures are sets of connected ones, so `A(x) = exp(C(x))` gives `a(n) = (1/n) * sum_k k * binom(n,k) * c(k) * a(n-k)`; run on the census' **own** connected column it reproduces its **own** labelled column at all 8 sizes — two columns measured by different code paths, agreeing through a theorem. Run backwards the identity also **predicts** a term the lab never enumerated: from measured `a(1..8)`, `c(1..8)` and the published `a(9)` it returns `c(9) = 1,910,753,782`, which is A007134(9). Forward targets are recorded for whoever extends the census: A058862 `n = 9..12` = 2192816760, 215488096587, 28791414081916, 5165908492061926. Status `complete`; with no route it degrades to `partial` and keeps only the structural leg, so the lab stays reproducible offline |
| sampling control | `python3 oracles/sampling_control.py --samples 200000 --json findings/V01_sampling_control.json` | an earlier throwaway version of this control “refuted” the `n = 8` census: it measured 23.8% of random graphs chordal where the census and A058862 say 11.5%, at `z = +129`. The generator was wrong, not the predicate — it filled only the upper triangle, so every test saw about half the edges. This version pins the drawing and reports both halves of the story on the same 200,000 graphs: mirrored, the oracle, the cardinality search and set-label LexBFS each find **22839** chordal (`0.114195 ± 0.000711`, `z = -1.2` from the exact `0.115069`) with **0** pairwise disagreements; the deliberately broken upper-only drawing finds 47603 (`0.238015`, `z = +129.1`) and is never merged into the agreement test. Status `complete` |
| generator coverage | `cr_certify(n)`, `n = 1..7` | every unlabelled chordal class hit: 1, 2, 4, 10, 27, 94, **393** classes; 0 non-chordal leaves, 0 spurious classes; and the unlabelled count is reproduced independently at `n = 8` (= 2,119) by Burnside's lemma rather than by canonical forms |
| criteria audit | `oracles/criteria_audit.c`, `python3 theorems/c02_criteria_audit.py`, `python3 theorems/tier2_smallest.py` | settles what the naming confusion left open, over **every** labelled chordal graph to `n = 8` (`473,641,028` pairs at the top size, `exit 0`, `predicate_mismatch = 0` throughout): the containments `size <= simplified <= full` hold with `size_bless_simpl_refuse = size_bless_full_refuse = simpl_bless_full_refuse = 0`, both are proper, and George is incomparable with all three in both directions. It also reproduces the published sweeps from its own columns — `hits_size` = T01 hits and `t02_forced` = T02 hits at every size, **56/56** cross-checks equal — so it is demonstrably the same predicate under test. All three Briggs forms bless **0** of the `62,428,856` spill-forcing merges at `n = 8`; George blesses **28,375,256**. The `tier2_blessed_*` columns then refute the file's own earlier wording (see the tier-2 note above). `findings/C02_criteria_audit.json`, status `complete`, with the `ctypes` walk in `findings/TIER2_smallest.json` agreeing on 10/10 shared columns |
| one term further | `oracles/chordal_census.c 9`, `oracles/oracle_census.c 9`, `python3 theorems/c03_nine_term.py` | the census pushed to `n = 9` = `2^36` = **68,719,476,736** graphs, seven shards each, partition verified exact. Independent mode `B` gives **2,192,816,760** labelled chordal graphs = A058862(9); the same run with `conn` gives **1,910,753,782** connected ones = A007134(9) = the number C01's EGF inversion had predicted before any `n = 9` graph was ever enumerated; and the shipped `cr_chordal`, re-counting the same `2^36` graphs through the production library, returns **2,192,816,760** and matches the independent classifier on **all 7 shards** individually. `A(x) = exp(C(x))` now holds at `n = 9` measured both ways, and `a(9)` is confirmed without consulting the OEIS at all. `findings/C03_nine_term.json`, status `complete`, 0 problems; C00 stays canonical at `n <= 8` so the earlier evidence chain is not rewritten |
| published `1.3` artifacts under `1.4` | `python3 theorems/c00_independent_census.py --collect logs --rerun …` ×3 | re-sweeping under `1.4` leaves **no published column moved**: the T01b census matches over all 8 sizes × 6 count columns, and T01 and T02 match over `n = 1..6` (hits, tier2 hits, chordality-breaking pairs and the T02-only `briggs_blessed_hits`) — **114 column comparisons, none differing**. All **120 witness rows** stored in `T01`/`T01b`/`T02` at `n = 7,8` re-certify against the `1.4` oracle with **0 mismatches**, so the exhaustive artifacts keep their `1.3` numbers and carry an `oracle_compat` note instead of being regenerated. Row *counts* are not evidence either way: T01b stored 10 rows and its re-sweep 28 because the retention schedules differ (`cap 4096`/`slice 3600`/`budget 5400` vs `cap 20000`/`slice 3`/`budget 0`), while T01 and T02, re-run with the published schedule, reproduced 40 and 15 rows exactly — which is why the artifact records both param blocks beside the comparison |
| memory safety | `python3 oracles/guard_check.py -v` | 12 cases, **0 faults** — output buffers `mmap`ed so they end at a `PROT_NONE` guard page, each case run in a forked child |
| leaks | RSS probe over 24 scans + 200,000 primitive calls | **0 kB growth**, 1 thread, 5 fds |
| formal | `cd lean && lake build` | builds; all `decide` examples accepted |
| cross-check | `python3 lean/crosscheck.py --max-n 6 --limit 50` | **323 rows over 12 artifacts, 0 rejected**: every stored witness with `n <= 6` from *all* `T01*` / `T02*` artifacts — canonical, deep `n=12`, deep `n=13`, the native `1.3` task-3 stream, and all four exhaustive labelled censuses — re-derived inside Lean by a different procedure than the C oracle used; `findings/crosscheck_summary.json` is what `registry_build.py` quotes. `DEFAULT_ARTIFACTS` now names all twelve — it used to be two, so a plain run silently wrote a 78-row summary that read like the real one |
| cross-check ceiling | same command at `--max-n 9` over 578 rows | **did not finish in 900 s** (`native_decide` blows up on `chi` at `n = 9`); the `n = 9` rows are therefore spread-sampled in the artifact but not Lean-checked |
| perfect-graph shortcut | `python3 oracles/test_perfect_shortcut.py --max-n 16 --samples 200 --pairs 6 --json findings/perfect_shortcut.json` | 21 s, **15,354 graphs at n = 9..16 with 0 failures**: `chi = omega` re-established on every chordal sample by `cr_min_spill` bisection (1..257 search nodes, mean 52), by an explicitly verified PEO colouring, and by pure-Python backtracking on 8,979 graphs up to n = 12; `cr_maxclique`'s value reproduced subset by subset |

`build_sanitized.sh` exists but **does not work on this host**: the promoted
clang has no sanitizer runtime (`libclang_rt.asan_static.a` is absent), so ASan
and UBSan are unavailable here. The guard-page harness is the substitute, and it
catches exactly the class of bug the oracle could realistically have — writing
past a caller-owned buffer — while the no-heap design removes the rest. The
guard cases are deliberately tight (buffer sized to the contract, exact `chi`,
`cap` boundaries, `n = 25` rejection), not generous.

Two guard-page findings were real test bugs rather than oracle bugs, and are
worth repeating because they are easy to get wrong here: `C12` and `C14` are
*even* cycles with `chi = 2`, so they cannot witness a 3-colour requirement
(`C13` can), and first-fit on a star is order-independent — a Grundy ordering is
only visible on a path (`P4`, order `3,0,1,2` → 3 colours while `chi = 2`).

**`1.4` fixed a mislabelled algorithm, not a wrong count.** `cr_lexbsf` kept, per
unnumbered vertex, the *number* of already-numbered neighbours and picked the largest;
that is maximum **cardinality** search (Farber 1983), which characterises *strongly*
chordal graphs. LexBFS (Rose–Tarjan–Lueker 1976) keeps the **set**. The distinction is
not cosmetic: an MCS ordering of a merely chordal graph is not guaranteed to be a PEO,
so `cr_chordal`'s verdict on chordal graphs rested on an empirical accident rather than
on a theorem. `1.4` carries sets. Nothing else moved, and the accident turned out to be
harmless in every way this machine can measure: over all 2^28 graphs at `n = 8` the
cardinality rule and the set rule select the same 30,888,596 chordal graphs; an
exhaustive search over *every* tie-break of cardinality search on *every* chordal graph
up to `n = 7` (617,675 of them) found no run producing a non-PEO; 120,000
chordal-by-construction graphs at each of `n = 8..14` found none either; and the
standard candidate witness (the net / sun) returned a PEO under all six orderings.
So `1.4` is justified as *method*, and its safety is measured rather than assumed:
the re-count is in `findings/C00_independent_census.json`, whose `oracle_rerun` section
lines published columns up against `1.4` re-sweeps of all three censuses — 114 column
comparisons over `n = 1..8` (T01b) and `n = 1..6` (T01, T02), none differing — and re-derives
all 120 stored witness rows under the new build.

**A sampling check that disagreed with the census by 129 standard errors was the check's
bug.** An
independent Python control drawn from 2·10^5 random graphs on 8 vertices and testing
chordality with a maximum *cardinality* search reported 23.80% chordal against the exact
census's 11.5069% — `z = +129.1`, which reads as a refutation of a 2^28-graph enumeration.
It was not: the throwaway generator filled only the upper triangle of its adjacency matrix,
so the edge `(i,j)` existed in one direction only, its search saw roughly half the edges,
and the graphs it tested were sparser — hence more often chordal — than the ones it claimed
to be sampling. Redrawing the *same* predicate over *mirrored* edges, the oracle, the
cardinality search and set-label LexBFS agree with each other on every one of the 200,000
graphs and land at `11.42% ± 0.07%` against the exact `11.5069%` (`z = −1.2`): the
disagreement was entirely in the drawing, not in the predicate. The rule that came out of
it: when an approximate check contradicts an exact one, the first question is whether the
approximate check measures what it claims, and the way to ask it is to make the two agree
or disagree on a construction both can see — not to argue about which of the two is more
likely to be right. `logs/mcs_sanity.log` is that experiment, and
`oracles/sampling_control.py` + `findings/V01_sampling_control.json` are the same
experiment as a permanent control: the drawing is pinned, the broken construction is
kept beside it and labelled broken, and the mirrored numbers are compared against the
exact fraction read from `findings/C00_independent_census.json` rather than against a
constant typed into the script.

**A transcribed constant is the one thing an internal cross-check cannot see.** The
three OEIS sequences above sat in the census script as literal lists, and every leg of
the audit — C against Python, C against three more C implementations, Lean against the
artifacts — reads the same enumerations, so a mistyped `30,888,596` would have been
corroborated by nothing but itself. `oracles/oeis_control.py` fetches A058862, A007134
and A048193 from `oeis.org` and compares the retrieved terms both to those literals
(28 comparisons) and to the census' measured columns (24 comparisons); all match, and
`findings/C01_oeis_control.json` records the sequence names, offsets, revision dates and
the reference the entries cite — Wormald, *Counting labeled chordal graphs*, Graphs
Combin. 1 (1985) 193–200. It then runs a leg that enumerates nothing: labelled structures
are sets of connected ones, so `A(x) = exp(C(x))` and
`a(n) = (1/n) · Σ_k k · binom(n,k) · c(k) · a(n−k)`. Fed the census' **own** connected
column, that recurrence reproduces the census' **own** labelled column at `n = 1..8` — two
numbers produced by different code paths, agreeing through a theorem instead of through
shared source. Inverted, the same identity is a prediction: fed the measured `a(1..8)` and
`c(1..8)` plus the single published `a(9)`, it returns `c(9) = 1,910,753,782`, which is what
A007134 says — the census therefore reaches one term past the last size it enumerated.
Without a route the artifact degrades to `partial` and keeps only the
structural leg, so nothing here quietly depends on being online.

**That "one term past" is no longer a prediction — it has been measured.** `n = 9`
is `2^36 = 68,719,476,736` labelled graphs, sharded seven ways (`nparts` odd, which
is what keeps the enumeration stride from pinning the low edge bits — an even stride
once produced a sample at `z = +123` that looked like a census error and was a drawing
error). Three runs, ~46,000 + ~41,000 + ~65,000 CPU-seconds:

| leg | labelled chordal | connected chordal |
|---|---|---|
| independent classifier, mode `B` (set-label LexBFS, shares no code with the oracle) | **2,192,816,760** | **1,910,753,782** |
| shipped `cr_chordal`, production `.so` | **2,192,816,760** | — |
| OEIS A058862(9) / A007134(9) | 2,192,816,760 | 1,910,753,782 |
| C01's EGF inversion, written down *before* `n = 9` ran | — | 1,910,753,782 |

Every shard of the independent labelled run, the independent connected run and the
production re-count reports the same number for its own slice — **21/21 shard
comparisons, 0 disagreements** — so the three runs agree part-by-part and not merely in
total. The partition is exact (`seen` sums to `2^36`), and the species identity now
holds at `n = 9` measured in both directions: `a(9)` recomputed from the lab's own
connected column, and `c(9)` recomputed from the lab's own labelled column, each
matching the other. `findings/C03_nine_term.json` records it (status `complete`, 0
problems) and deliberately does **not** overwrite `findings/C00_independent_census.json`,
so the canonical `n <= 8` artifact keeps the exact shape it had when V00/V01/C01 were
built against it.

What `n = 9` is *not*: the connected fraction keeps climbing
(`0.574 / 0.658 / 0.733 / 0.792 / 0.837 / 0.871` at `n = 4..9`), consistent with
Wormald's asymptotic that almost all chordal graphs are connected, but that is a
trend in six numbers, not a proof. The Lean leg still stops where it stopped.

**`cr_chi_leq` is not an independent witness of the shortcut.** The first version
of the `n > 8` test used it as exactly that: "exact `k`-colourability, so it
cannot know about chordality". It does know. Its second line is

```c
if (cr_chordal(adj, n, 0) == 1) return cr_maxclique(adj, n) <= k;   /* perfect */
```

so on a chordal graph it returns the shortcut's own answer and never reaches the
colouring search. The tell was the search-node counter: 0 nodes on all 3,200
chordal samples, against 6, 8, 10 and 12 nodes for the odd-wheel control that
same call spent refusing a false `chi = omega`. A test built on it would have
passed forever while proving nothing. `cr_min_spill` was used instead — its
branch and bound has no `cr_chordal` call in it at all — and the artifact now
records `spill_nodes_mean` precisely so that a future run returning 0 everywhere
is visibly suspicious.

Two facts from that run are worth keeping together. The **negative controls** are
what make the pass mean anything: on odd wheels W6/W8/W10/W12, where `chi = 3`
against `omega = 2`, leg B and leg C both refuse the false equality (6, 8, 10, 12
min_spill nodes; 28, 40, 52, 64 Python nodes). Without that, "0 failures" on
graphs whose shortcut was never really tested would look identical. And of the
12,154 sampled merges, **891 (7.3%) produced a non-chordal graph** — the T01b
phenomenon appearing above the census at essentially the same rate the exhaustive
n <= 7 census measured — so `chi = omega` was confirmed on graphs where chordality
survived the merge, while the ones that broke it are exactly the cases the shortcut
would have silently mis-handled.

---

## Extending the lab

**Add a theorem (the usual case).**

1. Write the predicate as a C function in a *new* oracle file, or add a `task`
   constant here if it is about interference graphs. Keep the oracle free of
   allocation, of I/O, and of anything from beyond `<stdint.h>`, `<stdbool.h>`,
   `<time.h>`, `<string.h>`.
2. Add the reverse direction to `test_regalloc.py`: a naive Python version of the
   same function, compared over the generator *and* over exhaustive small
   graphs, including the error paths. Do not add a theorem script before this
   passes — the whole value of the lab is that the reference is embarrassingly
   dumb and the oracle is fast.
3. Copy `theorems/t02_aggressive_spill.py` as a template: `argparse` with
   `--max-n --time-budget --resume --findings --cap --top`, a `Budget`,
   `new_doc`/`save` from `lablib`, and `reverify(...)` with your `TASK` id.
   Return the artifact, don't print it.
4. Register it in `registry.json`. Keep `predicate` in the artifact's own words:
   a reader must be able to tell what was searched without opening the script.
5. Add a `CrWitness`-shaped row only if the C side can fill it; `lablib` mirrors
   struct fields into JSON one-for-one, so a new C field means updating
   `regalloc.py`, `test_regalloc.py`, and `lablib.witness_dict` in the same
   commit. Field *order* must match the C struct exactly — ctypes will not
   detect a mismatch, it will silently read the wrong integers. `test_regalloc.py`
   and `guard_check.py` are what catch that.

**Add a new graph family** (for T03-style work): generate adjacency masks in
Python, hand them to the oracle, and record `omega`/`chi` in the row so a reader
can tell a hard instance from an easy one. Wheels need odd rims, Mycielski needs
the iterated construction — triangle-free with large `chi` is the point.

**Add a new solver backend**: `solvers/qubo_regalloc.py` shows the pattern —
serialise to JSON, spawn the binary, parse, then *re-verify the decoded answer
independently in Python*. Never report a solver's self-declared energy as ground
truth; the reported value can be optimistic or the returned `best_x` can be
short, which the code flags as `short_x` rather than silently padding.

**Choose an encoding before you choose a budget.** `solvers/qubo_layout.py` shows
the other pattern: variables that each mean one self-contained thing, constraints
as at-most-one, and the all-zero assignment left legal, so the penalty constant
`P` never has to exceed the reward it cancels. Two invariants make that auditable
rather than a matter of taste — `penalty_dominates_conflict` per row, and the
float32 check that every coefficient divided by 4 is exact on the chosen
`quant_grid`. T04b exists to measure what happens if you break the rule and add an
exactly-one row to the same variables: `illegal_local_optima` goes from 0/96 to
92/96 and a 0.52 bribe appears. T04c is the control on that measurement — same term
support, same margin, opposite sign on one flip, so the difference is attributable to
the constraint shape and not to scale. The same generator run through
`solvers/qubo_regalloc.py`-style one-hot encoding is the T03 result.

---

## Deeper sweeps (`n = 12..14`)

Sizes above `n = 9` cannot be censused, and this is now measured rather than
extrapolated. Two `--max-n 12 --time-budget 1500` probes ran to their budgets, once
per task, over the same deterministic constructive enumeration (so their per-size
graph counts agree exactly — 62,973 / 1,402,792 / 41,946,319):

| size | graphs (chordal) | non-adjacent pairs | T02 wall time | T01 wall time |
|---|---|---|---|---|
| 7 | 62,973 | 759,603 | 1.3 s | 1.04 s |
| 8 | 1,402,792 | 22,721,583 | 17.5 s | 35.5 s |
| 9 | 41,946,319 | 876,152,281 | 793.6 s | cut at 1,452 s, 40.2 M graphs (96% of the size) |
| 10 | >23.8 M (not finished) | 790,016,160 examined | 674.8 s and still incomplete | never entered |

That is **~30x per vertex in graphs and ~37x in pairs** (`n = 7 -> 8` was 22x and
29x, so the growth factor is itself growing). Extrapolating the census sizes —
62,973 / 1,402,792 / 41,946,319 graphs — `n = 10` is ~10^9 graphs and ~3 x 10^10
pairs, `n = 12` is ~10^12 graphs and ~10^14 pairs. At the measured throughput
(1.17 M pairs/s for T02, 0.58 M pairs/s for T01, single-threaded), one `n = 10`
census is hours and one `n = 12` census is years. T02 got through 23.8 M of the
`n = 10` graphs — on the order of 2% of the size — in 675 s. Censusing at `n >= 11`
is out of reach on any machine of this class. The interesting knobs above `n = 9`
are therefore `--first-hit-stop`, `--kmin` and `--kmax` — bound the *question* — plus
a bounded, resumable probe shape: `--time-budget` caps the whole run, `--resume`
keeps whatever a previous run certified, and the sweep row records `complete: false`
so nobody mistakes the result for a census.

Note the difference between the two slice flags, because only one of them was there
to begin with: `--slice` is a **floor** (the minimum seconds a size is guaranteed,
so a nearly-exhausted budget still lets `n` be attempted), while `--slice-cap` is a
**ceiling** on what one size may eat. Without a ceiling the biggest size consumes the
entire remaining budget and you never see the next one — which is exactly how the
T01 probe below died at `n = 9`. A capped probe trades depth for reach:

```sh
cd compiler_lab

# T01: existence of Briggs false negatives at large n, resumable.
# --slice-cap is what makes the run reach past its wall: 120 s per size, so a
# 1800 s budget walks from n=1 to n=12 with partial rows at the far end instead of
# drowning in n=9. Run the line repeatedly; each pass extends the artifact.
python3 theorems/t01_briggs_false_negatives.py --max-n 12 --resume \
        --slice-cap 120 --time-budget 1800 --cap 4096 --per-n 200 \
        --findings findings/T01_deep_n12.json

# n = 13 and n = 14 are only reachable as capped probes; the per-size ceiling has
# to grow or the scan examines almost nothing. 2 % of n = 10 took 675 s, so a
# 20-minute ceiling there is still only a rounding error - record it as such.
python3 theorems/t01_briggs_false_negatives.py --max-n 13 --resume \
        --slice-cap 1200 --time-budget 7200 --cap 4096 --per-n 200 \
        --findings findings/T01_deep_n13.json

python3 theorems/t01_briggs_false_negatives.py --max-n 14 --resume \
        --slice-cap 1200 --time-budget 7200 --cap 4096 --per-n 200 \
        --findings findings/T01_deep_n14.json

# T01 tier 2 (both criteria refuse). The client-side filter forces buffer
# escalation, so the per-size cost is much higher than the plain T01 probe:
# give it a long budget and expect `prefix_only: true` above n = 7.
python3 theorems/t01_briggs_false_negatives.py --both-reject --max-n 12 --resume \
        --slice 20 --slice-cap 300 --time-budget 3600 --cap 1024 --per-n 64 \
        --findings findings/T01_tier2.json

# T01b: chordality-breaking merges. Since oracle 1.3 `--breaks-chordal` scans
# task 3 directly instead of filtering T01 hits in the client, which is what made
# the exact census reach n = 8 and the probe reach n = 12 in 15 minutes. The
# canonical n <= 9 artifact predates 1.3 and stopped at a prefix of n = 7; it is
# left as it is rather than rewritten by the newer, stronger run.
python3 theorems/t01_briggs_false_negatives.py --breaks-chordal --max-n 12 --resume \
        --slice 30 --slice-cap 90 --time-budget 900 --cap 4096 --per-n 200 \
        --findings findings/T01b_deep_n12.json

# The same predicate over ALL labelled graphs rather than the constructive
# generator: n <= 7 costs seconds, n = 8 (2^28 graphs) took 612 s here, and up to
# n = 8 the canonical marks are exact, so "no new pattern" is certified at these
# sizes in a way no deep probe can manage.
python3 theorems/t01_briggs_false_negatives.py --breaks-chordal --mode exhaustive \
        --max-n 8 --slice 600 --slice-cap 3000 --time-budget 5400 --cap 4096 --per-n 250 \
        --findings findings/T01b_exhaustive_n8.json

# The plain T01 census is the expensive one: 358,319,920 of its n = 8 pairs are hits,
# and every hit pays for the George test and the union-neighbourhood degree on top.
# n = 8 needed 1,182 s; the slice-cap only matters if you push to n = 9.
python3 theorems/t01_briggs_false_negatives.py --mode exhaustive \
        --max-n 8 --slice 7200 --slice-cap 7200 --time-budget 14400 --cap 4096 --per-n 250 \
        --findings findings/T01_exhaustive_n8.json

# T02 labelled census: the per-witness exact min-spill dominates, so --spill-slice
# stays small; n = 8 took 632 s and is what makes "Briggs blessed 0 of 62,428,856
# spill-forcing merges" an exact statement rather than a sample.
python3 theorems/t02_aggressive_spill.py --mode exhaustive \
        --max-n 8 --slice 7200 --slice-cap 7200 --spill-slice 0.5 --time-budget 14400 \
        --cap 4096 --per-n 250 --findings findings/T02_exhaustive_n8.json

# T02: spill-forcing merges. The exact min-spill per witness dominates the cost,
# so keep --spill-slice small. This is the run that finished n = 9 outright.
python3 theorems/t02_aggressive_spill.py --max-n 12 --resume \
        --slice-cap 600 --spill-slice 0.5 --time-budget 3600 --cap 4096 --per-n 200 \
        --findings findings/T02_deep_n12.json

# T03 is instance-driven, not size-driven: go deeper by widening the families
# and the annealer points, and re-run the whole grid (it takes seconds).
python3 theorems/t03_qubo_vs_heuristic.py --max-n 14 --nrand 8 --density 0.5 \
        --configs 80x8,500x32,2000x64,8000x256 --time-budget 900

# T04 is instance-driven too, and it is the slow theorem in the lab: the cost is
# ILS (4 campaigns per instance) plus the Z3 leg, not the annealer. --max-n 26 with
# 5 random instances per size took 1542 s. Go deeper with --nrand, not with more
# budget: on this encoding 200 ms and 3 s return identical answers.
../.z3env/bin/python theorems/t04_qubo_vs_layout_greedy.py \
        --families diamond,loops,switch,shortcircuit,hotcold,random --max-n 30 \
        --exact-cap 15 --nrand 8 --seeds 2 --configs 200x8,1000x8 --top-k 4 \
        --z3-cap 18 --z3-ms 8000 --ils-iters 200 --time-budget 7200

# T04b is the cheap one (seconds x instances): widen --sizes or --starts. Both
# encodings share variables, so a row where legal_min_energy disagrees with the DP
# over layouts is a bug in one of them, and oracle_mismatches counts exactly that.
# legal_min_unsound_rows counts the other direction: the reference above a legal energy
# the solver actually returned, which is how the double-charged tail row got caught.
python3 theorems/t04_landscape.py --sizes 9,11,13,15,17 --trials 4 --starts 8 --budgets 200

# T04c is the structural half and it costs seconds: no solver, no Z3. --dp-cap is the
# knob, since the witness comparison needs the exact layout minimum and that DP is
# 2^n * n^2 in pure Python - measured here at 0.6 s (cap 12), 2.4 s (14), 8.5 s (16),
# 45 s (18). The enumeration leg is capped at n = 8 by a constant, not a flag, so above
# that the DP is trusted rather than cross-checked; it is the same DP T04 leans on.
python3 theorems/t04_encoding_audit.py            # reproduces the shipped artifact: the
                                                   # defaults ARE it (seed 17, --dp-cap 16)
python3 theorems/t04_encoding_audit.py --max-n 26 --nrand 5 --dp-cap 18   # wider proof set

# Then refresh the index. registry_build.py reads the artifacts, never the
# other way round.
python3 registry_build.py
```

A 20-second demonstration of the difference, run with `--slice-cap 4 --max-n 9`
(`/tmp/t01_slicecap_probe.json`, deliberately not a findings artifact): sizes
`1..7` completed exactly as before, `n = 8` was cut at 4.009 s / 6,595,170 pairs,
and the run then *went on* to `n = 9` (4.011 s, 6,357,680 pairs) and recorded a
witness there. The uncapped T01 probe, given 1,500 s, never saw `n = 10` at all. So
capped rows must be read as "the predicate still fires at this size", never as a
count: `status` is `partial`, `minimality` stays honest because `1..7` completed, and
the audit re-verified all 27 stored rows with 0 mismatches.

Two expectations to hold when reading a deep run:

* a size with `complete: false` gives a **lower bound** on its hit count and says
  nothing at all about pattern coverage — and with `--slice-cap` even the *pairs
  examined* figure is a choice the operator made, not a limit the enumeration
  imposed. The minimality claim for `minimal_n` survives only while every smaller
  size is `complete: true`, which the scripts check and record in
  `summary.minimality`; "search below n = X was not completed" is the failure
  message to look for;
* above `n = 8` the marks are unavailable, so `retained` rows there are an
  arbitrary spread sample, not one-per-pattern; if a deep run matters, the
  follow-up work is a canonical key that scales past `n = 8`
  (`cr_canon_pair64` is currently `n <= 8` by construction of its 64-bit key).

For a *specific* large graph rather than a census, skip the sweep and ask the
oracle about the pair directly. One caveat: the oracle packs adjacency into
`uint32_t`, so `CR_MAXN = 20` is a hard ceiling — a real 64-range interference
graph has to be split into components (each colourable on its own) or screened
in Python first and only then handed over:

```python
import sys; sys.path.insert(0, "compiler_lab/oracles")
from regalloc import Oracle
o = Oracle()
adj = [...]                       # <= 20 uint32 masks, one per live range
rc, w = o.verdict(adj, 0, 7, 1)   # TASK_T01 on the pair (0, 7)
print(rc, w.k, w.chi_g, w.chi_c, w.briggs_g, w.george_g, w.breaks_chordal)
```

## Scope and limitations

* `n <= 20` in the oracle by construction (`uint32_t` masks). Bigger graphs need
  a different representation, not a bigger integer.
* "Complete" means complete *within the enumerated range*, up to isomorphism for
  the constructive mode. `minimal_n = 4` is a statement about all chordal graphs
  on at most 8 vertices, not about all chordal graphs. Two readings of "all": the
  constructive census covers every unlabelled chordal class (`cr_certify`, n <= 7)
  and the exhaustive census covers every labelled graph on n <= 8 (2^28 of them,
  `T01_exhaustive_n8.json`, `T01b_exhaustive_n8.json`, `T02_exhaustive_n8.json`);
  neither quantifies over n = 9 or beyond.
* Chordal interference graphs are the idealised model (SSA form with a
  proper interval structure makes them common). T01b exists precisely because
  the model's nice property is not preserved by the operation allocators apply
  to it.
* T02 witnesses force a spill *given* the pre-colouring budget `k = chi(G)`. Real
  allocators interleave the two, so the spill counts here are lower bounds on
  the damage, not simulations of a register allocator.
* The QUBO results are sensitive to `budget_ms` and replicas. Treat T03 as a
  measurement of a budgeted heuristic, not as a benchmark of an exact method.
* Timings vary by orders of magnitude between sizes (`n = 6`: 0.02 s,
  `n = 7`: 0.4 s, `n = 8`: 17 s, `n = 9`: 158 s+ per sweep step; the native
  task-3 stream costs 0.8 s at `n = 7` where the old client-side filter over T01
  hits needed ~230 s); the `--time-budget` flag is not optional for `n >= 9`.
* Recorded rows are pattern representatives, not a census: `witnesses_recorded`
  counts distinct `(G,{u,v})` marks plus a spread sample of unmarked rows at
  `n > 8`. Do not read it as "number of witnesses found" — the exact pair counts
  live in `sweep[].hits`.
* The Lean `checkClaim` cross-check re-derives a row's fields; it is not a proof
  that the sweep was exhaustive. Exhaustiveness of the generator is a separate
  claim (`cr_certify`, certified through `n = 7`).
* The registry numbers are generated, not typed: `python3 registry_build.py`
  reads `findings/*.json` and `findings/crosscheck_summary.json`, so editing an
  artifact and rerunning the builder is the only way to move them.
* T03 reruns on the same seed reproduce every spill/feasible/optimal field of
  all 55 rows; only `runtime_ms` and `wall_ms` move. The annealer is
  wall-clock-budgeted, so treat those two fields as noise.
