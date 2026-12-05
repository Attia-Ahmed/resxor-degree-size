# A Sharpened Degree–Size Relation for Resolution over Parities

Lean 4 formalization for the paper

> A. Ahmed, *A Sharpened Degree–Size Relation for Resolution over Parities*, preprint, 2026.

Let `F` be a set of linear clauses over `𝔽₂` in `n` variables, each a disjunction of at most `w`
affine equations, and let `D ≥ max(21, 4w)`. Suppose that Pang's polynomial encoding `Q(F)` has no
degree-`D` polynomial calculus refutation over `𝔽₂` (equivalently, under these conditions, that some degree-`D`
pseudo-ideal of functions on `𝔽₂ⁿ` that does not contain `1` contains the falsity function of every
clause of `F`). Then every resolution-over-parities (`Res(⊕)`) refutation of `F` has size `S` with

- `ln S ≥ D²/(64n)` when `S` is the number of lines of a refutation sequence, and
- `ln S ≥ D²/(64n) − ln 3` when `S` is the number of nodes of a refutation DAG (Pang's size measure).

Equivalently, a `Res(⊕)` refutation with fewer than `exp(D²/(64n))` lines yields a degree-`D`
polynomial calculus refutation of `Q(F)`. For `p = 2` and line degree `r = 1`, S. Pang
(arXiv:2610.00837v2, Theorem 1.1 and Corollary 1.3) states `ln S ≥ D²/(2048n)` for the number `S`
of refutation DAG nodes, under `D ≥ max(32, 8·W(F))` with the width `W(F)` of his Remark 1.2
(Theorem 1.1 at `p = 2`, `r = 1`) and under `D ≥ 32w` for clauses of at most `w` equations
(Corollary 1.3). Corollary 1.3 is proved here in Pang's DAG-node measure (`pangCor13_dag`) and for
sequence lines (`pangCor13_v2`). For Theorem 1.1, `pangThm11_dag` proves the clause-length version,
`D ≥ max(32, 8w)` with `w` the maximum number of equations in a clause (repetitions and constant
equations counted); no reduction from Pang's width hypothesis is claimed.

The two hypotheses are equivalent under the conditions of the sharpened theorems: when `Q(F)` has no
degree-`D` refutation, `exists_pseudoIdeal` gives such a pseudo-ideal, and conversely a degree-`D`
polynomial calculus refutation evaluates into any such pseudo-ideal and would put `1` in it (this
direction is not formalized). The pseudo-ideal form is an equivalent formulation, not a more general
hypothesis.
The proof here
follows Pang's strategy: approximation of clauses by products of affine factors, and a common
annihilator. The rank-retention step, a multiplicity Schwartz–Zippel bound over `𝔽_p(λ)` with
Frobenius descent, is replaced by an elementary lemma in characteristic 2: for maps that commute
and are idempotent modulo a two-level flag of subspaces, some subset sum retains half of the
stacked rank.

## Palomar registry

Registered as [`PALOMAR-2026-12-05-000048`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000048&version=1) (version 1, commit `582aa33`, tag `v1.0`, Comparator
configuration `comparator.json`).

## Status of the results

- **Lean**: every declaration in the table below. Sorry-free; `#print axioms` gives exactly
  `propext`, `Classical.choice`, `Quot.sound` for each; the Comparator check passes for both
  Challenge/Solution pairs (`comparator.json`, `comparator-pencil.json`).
- **Cited**: Pang's Theorem 1.1 for every prime `p` and every line degree `r` (arXiv:2610.00837v2).
  Only the case `p = 2`, `r = 1` is formalized here.
- **Not formalized**: the equality case of `pencil_average` for maps that are exactly commuting
  idempotents. It is not claimed as a result of this repository.

## Lean formalization

Lean `v4.35.0-rc4`, Mathlib `f0469b25` (`lean-toolchain`, `lake-manifest.json`). Library and
namespace: `ResXor`.

| Declaration | File | Content |
|---|---|---|
| `pangThm11_dag` | `ResXor/PangThm11Dag.lean` | Pang's bound at `p = 2`, `r = 1` in his DAG-node measure, clause-length version of Theorem 1.1: standard-PC hypothesis, every clause at most `w` equations, `D ≥ max(32, 8w)`, `exp(D²/(2048n)) ≤ S` |
| `pangCor13_dag` | `ResXor/PangThm11Dag.lean` | Pang's Corollary 1.3 at `p = 2`, `r = 1` in his DAG-node measure: `32w ≤ D`, `exp(D²/(2048n)) ≤ S` |
| `pangCor13_sharp_dag` | `ResXor/DagSize.lean` | standard-PC hypothesis, `D ≥ max(21, 4w)`, DAG nodes: `exp(D²/(64n)) ≤ 3·S` |
| `pang_lower_bound_sharp_dag` | `ResXor/DagSize.lean` | the same, pseudo-ideal hypothesis |
| `seq_of_dag`, `pangRefutes_of_dag` | `ResXor/DagSize.lean` | a DAG with `S` nodes gives a sequence with at most `3S` lines |
| `pangCor13_sharp` | `ResXor/Main.lean` | standard-PC hypothesis, sequence lines: `exp(D²/(64n)) ≤ S` |
| `pang_lower_bound_sharp` | `ResXor/Main.lean` | the same, pseudo-ideal hypothesis |
| `pang_lower_bound_param`, `pang_lower_bound` | `ResXor/Main.lean` | parametric form `ln S ≥ Kt/(2(n+1))` for `1 ≤ K`, `K + 2t + 4 ≤ D`, `K + t + w + 1 ≤ D`; the form with `2048` |
| `resxor_pc_of_size` | `ResXor/Main.lean` | contrapositive: fewer than `exp(D²/(64n))` lines force a degree-`D` PC refutation of `Q(F)` |
| `pangCor13_v2 : PangCor13_v2` | `ResXor/Main.lean`; statement in `ResXor/PangV2.lean` | Pang's Corollary 1.3 at `p = 2`, `r = 1`, stated in Pang's models, for sequence lines (`PangSeq`) (`32w ≤ D`, `2048`) |
| `exists_pencil_good`, `pencil_average`, `two_map_le` | `ResXor/PencilRank.lean` | the characteristic-2 pencil lemma (two-level flag `Z ⊆ Z′`, `Z′ ∩ T ⊆ Z`) |
| `Scope.not_hidem`, `Scope.not_hcomm` | `ResXor/PencilScope.lean` | the hypotheses of the pencil lemma are needed (the family `G i = e₀eᵢᵀ`, `i = 0, 1, 2`, on `𝔽₂³` violates them) |
| `approx_step`, `common_annihilator`, `simulate`, `not_refutes`, `exists_pseudoIdeal`, `hilbert_ratio`, `finrank_lowDeg`, `downset_ratio`, `finrank_eq_card_isLead`, `pangSeq_sound`, `one_mem_of_unsat` | `ResXor/{Approx,Annihilator,Simulation,StdLink,MLBasis,DownsetLYM,LeadingTerms,Main}.lean` | approximation, common annihilator, simulation, and the link to standard polynomial calculus |

Short names are relative to the namespace `ResXor`. Indices in Lean start at `0` (`Fin 3`): the
scope example of `ResXor/PencilScope.lean` uses `e₀, e₁, e₂` and `G 0, G 1, G 2`, which are
`e₁, e₂, e₃` and `G₁, G₂, G₃` in the paper's Example (so `not_hidem` is the failure of
idempotence for the paper's `G₂`, and `not_hcomm` the failure of commutation for `G₁, G₂`).

Every Lean file uses Lean's module system (`module`, `public import`, `@[expose] public section`).

Definitions used in the statements:

- `LinEq n`, `LinClause n`, `LinClause.falsePoly` (`ResXor/Core.lean`): linear equations and linear
  clauses over `𝔽₂`, and the falsity function of a clause; the width of a clause is its length.
- `Fn n`, `PseudoIdeal n D` (`ResXor/Basic.lean`): functions on `𝔽₂ⁿ`, and degree-`D`
  pseudo-ideals (subspaces of the functions of degree `≤ D` that absorb products within the
  degree budget, Pang's Fact 2.1).
- `boolAx`, `IsMultilinear`, `clauseAx`, `QF`, `StdPCDerivable`, `eqLC`, `eqSmul`, `PangSeq`,
  `PangRefutes`, `PangCor13_v2` (`ResXor/PangV2.lean`): Pang's encoding `Q(F)`, standard degree-`D`
  polynomial calculus on `MvPolynomial (Fin n) (ZMod 2)`, and `Res(PC₁/𝔽₂) = Res(⊕)` refutations
  as line lists (size = number of lines).
- `PangDag`, `PangDagRefutes` (`ResXor/DagSize.lean`): the same proof system as DAGs with multiset
  clauses and reused premises (size = number of nodes).

Files:

| File | Lines | Content |
|---|---:|---|
| `ResXor/Core.lean` | 139 | functions on the cube, `LowDeg`, linear clauses |
| `ResXor/PangV2.lean` | 171 | Pang's models and the statement `PangCor13_v2` |
| `ResXor/Basic.lean` | 226 | pseudo-ideals, truth indicators, approximators |
| `ResXor/PencilRank.lean` | 268 | the characteristic-2 pencil lemma |
| `ResXor/PencilScope.lean` | 59 | the hypotheses of the pencil lemma are needed |
| `ResXor/Approx.lean` | 196 | one approximator step (Pang's Lemma 4.2 at `p = 2`) |
| `ResXor/LeadingTerms.lean` | 104 | leading terms of subspaces |
| `ResXor/DownsetLYM.lean` | 163 | prefix ratio inequality for down-closed families |
| `ResXor/MLBasis.lean` | 318 | monomial basis, Pang's Lemma 4.1 |
| `ResXor/Annihilator.lean` | 195 | common annihilator (Pang's Theorem 4.3 at `p = 2`) |
| `ResXor/Simulation.lean` | 349 | simulation (Pang's Proposition 5.1 at `p = 2`, `r = 1`) |
| `ResXor/StdLink.lean` | 357 | standard polynomial calculus gives a pseudo-ideal |
| `ResXor/Main.lean` | 386 | soundness, parameters, the lower bounds, `pangCor13_v2` |
| `ResXor/DagSize.lean` | 184 | DAG size measure, the DAG forms of the bounds |
| `ResXor/PangThm11Dag.lean` | 145 | Pang's Corollary 1.3, and the clause-length version of his Theorem 1.1, at `p = 2`, `r = 1` in his DAG-node measure |
| `ResXor/Challenge.lean` | 253 | Challenge for `comparator.json` |
| `ResXor/PencilChallenge.lean` | 68 | Challenge for `comparator-pencil.json` |

- `ResXor/Challenge.lean`, `ResXor/PencilChallenge.lean`: the statements with `sorry`, importing
  only Mathlib; the definitions they use are copied verbatim from the solution files. These are
  the only files that contain `sorry`.
- `comparator.json`: Challenge module `ResXor.Challenge`, Solution module `ResXor.PangThm11Dag`
  (which imports all modules it needs); theorems `pangCor13_sharp_dag`,
  `pang_lower_bound_sharp_dag`, `pangCor13_sharp`, `pang_lower_bound_sharp`, `pangCor13_v2`,
  `resxor_pc_of_size`, `pangThm11_dag`, `pangCor13_dag`.
- `comparator-pencil.json`: Challenge module `ResXor.PencilChallenge`, Solution module
  `ResXor.PencilRank`; theorems `exists_pencil_good`, `pencil_average`, `two_map_le` (general
  linear algebra over a field of characteristic 2, no proof-system definitions).
- Both configurations permit exactly the axioms `propext`, `Classical.choice`, `Quot.sound`.
- `scripts/check.py`: local checker. It compiles the Challenge and the Solution, elaborates every
  Challenge statement against the Solution's theorem, checks `#print axioms`, and runs
  `lake comparator` on `leanexport` exports of both modules (constant-by-constant comparison and
  kernel replay; on macOS without the Linux-only `bwrap` sandbox).

**Reproducing.** With `elan` installed:

```
lake exe cache get
lake build
python3 scripts/check.py comparator.json
python3 scripts/check.py comparator-pencil.json
```

`lake build` ends with `Build completed successfully`; the warning ``declaration uses `sorry` ``
appears only for the two Challenge files. Each `check.py` run prints `[PASS]` for every step and
ends with `RESULT: PASS`. `scripts/check.py` takes one comparator configuration, runs from the
repository root after the build (it does not build the imported modules itself), and needs only
Python 3 and the toolchain installed by `elan`; `python3 scripts/check.py --help` lists its
options.

The Lean code was written with Claude Opus 5.5 (Anthropic), through Claude Code, under the author's direction and review. ChatGPT agent (OpenAI) was used for novelty checks.

## Comparison with Pang (arXiv:2610.00837v2)

| Item | Pang v2 | This repository | Comparison |
|---|---|---|---|
| field | any prime `p` (Thm 1.1) | `𝔽₂` only | Pang more general |
| line degree | any `r ≥ 1` (`Res(PC_r/𝔽_p)`) | `r = 1` (`Res(⊕)`) | Pang more general |
| hypothesis | no degree-`D` standard PC refutation of `Q(F)` | the same (`¬ StdPCDerivable D (QF F) 1`), or any degree-`D` pseudo-ideal without `1` containing the clause functions | equal (standard form); equivalent formulation under the theorems' conditions (pseudo-ideal form) |
| axiom encoding | Remark 1.2: `Q(F) = Bool ∪ {ML(∏_j H_ij)}` | `QF F`, the same at `p = 2`, `r = 1` | equal |
| width / degree condition | Cor 1.3: `D ≥ 32w` | `D ≥ max(21, 4w)` | weaker condition |
| bound | `ln S ≥ D²/(2048n)` | `ln S ≥ D²/(64n)` (lines); `ln S ≥ D²/(64n) − ln 3` (DAG nodes); Pang's `ln S ≥ D²/(2048n)` itself for DAG nodes (`pangCor13_dag`; `pangThm11_dag` with clause length in place of `W(F)`) | exponent larger by a factor 32 (lines) |
| size measure | number of DAG nodes | number of lines (`PangSeq`), number of DAG nodes (`PangDag`) | factor 3 between them, proved in Lean |

The constant: at `p = 2`, `r = 1` the proof needs only `K + t + 2 ≤ D` (approximation),
`K + 2t + 4 ≤ D` (simulation) and `K + t + w + 1 ≤ D` (initial clauses), so
`K = ⌊(D−4)/2⌋`, `t = ⌊(D−4)/4⌋` is admissible, and `Kt ≥ D²/16` for `D ≥ 21`.

What is not new: the theorem type (a degree–size relation for `Res(⊕)`), the proof strategy and
the corollaries are Pang's.

## Citation

See `CITATION.cff`.

## License

The Lean code and the scripts are licensed under the Apache License 2.0 (`LICENSE`).
