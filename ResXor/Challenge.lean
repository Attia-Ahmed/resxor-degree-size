/-
Copyright (c) 2026 Attia Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Attia Ahmed
-/

module

public import Mathlib

/-!
# Challenge: a sharpened degree–size relation for resolution over parities

Statements of the main results, with `sorry`; the proofs are in `ResXor.PangThm11Dag` and the modules it
imports. This file imports only Mathlib. Every definition is copied verbatim from `ResXor.Core`, `ResXor.Basic`,
`ResXor.PangV2` and `ResXor.DagSize`, so that the statements mean the same thing in both places.

Definitions:
* `LinEq n`, `LinClause n`, `LinClause.falsePoly` — linear equations and linear clauses over `𝔽₂` in `n`
  variables, and the falsity function of a clause; `mono`, `LowDeg` — monomials and functions of degree `≤ d`
  on the cube; `Fn n` — functions on `𝔽₂ⁿ`.
* `PseudoIdeal n D` — a degree-`D` pseudo-ideal of cube functions (Pang's Fact 2.1).
* `boolAx`, `IsMultilinear`, `clauseAx`, `QF`, `StdPCDerivable` — Pang's `Q(F)` and degree-`D` standard
  polynomial calculus over `𝔽₂` (S. Pang, arXiv 2610.00837v2, §1 and Remark 1.2).
* `eqLC`, `eqSmul`, `PangSeq`, `PangRefutes` — `Res(PC₁/𝔽₂) = Res(⊕)` refutations as line lists; the size is
  the number of lines.
* `PangDag`, `PangDagRefutes` — the same proof system as DAGs with multiset clauses; the size is the number of
  nodes.
* `PangCor13_v2` — Pang's Corollary 1.3 at `p = 2`, `r = 1` as stated (`32 w ≤ D`, `exp(D² / (2048 n))`).

Theorems:
* `pang_lower_bound_sharp`, `pangCor13_sharp` — `exp(D² / (64 n)) ≤ S` (lines) for `D ≥ max(21, 4w)`, under the
  pseudo-ideal hypothesis and under the standard-PC hypothesis;
* `pang_lower_bound_sharp_dag`, `pangCor13_sharp_dag` — `exp(D² / (64 n)) ≤ 3 S` (DAG nodes);
* `resxor_pc_of_size` — the contrapositive: fewer than `exp(D² / (64 n))` lines force a degree-`D` standard PC
  refutation of `Q(F)`;
* `pangCor13_v2` — `PangCor13_v2` holds (`PangSeq` lines);
* `pangThm11_dag`, `pangCor13_dag` — the clause-length version of Pang's Theorem 1.1 (`8 w ≤ D`, `D ≥ 32`, `w`
  the maximum clause length) and his Corollary 1.3 (`32 w ≤ D`) at `p = 2`, `r = 1` in his DAG-node measure:
  `exp(D² / (2048 n)) ≤ S` nodes.
-/

@[expose] public section

namespace ResXor

/-! ## Functions on the cube; linear clauses -/

section PC

variable {ι : Type*}

/-- The monomial function `x ↦ ∏_{i ∈ S} x i` on the Boolean cube. -/
def mono (S : Finset ι) (x : ι → ZMod 2) : ZMod 2 := ∏ i ∈ S, x i

/-- Functions on the cube of degree at most `d` (span of monomials of size `≤ d`). -/
def LowDeg (ι : Type*) (d : ℕ) : Submodule (ZMod 2) ((ι → ZMod 2) → ZMod 2) :=
  Submodule.span (ZMod 2) {f | ∃ S : Finset ι, S.card ≤ d ∧ f = mono S}

end PC

/-- A linear equation `coef · x = rhs` over `GF(2)`. -/
structure LinEq (n : ℕ) where
  coef : Fin n → ZMod 2
  rhs : ZMod 2

/-- Left-hand side of a linear equation at `x`. -/
def LinEq.eval {n : ℕ} (e : LinEq n) (x : Fin n → ZMod 2) : ZMod 2 := ∑ i, e.coef i * x i

/-- A linear clause: a disjunction of linear equations. Its width is its length. -/
abbrev LinClause (n : ℕ) := List (LinEq n)

/-- The function that is `1` exactly where the clause is false: `∏_e (e.eval x + e.rhs)`. -/
def LinClause.falsePoly {n : ℕ} (C : LinClause n) (x : Fin n → ZMod 2) : ZMod 2 :=
  (C.map fun e => e.eval x + e.rhs).prod

/-! ## Pseudo-ideals -/

/-- Functions on the Boolean cube `𝔽₂ⁿ`. -/
abbrev Fn (n : ℕ) := (Fin n → ZMod 2) → ZMod 2

/-- A degree-`D` pseudo-ideal of cube functions: a subspace of degree-`≤ D` functions that absorbs products
within the degree budget (Pang's Fact 2.1). -/
structure PseudoIdeal (n D : ℕ) where
  carrier : Submodule (ZMod 2) (Fn n)
  le_lowDeg : carrier ≤ LowDeg (Fin n) D
  absorb : ∀ {a b : ℕ} {f g : Fn n}, f ∈ carrier → f ∈ LowDeg (Fin n) a → g ∈ LowDeg (Fin n) b →
    a + b ≤ D → f * g ∈ carrier

/-! ## Pang's `Q(F)`, standard polynomial calculus and `Res(⊕)` -/

open MvPolynomial

variable {n : ℕ}

/-- Pang's Boolean axioms `x_i² - x_i`. -/
def boolAx (n : ℕ) : Set (MvPolynomial (Fin n) (ZMod 2)) := {q | ∃ i, q = X i ^ 2 - X i}

/-- Multilinear polynomials (every exponent `≤ 1`). -/
def IsMultilinear (q : MvPolynomial (Fin n) (ZMod 2)) : Prop := ∀ m ∈ q.support, ∀ i, m i ≤ 1

/-- Pang's clause axioms `Q_{F_i} = ML(∏_j H_{ij})` (Remark 1.2): the multilinear polynomial whose values on the
cube are those of the falsity product `∏_j H_{ij}` (`= falsePoly`). The multilinear representative of a function
on the cube is unique (Pang, Fact 2.2), so this set is exactly `{ML(∏_j H_{ij}) : F_i ∈ F}`. -/
def clauseAx (F : List (LinClause n)) : Set (MvPolynomial (Fin n) (ZMod 2)) :=
  {q | IsMultilinear q ∧ ∃ C ∈ F, ∀ x, eval x q = C.falsePoly x}

/-- `Q(F) = Bool ∪ {Q_{F_i}}`. -/
def QF (F : List (LinClause n)) : Set (MvPolynomial (Fin n) (ZMod 2)) := boolAx n ∪ clauseAx F

/-- Degree-`D` polynomial-calculus derivability (Pang §1, [CEI96]): lines are polynomials of total degree `≤ D`;
each is an axiom, a linear combination of earlier lines, or `x_i · g` for an earlier line `g`. -/
inductive StdPCDerivable (D : ℕ) (Q : Set (MvPolynomial (Fin n) (ZMod 2))) :
    MvPolynomial (Fin n) (ZMod 2) → Prop
  | ax {q : MvPolynomial (Fin n) (ZMod 2)} : q ∈ Q → q.totalDegree ≤ D → StdPCDerivable D Q q
  | lin {f g : MvPolynomial (Fin n) (ZMod 2)} (a b : ZMod 2) : StdPCDerivable D Q f →
      StdPCDerivable D Q g → StdPCDerivable D Q (a • f + b • g)
  | mulX {f : MvPolynomial (Fin n) (ZMod 2)} (i : Fin n) : StdPCDerivable D Q f →
      (X i * f).totalDegree ≤ D → StdPCDerivable D Q (X i * f)

/-- The equation `a·e + b·f`: an equation `coef · x = rhs` is the affine polynomial `h = coef · x + rhs` in
`(h = 0)`, and Pang's linear combination forms `α h₁ + β h₂`. -/
def eqLC (a b : ZMod 2) (e f : LinEq n) : LinEq n := ⟨a • e.coef + b • f.coef, a * e.rhs + b * f.rhs⟩

/-- The equation `c · e` (the polynomial `c · h`). -/
def eqSmul (c : ZMod 2) (e : LinEq n) : LinEq n := ⟨c • e.coef, c * e.rhs⟩

/-- Pang's `Res(PC₁/𝔽₂)` as line lists. Multiplication `(h = 0) ↦ (h g = 0)` with `deg h, deg g, deg (h g) ≤ 1`
over `𝔽₂` forces `h` or `g` to be constant (a product of two nonzero linear forms is nonzero of degree 2), which
gives exactly the two rules `mulConst` and `mulOfConst`. -/
inductive PangSeq (F : List (LinClause n)) : List (LinClause n) → Prop
  | nil : PangSeq F []
  | ax {L : List (LinClause n)} {C : LinClause n} : PangSeq F L → C ∈ F → PangSeq F (L ++ [C])
  | boolAx {L : List (LinClause n)} (i : Fin n) : PangSeq F L →
      PangSeq F (L ++ [[⟨Pi.single i 1, 0⟩, ⟨Pi.single i 1, 1⟩]])
  | zeroAx {L : List (LinClause n)} : PangSeq F L → PangSeq F (L ++ [[⟨0, 0⟩]])
  | weaken {L : List (LinClause n)} {C : LinClause n} (B : LinClause n) : PangSeq F L → C ∈ L →
      PangSeq F (L ++ [B ++ C])
  | contract {L : List (LinClause n)} {C : LinClause n} (e : LinEq n) : PangSeq F L →
      (e :: e :: C) ∈ L → PangSeq F (L ++ [e :: C])
  | perm {L : List (LinClause n)} {C C' : LinClause n} : PangSeq F L → C ∈ L → C.Perm C' →
      PangSeq F (L ++ [C'])
  | dropFalse {L : List (LinClause n)} {C : LinClause n} (c : LinEq n) : PangSeq F L → (c :: C) ∈ L →
      c.coef = 0 → c.rhs ≠ 0 → PangSeq F (L ++ [C])
  | lincomb {L : List (LinClause n)} {C C' : LinClause n} (a b : ZMod 2) (e f : LinEq n) : PangSeq F L →
      (e :: C) ∈ L → (f :: C') ∈ L → PangSeq F (L ++ [eqLC a b e f :: (C ++ C')])
  | mulConst {L : List (LinClause n)} {C : LinClause n} (c : ZMod 2) (e : LinEq n) : PangSeq F L →
      (e :: C) ∈ L → PangSeq F (L ++ [eqSmul c e :: C])
  | mulOfConst {L : List (LinClause n)} {C : LinClause n} (e g : LinEq n) : PangSeq F L → (e :: C) ∈ L →
      e.coef = 0 → PangSeq F (L ++ [eqSmul e.rhs g :: C])

/-- A Pang refutation: a valid line list containing the empty clause; its size is the number of lines. -/
def PangRefutes (F : List (LinClause n)) (P : List (LinClause n)) : Prop :=
  PangSeq F P ∧ ([] : LinClause n) ∈ P

/-- Pang's `Res(PC₁/𝔽₂)` refutation DAGs in topological order, with clauses as multisets of affine equations. -/
inductive PangDag (F : List (LinClause n)) : List (Multiset (LinEq n)) → Prop
  | nil : PangDag F []
  | ax {L : List (Multiset (LinEq n))} {C : LinClause n} : PangDag F L → C ∈ F →
      PangDag F (L ++ [(C : Multiset (LinEq n))])
  | boolAx {L : List (Multiset (LinEq n))} (i : Fin n) : PangDag F L →
      PangDag F (L ++ [(([⟨Pi.single i 1, 0⟩, ⟨Pi.single i 1, 1⟩] : LinClause n) : Multiset (LinEq n))])
  | zeroAx {L : List (Multiset (LinEq n))} : PangDag F L →
      PangDag F (L ++ [(([⟨0, 0⟩] : LinClause n) : Multiset (LinEq n))])
  | weaken {L : List (Multiset (LinEq n))} {M : Multiset (LinEq n)} (B : Multiset (LinEq n)) : PangDag F L →
      M ∈ L → PangDag F (L ++ [B + M])
  | contract {L : List (Multiset (LinEq n))} {M : Multiset (LinEq n)} (e : LinEq n) : PangDag F L →
      (e ::ₘ e ::ₘ M) ∈ L → PangDag F (L ++ [e ::ₘ M])
  | dropFalse {L : List (Multiset (LinEq n))} {M : Multiset (LinEq n)} (c : LinEq n) : PangDag F L →
      (c ::ₘ M) ∈ L → c.coef = 0 → c.rhs ≠ 0 → PangDag F (L ++ [M])
  | lincomb {L : List (Multiset (LinEq n))} {M M' : Multiset (LinEq n)} (a b : ZMod 2) (e f : LinEq n) :
      PangDag F L → (e ::ₘ M) ∈ L → (f ::ₘ M') ∈ L → PangDag F (L ++ [eqLC a b e f ::ₘ (M + M')])
  | mulConst {L : List (Multiset (LinEq n))} {M : Multiset (LinEq n)} (c : ZMod 2) (e : LinEq n) :
      PangDag F L → (e ::ₘ M) ∈ L → PangDag F (L ++ [eqSmul c e ::ₘ M])
  | mulOfConst {L : List (Multiset (LinEq n))} {M : Multiset (LinEq n)} (e g : LinEq n) : PangDag F L →
      (e ::ₘ M) ∈ L → e.coef = 0 → PangDag F (L ++ [eqSmul e.rhs g ::ₘ M])

/-- A refutation DAG: it contains the empty clause. Pang's size is the number of nodes, `D.length`. -/
def PangDagRefutes (F : List (LinClause n)) (D : List (Multiset (LinEq n))) : Prop :=
  PangDag F D ∧ (0 : Multiset (LinEq n)) ∈ D

/-! ## Pang's statement -/

/-- **Pang 2610.00837v2, Theorem 1.1 + Remark 1.2 at `p = 2`, `r = 1`, under the hypothesis of Corollary 1.3**
(a `Prop`, not an axiom; proved as `pangCor13_v2` in `ResXor/Main.lean`). Linear clauses with at most `w` equations,
`32 w ≤ D`, and no degree-`D` standard PC refutation of `Q(F)` over `𝔽₂`: every `Res(PC₁/𝔽₂)` refutation has at
least `exp(D² / (2048 n))` lines (`ln S ≥ D/(32 p² r) · (D/(16 n))^{(p-1) r}`). -/
def PangCor13_v2 : Prop :=
  ∀ (n : ℕ) (F : List (LinClause n)) (w D : ℕ), (∀ C ∈ F, C.length ≤ w) → 32 * w ≤ D →
    ¬ StdPCDerivable D (QF F) 1 → ∀ P : List (LinClause n), PangRefutes F P →
      Real.exp ((D : ℝ) ^ 2 / (2048 * n)) ≤ P.length

/-! ## Main results -/

/-- **Headline (sharp constant).** For every degree-`D` pseudo-ideal `I` with `1 ∉ I` containing the clause
functions of `F`, if every clause has width `≤ w`, `4 w ≤ D` and `D ≥ 21`, then every `PangSeq` refutation of `F` has
at least `exp(D² / (64 n))` lines (Pang's Corollary 1.3 has `32 w ≤ D` and `exp(D² / (2048 n))`). -/
theorem pang_lower_bound_sharp {D w : ℕ} (I : PseudoIdeal n D) {F : List (LinClause n)}
    (hI1 : (1 : Fn n) ∉ I.carrier) (hax : ∀ C ∈ F, LinClause.falsePoly C ∈ I.carrier)
    (hw : ∀ C ∈ F, C.length ≤ w) (hD : 21 ≤ D) (hwD : 4 * w ≤ D) (P : List (LinClause n))
    (hP : PangRefutes F P) : Real.exp ((D : ℝ) ^ 2 / (64 * n)) ≤ P.length := by
  sorry

/-- **Pang's Corollary 1.3 at `p = 2`, `r = 1` holds.** -/
theorem pangCor13_v2 : PangCor13_v2 := by
  sorry

/-- **Sharp form of Pang's Corollary 1.3 (p = 2, r = 1), standard PC hypothesis.** If `Q(F) ⊬_D 1` in standard
degree-`D` PC, every clause of `F` has at most `w` affine equations, `4 w ≤ D` and `D ≥ 21`, then every `Res(⊕)`
(`PangSeq`) refutation of `F` has at least `exp(D² / (64 n))` lines. -/
theorem pangCor13_sharp : ∀ (n : ℕ) (F : List (LinClause n)) (w D : ℕ), (∀ C ∈ F, C.length ≤ w) → 4 * w ≤ D →
    21 ≤ D → ¬ StdPCDerivable D (QF F) 1 → ∀ P : List (LinClause n), PangRefutes F P →
      Real.exp ((D : ℝ) ^ 2 / (64 * n)) ≤ P.length := by
  sorry

/-- **Size–degree form (contrapositive of `pangCor13_sharp`).** A `Res(⊕)` refutation with fewer than
`exp(D² / (64 n))` lines forces a degree-`D` standard PC refutation of `Q(F)`, whenever `4 w ≤ D` and `D ≥ 21`. -/
theorem resxor_pc_of_size {n : ℕ} {F : List (LinClause n)} {w D : ℕ} (hw : ∀ C ∈ F, C.length ≤ w)
    (hwD : 4 * w ≤ D) (hD : 21 ≤ D) {P : List (LinClause n)} (hP : PangRefutes F P)
    (hS : (P.length : ℝ) < Real.exp ((D : ℝ) ^ 2 / (64 * n))) : StdPCDerivable D (QF F) 1 := by
  sorry

/-- **Sharp degree–size bound in Pang's size measure (pseudo-ideal form).** Every refutation DAG has
`S ≥ exp(D²/(64 n)) / 3` nodes. -/
theorem pang_lower_bound_sharp_dag {D w : ℕ} (I : PseudoIdeal n D) {F : List (LinClause n)}
    (hI1 : (1 : Fn n) ∉ I.carrier) (hax : ∀ C ∈ F, LinClause.falsePoly C ∈ I.carrier)
    (hw : ∀ C ∈ F, C.length ≤ w) (hD : 21 ≤ D) (hwD : 4 * w ≤ D) (G : List (Multiset (LinEq n)))
    (hG : PangDagRefutes F G) : Real.exp ((D : ℝ) ^ 2 / (64 * n)) ≤ 3 * G.length := by
  sorry

/-- **Pang Cor 1.3 (sharp constant) in Pang's size measure.** If `Q(F)` has no degree-`D` standard PC refutation,
`D ≥ max(21, 4w)`, then every `Res(⊕₂)` refutation DAG of `F` has `S ≥ exp(D²/(64 n)) / 3` nodes. -/
theorem pangCor13_sharp_dag : ∀ (n : ℕ) (F : List (LinClause n)) (w D : ℕ), (∀ C ∈ F, C.length ≤ w) →
    4 * w ≤ D → 21 ≤ D → ¬ StdPCDerivable D (QF F) 1 → ∀ G : List (Multiset (LinEq n)), PangDagRefutes F G →
      Real.exp ((D : ℝ) ^ 2 / (64 * n)) ≤ 3 * G.length := by
  sorry

/-- **Pang's bound at `p = 2`, `r = 1` in Pang's size measure, clause-length version of his Theorem 1.1.** If
`Q(F)` has no degree-`D` standard PC refutation, every clause of `F` is a list of at most `w` affine equations
(repetitions and constant equations counted), `8 w ≤ D` and `D ≥ 32`, then every `Res(⊕₂)` refutation DAG of `F`
has at least `exp(D² / (2048 n))` nodes. Pang's Theorem 1.1 uses the width `W(F)` of his Remark 1.2 instead of
`w`; no reduction from that hypothesis is claimed. -/
theorem pangThm11_dag : ∀ (n : ℕ) (F : List (LinClause n)) (w D : ℕ), (∀ C ∈ F, C.length ≤ w) →
    8 * w ≤ D → 32 ≤ D → ¬ StdPCDerivable D (QF F) 1 → ∀ G : List (Multiset (LinEq n)), PangDagRefutes F G →
      Real.exp ((D : ℝ) ^ 2 / (2048 * n)) ≤ G.length := by
  sorry

/-- **Pang, Corollary 1.3 (`p = 2`, `r = 1`) in Pang's size measure.** If `Q(F)` has no degree-`D` standard PC
refutation, every clause of `F` has at most `w` affine equations and `32 w ≤ D`, then every `Res(⊕₂)` refutation
DAG of `F` has at least `exp(D² / (2048 n))` nodes. -/
theorem pangCor13_dag : ∀ (n : ℕ) (F : List (LinClause n)) (w D : ℕ), (∀ C ∈ F, C.length ≤ w) →
    32 * w ≤ D → ¬ StdPCDerivable D (QF F) 1 → ∀ G : List (Multiset (LinEq n)), PangDagRefutes F G →
      Real.exp ((D : ℝ) ^ 2 / (2048 * n)) ≤ G.length := by
  sorry

end ResXor
