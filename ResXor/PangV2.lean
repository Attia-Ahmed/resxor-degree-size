/-
Copyright (c) 2026 Attia Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Attia Ahmed
-/

module

public import ResXor.Core

/-!
# Pang's statement at `p = 2`, `r = 1`, in Pang's own models

S. Pang, *A Degree–Size Relation for Resolution over Polynomials*, arXiv 2610.00837v2. This file states
Corollary 1.3 at `p = 2`, `r = 1` literally, in the models of Pang §1:

* `StdPCDerivable D Q p`: standard polynomial calculus of Pang §1 ([CEI96]) on genuine polynomials in
  `MvPolynomial (Fin n) (ZMod 2)`; every line has total degree `≤ D`; rules: axiom, linear combination,
  multiplication by a variable.
* `QF F = Bool ∪ {Q_{F_i}}` (Pang, Remark 1.2, eq. (poly-Qi)): the Boolean axioms `x_i² - x_i` and the multilinear
  representatives `ML(∏_j H_{ij})` of the clause falsity products.
* `PangSeq F`: `Res(PC₁/𝔽₂) = Res(⊕₂)` as defined in Pang §1 (syntactic weakening, contraction, deletion of false
  constant equations, linear combination `α h₁ + β h₂`, multiplication with all displayed degrees `≤ 1`, default
  axioms `(0 = 0)` and `(x_i = 0) ∨ (x_i - 1 = 0)`); lines are lists, so a reordering step is also allowed and
  counted (this can only increase the line count relative to a multiset reading; `DagSize.lean` treats Pang's
  DAG-node measure with multiset clauses).
* `PangCor13_v2`: Theorem 1.1 + Remark 1.2 at `p = 2`, `r = 1` with the hypothesis of Corollary 1.3 (`32 w ≤ D`),
  bound `ln S ≥ D / (32 p² r) · (D / 16 n) = D² / (2048 n)`. It is a `Prop` (not an axiom); it is proved in
  `Main.lean` (`pangCor13_v2`).

The evaluation map `evalLin` sends a polynomial to its function on the cube; `evalLin_mem_lowDeg` bounds the
degree of the image.
-/

@[expose] public section

namespace ResXor

open MvPolynomial

variable {n : ℕ}

/-! ## 1. Pang's polynomial encoding and standard PC (Pang §1, §2) -/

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

/-! ## 2. Values on the cube -/

/-- A polynomial as a function on the cube `𝔽₂ⁿ`. -/
noncomputable def evalLin : MvPolynomial (Fin n) (ZMod 2) →ₗ[ZMod 2] ((Fin n → ZMod 2) → ZMod 2) where
  toFun p := fun x => eval x p
  map_add' p q := by funext x; simp
  map_smul' c p := by funext x; simp [smul_eval]

theorem evalLin_apply (p : MvPolynomial (Fin n) (ZMod 2)) (x : Fin n → ZMod 2) :
    evalLin p x = eval x p := rfl

theorem zmod2_pow_of_ne_zero (a : ZMod 2) {k : ℕ} (hk : k ≠ 0) : a ^ k = a := by
  rcases (show a = 0 ∨ a = 1 by revert a; decide) with rfl | rfl
  · exact zero_pow hk
  · exact one_pow k

theorem evalLin_monomial (m : Fin n →₀ ℕ) (c : ZMod 2) :
    evalLin (monomial m c) = c • mono m.support := by
  funext x
  simp only [evalLin_apply, eval_monomial, Pi.smul_apply, smul_eq_mul, mono, Finsupp.prod]
  congr 1
  exact Finset.prod_congr rfl fun i hi => zmod2_pow_of_ne_zero _ (Finsupp.mem_support_iff.mp hi)

/-- A polynomial of total degree `≤ D` is a function of (multilinear) degree `≤ D`. -/
theorem evalLin_mem_lowDeg {D : ℕ} (p : MvPolynomial (Fin n) (ZMod 2)) (hp : p.totalDegree ≤ D) :
    evalLin p ∈ LowDeg (Fin n) D := by
  classical
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [evalLin_monomial]
  refine Submodule.smul_mem _ _ (mono_mem_lowDeg _ ?_)
  calc m.support.card = ∑ _i ∈ m.support, 1 := Finset.card_eq_sum_ones _
    _ ≤ ∑ i ∈ m.support, m i :=
        Finset.sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    _ = m.sum (fun _ e => e) := rfl
    _ ≤ p.totalDegree := le_totalDegree hm
    _ ≤ D := hp

theorem evalLin_X_mul (i : Fin n) (f : MvPolynomial (Fin n) (ZMod 2)) :
    evalLin (X i * f) = fun x => x i * evalLin f x := by
  funext x
  simp [evalLin_apply, eval_mul, eval_X]

theorem evalLin_boolAx (i : Fin n) :
    evalLin ((X i ^ 2 - X i : MvPolynomial (Fin n) (ZMod 2))) = 0 := by
  funext x
  simp only [evalLin_apply, map_sub, map_pow, eval_X, Pi.zero_apply]
  rw [zmod2_pow_of_ne_zero _ two_ne_zero, sub_self]

theorem evalLin_one : evalLin (1 : MvPolynomial (Fin n) (ZMod 2)) = fun _ => 1 := by
  funext x
  simp [evalLin_apply]

/-! ## 3. Pang's `Res(PC₁/𝔽₂) = Res(⊕₂)` (Pang §1) -/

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

/-! ## 4. The literal statement -/

/-- **Pang 2610.00837v2, Theorem 1.1 + Remark 1.2 at `p = 2`, `r = 1`, under the hypothesis of Corollary 1.3**
(a `Prop`, not an axiom; proved as `pangCor13_v2` in `Main.lean`). Linear clauses with at most `w` equations,
`32 w ≤ D`, and no degree-`D` standard PC refutation of `Q(F)` over `𝔽₂`: every `Res(PC₁/𝔽₂)` refutation has at
least `exp(D² / (2048 n))` lines (`ln S ≥ D/(32 p² r) · (D/(16 n))^{(p-1) r}`). -/
def PangCor13_v2 : Prop :=
  ∀ (n : ℕ) (F : List (LinClause n)) (w D : ℕ), (∀ C ∈ F, C.length ≤ w) → 32 * w ≤ D →
    ¬ StdPCDerivable D (QF F) 1 → ∀ P : List (LinClause n), PangRefutes F P →
      Real.exp ((D : ℝ) ^ 2 / (2048 * n)) ≤ P.length

end ResXor
