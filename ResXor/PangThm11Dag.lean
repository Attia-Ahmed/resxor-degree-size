/-
Copyright (c) 2026 Attia Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Attia Ahmed
-/

module

public import ResXor.DagSize

/-!
# Pang's bound at `p = 2`, `r = 1` in his own size measure (Corollary 1.3; Theorem 1.1 in clause-length form)

Pang (arXiv 2610.00837v2) states the bound `ln S ≥ D² / (2048 n)` with `S` the number of nodes of the refutation
DAG. Both statements below follow from the sharp DAG bound `exp(D² / (64 n)) ≤ 3 S` (`pangCor13_sharp_dag`):

* if `A = D² / (2048 n) ≥ 2/31`, then `exp(31 A) ≥ 1 + 31 A ≥ 3`, so `exp(A) · 3 ≤ exp(32 A) ≤ 3 S`;
* otherwise `exp(A) < exp(ln 2) = 2 ≤ S`: the empty clause is not an input clause (else `1 ∈ Q(F)`), so it is a
  derived node and the DAG has at least two nodes.

* `pangThm11_dag`: `32 ≤ D`, `8 w ≤ D`, with `w` the maximum clause length (not Pang's width `W(F)`).
* `pangCor13_dag`: `32 w ≤ D` (Pang's Cor 1.3 hypothesis), including `w = 0`.
-/

@[expose] public section

namespace ResXor

variable {n : ℕ}

/-- If `Q(F)` has no degree-`D` standard PC refutation, the empty clause is not an input clause. -/
theorem nil_not_mem_of_not_std {F : List (LinClause n)} {D : ℕ} (hPC : ¬ StdPCDerivable D (QF F) 1) :
    ([] : LinClause n) ∉ F := by
  intro hCF
  apply hPC
  refine StdPCDerivable.ax (Or.inr ⟨one_isMultilinear, [], hCF, fun x => ?_⟩) (by simp)
  simp [LinClause.falsePoly]

/-- A DAG with at most one node does not contain the empty clause, unless the empty clause is an input clause. -/
theorem zero_not_mem_of_length_le_one {F : List (LinClause n)} (hnil : ([] : LinClause n) ∉ F)
    {G : List (Multiset (LinEq n))} (h : PangDag F G) : G.length ≤ 1 → (0 : Multiset (LinEq n)) ∉ G := by
  induction h with
  | nil => simp
  | @ax L C _ hC _ =>
    intro hl
    have hL : L = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_append, List.length_singleton] at hl; omega)
    subst hL
    intro hm
    simp only [List.nil_append, List.mem_singleton] at hm
    have : C = [] := (Multiset.coe_eq_zero C).mp hm.symm
    exact hnil (this ▸ hC)
  | @boolAx L i _ _ =>
    intro hl
    have hL : L = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_append, List.length_singleton] at hl; omega)
    subst hL
    simp only [List.nil_append, List.mem_singleton]
    intro hm
    cases (Multiset.coe_eq_zero _).mp hm.symm
  | @zeroAx L _ _ =>
    intro hl
    have hL : L = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_append, List.length_singleton] at hl; omega)
    subst hL
    simp only [List.nil_append, List.mem_singleton]
    intro hm
    cases (Multiset.coe_eq_zero _).mp hm.symm
  | @weaken L M B _ hM _ =>
    intro hl
    have hL : L = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_append, List.length_singleton] at hl; omega)
    subst hL
    simp at hM
  | @contract L M e _ hM _ =>
    intro hl
    have hL : L = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_append, List.length_singleton] at hl; omega)
    subst hL
    simp at hM
  | @dropFalse L M c _ hM _ _ _ =>
    intro hl
    have hL : L = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_append, List.length_singleton] at hl; omega)
    subst hL
    simp at hM
  | @lincomb L M M' a b e f _ hM _ _ =>
    intro hl
    have hL : L = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_append, List.length_singleton] at hl; omega)
    subst hL
    simp at hM
  | @mulConst L M c e _ hM _ =>
    intro hl
    have hL : L = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_append, List.length_singleton] at hl; omega)
    subst hL
    simp at hM
  | @mulOfConst L M e g _ hM _ _ =>
    intro hl
    have hL : L = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_append, List.length_singleton] at hl; omega)
    subst hL
    simp at hM

/-- Under the hypothesis of Cor 1.3, every refutation DAG has at least two nodes. -/
theorem two_le_length_of_dagRefutes {F : List (LinClause n)} {D : ℕ} (hPC : ¬ StdPCDerivable D (QF F) 1)
    {G : List (Multiset (LinEq n))} (hG : PangDagRefutes F G) : 2 ≤ G.length := by
  by_contra hlt
  exact zero_not_mem_of_length_le_one (nil_not_mem_of_not_std hPC) hG.1 (by omega) hG.2

/-- **Pang's bound at `p = 2`, `r = 1` in Pang's size measure, clause-length version of his Theorem 1.1.** If
`Q(F)` has no degree-`D` standard PC refutation, every clause of `F` is a list of at most `w` affine equations
(repetitions and constant equations counted), `8 w ≤ D` and `D ≥ 32`, then every `Res(⊕₂)` refutation DAG of `F`
has at least `exp(D² / (2048 n))` nodes. Pang's Theorem 1.1 uses the width `W(F)` of his Remark 1.2 instead of
`w`; no reduction from that hypothesis is claimed. -/
theorem pangThm11_dag : ∀ (n : ℕ) (F : List (LinClause n)) (w D : ℕ), (∀ C ∈ F, C.length ≤ w) →
    8 * w ≤ D → 32 ≤ D → ¬ StdPCDerivable D (QF F) 1 → ∀ G : List (Multiset (LinEq n)), PangDagRefutes F G →
      Real.exp ((D : ℝ) ^ 2 / (2048 * n)) ≤ G.length := by
  intro n F w D hw hwD hD hPC G hG
  have h2 : (2 : ℝ) ≤ G.length := by exact_mod_cast two_le_length_of_dagRefutes hPC hG
  have hsharp := pangCor13_sharp_dag n F w D hw (by omega) (by omega) hPC G hG
  set A : ℝ := (D : ℝ) ^ 2 / (2048 * n) with hAdef
  have hB : (D : ℝ) ^ 2 / (64 * n) = 32 * A := by
    rw [hAdef, mul_comm (64 : ℝ), mul_comm (2048 : ℝ), ← div_div, ← div_div]
    ring
  rw [hB] at hsharp
  by_cases hA : 2 / 31 ≤ A
  · have h3 : 3 ≤ Real.exp (31 * A) := by linarith [Real.add_one_le_exp (31 * A)]
    have hsplit : Real.exp (32 * A) = Real.exp A * Real.exp (31 * A) := by
      rw [← Real.exp_add]; ring_nf
    rw [hsplit] at hsharp
    nlinarith [Real.exp_pos A]
  · push Not at hA
    have hlt : Real.exp A < 2 := by
      calc Real.exp A < Real.exp (Real.log 2) :=
            Real.exp_lt_exp.mpr (by linarith [Real.log_two_gt_d9])
        _ = 2 := Real.exp_log (by norm_num)
    linarith

/-- **Pang, Corollary 1.3 (`p = 2`, `r = 1`) in Pang's size measure.** If `Q(F)` has no degree-`D` standard PC
refutation, every clause of `F` has at most `w` affine equations and `32 w ≤ D`, then every `Res(⊕₂)` refutation
DAG of `F` has at least `exp(D² / (2048 n))` nodes. -/
theorem pangCor13_dag : ∀ (n : ℕ) (F : List (LinClause n)) (w D : ℕ), (∀ C ∈ F, C.length ≤ w) →
    32 * w ≤ D → ¬ StdPCDerivable D (QF F) 1 → ∀ G : List (Multiset (LinEq n)), PangDagRefutes F G →
      Real.exp ((D : ℝ) ^ 2 / (2048 * n)) ≤ G.length := by
  intro n F w D hw hwD hPC G hG
  rcases Nat.eq_zero_or_pos w with hw0 | hw1
  · exfalso
    obtain ⟨P, hP, -⟩ := pangRefutes_of_dag hG
    obtain ⟨C, hCF, -⟩ := unsat_of_refutes hP 0
    have hC : C = [] := List.eq_nil_of_length_eq_zero (by have := hw C hCF; omega)
    exact nil_not_mem_of_not_std hPC (hC ▸ hCF)
  · exact pangThm11_dag n F w D hw (by omega) (by omega) hPC G hG

end ResXor
