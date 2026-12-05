/-
Copyright (c) 2026 Attia Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Attia Ahmed
-/

module

public import ResXor.Basic
public import ResXor.PangV2

/-!
# Standard polynomial calculus gives a pseudo-ideal (Pang, Facts 2.1 and 2.2)

The lines derivable in degree-`D` standard polynomial calculus (`StdPCDerivable D (QF F)`, Pang §1) are linked to
the function model of `Basic.lean`:

* `stdCarrier D Q` — the derivable lines together with `0`, a subspace of polynomials of total degree `≤ D`.
* `mul_mem_stdCarrier` — absorption (Pang's Fact 2.1): `p` derivable and `deg q + deg p ≤ D` give `q * p`.
* `mem_stdCarrier_of_eval_zero` — Boolean completeness (Pang's Fact 2.2): a polynomial of total degree `≤ D` that
  vanishes on the cube is derivable from the Boolean axioms (`D ≥ 2`).
* `exists_ml_of_lowDeg` — every function of degree `≤ k` is the value of a multilinear polynomial of total degree
  `≤ k`.
* `exists_pseudoIdeal` — if `Q(F) ⊬_D 1`, the values of the derivable lines form a degree-`D` pseudo-ideal that
  avoids `1` and contains every clause falsity function of length `≤ D`.

No `sorry`, no axioms beyond the standard three.
-/

@[expose] public section

namespace ResXor

open MvPolynomial

variable {n : ℕ}

/-! ## 1. The derivable lines as a subspace -/

section Carrier

/-- The degree-`D` derivable lines from `Q`, together with `0`. -/
def stdCarrier (D : ℕ) (Q : Set (MvPolynomial (Fin n) (ZMod 2))) :
    Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)) where
  carrier := {p | p = 0 ∨ StdPCDerivable D Q p}
  add_mem' := by
    intro p q hp hq
    simp only [Set.mem_ofPred_eq] at hp hq ⊢
    rcases hp with rfl | hp
    · simpa using hq
    · rcases hq with rfl | hq
      · exact Or.inr (by simpa using hp)
      · exact Or.inr (by simpa using StdPCDerivable.lin 1 1 hp hq)
  zero_mem' := Or.inl rfl
  smul_mem' := by
    intro c p hp
    simp only [Set.mem_ofPred_eq] at hp ⊢
    rcases hp with rfl | hp
    · exact Or.inl (smul_zero c)
    · exact Or.inr (by simpa using StdPCDerivable.lin c 0 hp hp)

variable {D : ℕ} {Q : Set (MvPolynomial (Fin n) (ZMod 2))}

theorem mem_stdCarrier {p : MvPolynomial (Fin n) (ZMod 2)} :
    p ∈ stdCarrier D Q ↔ p = 0 ∨ StdPCDerivable D Q p := Iff.rfl

/-- Every derivable line has total degree `≤ D`. -/
theorem std_totalDegree_le {p : MvPolynomial (Fin n) (ZMod 2)} (h : StdPCDerivable D Q p) :
    p.totalDegree ≤ D := by
  induction h with
  | @ax q _ hdeg => exact hdeg
  | @lin f g a b _ _ ihf ihg =>
    exact (totalDegree_add _ _).trans
      (max_le ((totalDegree_smul_le _ _).trans ihf) ((totalDegree_smul_le _ _).trans ihg))
  | @mulX f i _ hdeg _ => exact hdeg

theorem mem_stdCarrier_totalDegree {p : MvPolynomial (Fin n) (ZMod 2)} (hp : p ∈ stdCarrier D Q) :
    p.totalDegree ≤ D := by
  rcases mem_stdCarrier.mp hp with rfl | h
  · simp
  · exact std_totalDegree_le h

theorem X_mul_mem {p : MvPolynomial (Fin n) (ZMod 2)} (hp : p ∈ stdCarrier D Q) (i : Fin n)
    (hdeg : (X i * p).totalDegree ≤ D) : X i * p ∈ stdCarrier D Q := by
  rcases mem_stdCarrier.mp hp with rfl | hp
  · rw [mul_zero]; exact zero_mem _
  · exact mem_stdCarrier.mpr (Or.inr (StdPCDerivable.mulX i hp hdeg))

/-- **Absorption** (Pang, Fact 2.1). -/
theorem mul_mem_stdCarrier {p : MvPolynomial (Fin n) (ZMod 2)} (hp : p ∈ stdCarrier D Q)
    (q : MvPolynomial (Fin n) (ZMod 2)) (hdeg : q.totalDegree + p.totalDegree ≤ D) :
    q * p ∈ stdCarrier D Q := by
  have hmono : ∀ (s : Fin n →₀ ℕ) (a : ZMod 2),
      (monomial s a).totalDegree + p.totalDegree ≤ D → monomial s a * p ∈ stdCarrier D Q := by
    refine induction_on_monomial
      (motive := fun q => q.totalDegree + p.totalDegree ≤ D → q * p ∈ stdCarrier D Q) ?_ ?_
    · intro a _
      rw [C_mul']; exact Submodule.smul_mem _ a hp
    · intro q i ih hd
      by_cases hq : q = 0
      · rw [hq, zero_mul, zero_mul]; exact zero_mem _
      · have hX : (q * X i).totalDegree = q.totalDegree + 1 := by
          rw [totalDegree_mul_of_isDomain hq (X_ne_zero i), totalDegree_X]
        have h1 : q * p ∈ stdCarrier D Q := ih (by omega)
        rw [show q * X i * p = X i * (q * p) by ring]
        refine X_mul_mem h1 i ?_
        have h2 := totalDegree_mul (X i : MvPolynomial (Fin n) (ZMod 2)) (q * p)
        have h3 := totalDegree_mul q p
        rw [totalDegree_X] at h2
        omega
  rw [q.as_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun s hs => hmono s _ ?_
  have := (totalDegree_monomial_le s (q.coeff s)).trans (le_totalDegree hs)
  omega

end Carrier

/-! ## 2. Boolean completeness (Pang, Fact 2.2) -/

section Boolean

variable {D : ℕ} {Q : Set (MvPolynomial (Fin n) (ZMod 2))}

theorem boolPoly_totalDegree_le (i : Fin n) :
    (X i ^ 2 - X i : MvPolynomial (Fin n) (ZMod 2)).totalDegree ≤ 2 :=
  (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X_pow]) (by rw [totalDegree_X]; omega))

theorem pow_sub_mem (hD : 2 ≤ D)
    (hB : ∀ i : Fin n, (X i ^ 2 - X i : MvPolynomial (Fin n) (ZMod 2)) ∈ Q) (i : Fin n) :
    ∀ k, 1 ≤ k → k ≤ D → (X i ^ k - X i : MvPolynomial (Fin n) (ZMod 2)) ∈ stdCarrier D Q := by
  have hb : (X i ^ 2 - X i : MvPolynomial (Fin n) (ZMod 2)) ∈ stdCarrier D Q :=
    mem_stdCarrier.mpr (Or.inr (StdPCDerivable.ax (hB i) ((boolPoly_totalDegree_le i).trans hD)))
  intro k hk1
  induction k, hk1 using Nat.le_induction with
  | base => intro _; rw [pow_one, sub_self]; exact zero_mem _
  | succ k hk ih =>
    intro hkD
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have e : (X i ^ (j + 1 + 1) - X i : MvPolynomial (Fin n) (ZMod 2)) =
        X i ^ j * (X i ^ 2 - X i) + (X i ^ (j + 1) - X i) := by ring
    rw [e]
    refine add_mem (mul_mem_stdCarrier hb _ ?_) (ih (by omega))
    rw [totalDegree_X_pow]
    have := boolPoly_totalDegree_le i
    omega

/-- `∏_{i ∈ S} X_i^{e_i} - ∏_{i ∈ S} X_i` is derivable when every `e_i ≥ 1` and `∑ e_i ≤ D`. -/
theorem prod_pow_sub_prod_mem (hD : 2 ≤ D)
    (hB : ∀ i : Fin n, (X i ^ 2 - X i : MvPolynomial (Fin n) (ZMod 2)) ∈ Q) (e : Fin n → ℕ) :
    ∀ S : Finset (Fin n), (∀ i ∈ S, 1 ≤ e i) → ∑ i ∈ S, e i ≤ D →
      (∏ i ∈ S, X i ^ e i - ∏ i ∈ S, X i : MvPolynomial (Fin n) (ZMod 2)) ∈ stdCarrier D Q := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro _ _; rw [Finset.prod_empty, Finset.prod_empty, sub_self]; exact zero_mem _
  | insert a S ha ih =>
    intro he hsum
    rw [Finset.sum_insert ha] at hsum
    have heS : ∀ i ∈ S, 1 ≤ e i := fun i hi => he i (Finset.mem_insert_of_mem hi)
    have hea : 1 ≤ e a := he a (Finset.mem_insert_self a S)
    have hcard : S.card ≤ ∑ i ∈ S, e i := by
      rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum heS
    have hdP : (∏ i ∈ S, X i ^ e i : MvPolynomial (Fin n) (ZMod 2)).totalDegree ≤ ∑ i ∈ S, e i :=
      (totalDegree_finsetProd _ _).trans
        (le_of_eq (Finset.sum_congr rfl fun i _ => totalDegree_X_pow i (e i)))
    have hdX : (∏ i ∈ S, X i : MvPolynomial (Fin n) (ZMod 2)).totalDegree ≤ S.card := by
      refine (totalDegree_finsetProd _ _).trans ?_
      rw [Finset.card_eq_sum_ones]
      exact le_of_eq (Finset.sum_congr rfl fun i _ => totalDegree_X i)
    have hdiff : (∏ i ∈ S, X i ^ e i - ∏ i ∈ S, X i : MvPolynomial (Fin n) (ZMod 2)).totalDegree ≤
        ∑ i ∈ S, e i := (totalDegree_sub _ _).trans (max_le hdP (hdX.trans hcard))
    have hdA : (X a ^ e a - X a : MvPolynomial (Fin n) (ZMod 2)).totalDegree ≤ e a :=
      (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X_pow]) (by rw [totalDegree_X]; exact hea))
    have e1 : (∏ i ∈ insert a S, X i ^ e i - ∏ i ∈ insert a S, X i : MvPolynomial (Fin n) (ZMod 2)) =
        X a ^ e a * (∏ i ∈ S, X i ^ e i - ∏ i ∈ S, X i) + (∏ i ∈ S, X i) * (X a ^ e a - X a) := by
      rw [Finset.prod_insert ha, Finset.prod_insert ha]; ring
    rw [e1]
    refine add_mem (mul_mem_stdCarrier (ih heS (by omega)) _ ?_)
      (mul_mem_stdCarrier (pow_sub_mem hD hB a (e a) hea (by omega)) _ ?_)
    · rw [totalDegree_X_pow]; omega
    · omega

/-- The multilinear monomial `∏_{i ∈ S} X_i`. -/
noncomputable def mlX (S : Finset (Fin n)) : MvPolynomial (Fin n) (ZMod 2) := ∏ i ∈ S, X i

theorem evalLin_mlX (S : Finset (Fin n)) : evalLin (mlX S) = mono S := by
  funext x; simp [evalLin_apply, mlX, mono]

theorem mlX_totalDegree (S : Finset (Fin n)) : (mlX S).totalDegree ≤ S.card := by
  refine (totalDegree_finsetProd _ _).trans ?_
  rw [Finset.card_eq_sum_ones]
  exact le_of_eq (Finset.sum_congr rfl fun i _ => totalDegree_X i)

theorem isMultilinear_zero : IsMultilinear (0 : MvPolynomial (Fin n) (ZMod 2)) := by
  intro m hm; simp at hm

theorem isMultilinear_add {p q : MvPolynomial (Fin n) (ZMod 2)} (hp : IsMultilinear p)
    (hq : IsMultilinear q) : IsMultilinear (p + q) := by
  classical
  intro m hm i
  rcases Finset.mem_union.mp (support_add hm) with h | h
  · exact hp m h i
  · exact hq m h i

theorem isMultilinear_smul {p : MvPolynomial (Fin n) (ZMod 2)} (c : ZMod 2) (hp : IsMultilinear p) :
    IsMultilinear (c • p) := by
  intro m hm i; exact hp m (support_smul hm) i

theorem isMultilinear_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin n) (ZMod 2))
    (h : ∀ i ∈ s, IsMultilinear (f i)) : IsMultilinear (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isMultilinear_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isMultilinear_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isMultilinear_mlX (S : Finset (Fin n)) : IsMultilinear (mlX S) := by
  have h : mlX S = monomial (∑ i ∈ S, Finsupp.single i 1) 1 := by
    rw [monomial_sum_one]; rfl
  intro m hm j
  rw [h] at hm
  have hm' := Finset.mem_singleton.mp (support_monomial_subset hm)
  subst hm'
  rw [Finsupp.finsetSum_apply]
  by_cases hj : j ∈ S
  · rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb])
      (fun h' => absurd hj h')]
    simp
  · rw [Finset.sum_eq_zero (fun b hb => by
      have : b ≠ j := fun hbj => hj (hbj ▸ hb)
      simp [this])]
    omega

/-- Every function of degree `≤ k` is the value of a multilinear polynomial of total degree `≤ k`. -/
theorem exists_ml_of_lowDeg {k : ℕ} {f : Fn n} (hf : f ∈ LowDeg (Fin n) k) :
    ∃ q : MvPolynomial (Fin n) (ZMod 2), IsMultilinear q ∧ q.totalDegree ≤ k ∧ evalLin q = f := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨S, hS, rfl⟩ := hg
    exact ⟨mlX S, isMultilinear_mlX S, (mlX_totalDegree S).trans hS, evalLin_mlX S⟩
  | zero => exact ⟨0, isMultilinear_zero, by simp, map_zero _⟩
  | add g₁ g₂ _ _ h₁ h₂ =>
    obtain ⟨q₁, m₁, d₁, e₁⟩ := h₁
    obtain ⟨q₂, m₂, d₂, e₂⟩ := h₂
    exact ⟨q₁ + q₂, isMultilinear_add m₁ m₂, (totalDegree_add _ _).trans (max_le d₁ d₂),
      by rw [map_add, e₁, e₂]⟩
  | smul c g _ h =>
    obtain ⟨q, m, d, e⟩ := h
    exact ⟨c • q, isMultilinear_smul c m, (totalDegree_smul_le _ _).trans d, by rw [map_smul, e]⟩

/-- Multilinear reduction `x_i^k ↦ x_i`. -/
noncomputable def red (p : MvPolynomial (Fin n) (ZMod 2)) : MvPolynomial (Fin n) (ZMod 2) :=
  ∑ m ∈ p.support, p.coeff m • mlX m.support

theorem isMultilinear_red (p : MvPolynomial (Fin n) (ZMod 2)) : IsMultilinear (red p) :=
  isMultilinear_sum _ _ fun _ _ => isMultilinear_smul _ (isMultilinear_mlX _)

theorem evalLin_red (p : MvPolynomial (Fin n) (ZMod 2)) : evalLin (red p) = evalLin p := by
  conv_rhs => rw [p.as_sum]
  simp only [red, map_sum, map_smul, evalLin_mlX, evalLin_monomial]

theorem sub_red_mem (hD : 2 ≤ D)
    (hB : ∀ i : Fin n, (X i ^ 2 - X i : MvPolynomial (Fin n) (ZMod 2)) ∈ Q)
    {p : MvPolynomial (Fin n) (ZMod 2)} (hp : p.totalDegree ≤ D) : p - red p ∈ stdCarrier D Q := by
  have e : p - red p = ∑ m ∈ p.support, p.coeff m • (monomial m 1 - mlX m.support) := by
    simp only [red, smul_sub, smul_monomial, smul_eq_mul, mul_one]
    rw [Finset.sum_sub_distrib, ← p.as_sum]
  rw [e]
  refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ ?_
  rw [← prod_X_pow_eq_monomial]
  exact prod_pow_sub_prod_mem hD hB m m.support
    (fun i hi => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)) ((le_totalDegree hm).trans hp)

/-- **Boolean completeness** (Pang, Fact 2.2): a polynomial of total degree `≤ D` vanishing on the cube is
derivable in degree `D` from the Boolean axioms. -/
theorem mem_stdCarrier_of_eval_zero (hD : 2 ≤ D)
    (hB : ∀ i : Fin n, (X i ^ 2 - X i : MvPolynomial (Fin n) (ZMod 2)) ∈ Q)
    {p : MvPolynomial (Fin n) (ZMod 2)} (hp : p.totalDegree ≤ D) (h0 : evalLin p = 0) :
    p ∈ stdCarrier D Q := by
  have hred : red p = 0 := by
    refine eq_zero_of_eval_zero_at_prod_finset (red p) (fun _ => Finset.univ) (fun i => ?_) (fun x _ => ?_)
    · have h2 : (Finset.univ : Finset (ZMod 2)).card = 2 := by simp
      rw [h2]
      exact Nat.lt_succ_of_le (degreeOf_le_iff.mpr fun m hm => isMultilinear_red p m hm i)
    · have := congrFun (evalLin_red p) x
      rw [h0] at this
      exact this
  have := sub_red_mem hD hB hp
  rwa [hred, sub_zero] at this

end Boolean

/-! ## 3. The pseudo-ideal of degree-`D` standard PC -/

section Ideal

variable {D : ℕ} {F : List (LinClause n)}

theorem boolAx_mem_QF (i : Fin n) : (X i ^ 2 - X i : MvPolynomial (Fin n) (ZMod 2)) ∈ QF F :=
  Or.inl ⟨i, rfl⟩

theorem evalLin_mul (p q : MvPolynomial (Fin n) (ZMod 2)) :
    evalLin (p * q) = evalLin p * evalLin q := by
  funext x; simp [evalLin_apply]

/-- The values on the cube of the degree-`D` standard-PC lines from `Q(F)`. -/
noncomputable def stdIdeal (hD : 2 ≤ D) (F : List (LinClause n)) : PseudoIdeal n D where
  carrier := (stdCarrier D (QF F)).map evalLin
  le_lowDeg := by
    intro f hf
    obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hf
    exact evalLin_mem_lowDeg p (mem_stdCarrier_totalDegree hp)
  absorb := by
    intro a b f g hf hfa hgb hab
    obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hf
    obtain ⟨q, -, hqdeg, hqf⟩ := exists_ml_of_lowDeg hfa
    obtain ⟨r, -, hrdeg, hrg⟩ := exists_ml_of_lowDeg hgb
    have hq : q ∈ stdCarrier D (QF F) := by
      have h1 : q - p ∈ stdCarrier D (QF F) := mem_stdCarrier_of_eval_zero hD boolAx_mem_QF
        ((totalDegree_sub _ _).trans (max_le (hqdeg.trans (by omega)) (mem_stdCarrier_totalDegree hp)))
        (by rw [map_sub, hqf, sub_self])
      have h2 := add_mem h1 hp
      rwa [sub_add_cancel] at h2
    refine Submodule.mem_map.mpr ⟨r * q, mul_mem_stdCarrier hq r (by omega), ?_⟩
    rw [evalLin_mul, hrg, hqf, mul_comm]

/-- **Link to the function model.** If `Q(F) ⊬_D 1` in standard PC, the values of the derivable lines form a
degree-`D` pseudo-ideal that avoids `1` and contains every clause falsity function of length `≤ D`. -/
theorem exists_pseudoIdeal {n D : ℕ} {F : List (LinClause n)} (hD : 2 ≤ D)
    (h : ¬ StdPCDerivable D (QF F) 1) :
    ∃ I : PseudoIdeal n D, (1 : Fn n) ∉ I.carrier ∧ ∀ C ∈ F, C.length ≤ D → C.falsePoly ∈ I.carrier := by
  refine ⟨stdIdeal hD F, ?_, ?_⟩
  · intro h1
    obtain ⟨p, hp, hp1⟩ := Submodule.mem_map.mp h1
    have h2 : (1 : MvPolynomial (Fin n) (ZMod 2)) - p ∈ stdCarrier D (QF F) := by
      refine mem_stdCarrier_of_eval_zero hD boolAx_mem_QF
        ((totalDegree_sub _ _).trans (max_le (by rw [totalDegree_one]; omega)
          (mem_stdCarrier_totalDegree hp))) ?_
      funext x
      have hx := congrFun hp1 x
      simp only [evalLin_apply, Pi.one_apply] at hx
      simp [evalLin_apply, hx]
    have h3 := add_mem h2 hp
    rw [sub_add_cancel] at h3
    rcases mem_stdCarrier.mp h3 with h4 | h4
    · exact one_ne_zero h4
    · exact h h4
  · intro C hC hlen
    obtain ⟨q, hqml, hqdeg, hqf⟩ := exists_ml_of_lowDeg (falsePoly_lowDeg C)
    have hqQ : q ∈ QF F := Or.inr ⟨hqml, C, hC, fun x => congrFun hqf x⟩
    exact Submodule.mem_map.mpr
      ⟨q, mem_stdCarrier.mpr (Or.inr (StdPCDerivable.ax hqQ (hqdeg.trans hlen))), hqf⟩

end Ideal

end ResXor
