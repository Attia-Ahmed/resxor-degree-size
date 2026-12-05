/-
Copyright (c) 2026 Attia Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Attia Ahmed
-/

module

public import ResXor.Approx
public import ResXor.MLBasis

/-!
# Common annihilator (Pang's Theorem 4.3 at `p = 2`, `d = 1`)

`η = N(K-1) / (2 N(K))` with `N(k) = dim LowDeg k` (`eta`).

* `codim_ratio` — Pang's Lemma 4.1 for the annihilator spaces: `c_P(K) N(K-1) ≤ c_P(K-1) N(K)`.
* `exists_approx` — `t` approximator steps (Lemma 4.2 iterated): `c_P(K) ≤ (1 - η)^t · h_K` where
  `h_K = dim LowDeg K - dim (I ∩ LowDeg K)`.
* `common_annihilator` — if `S (1 - η)^t < 1` for a list of `S` lines and `1 ∉ I`, there is `φ` of degree `≤ K`
  outside `I` and approximators `P L` with `φ · gEq e · P L ∈ I` for every equation `e` of every line `L`.
-/

@[expose] public section

namespace ResXor

open Module

variable {n D : ℕ}

/-- Pang's `η` at `p = 2`, `d = 1`: `N(K-1) / (2 N(K))`. -/
noncomputable def eta (n K : ℕ) : ℝ :=
  (finrank (ZMod 2) (LowDeg (Fin n) (K - 1)) : ℝ) / (2 * finrank (ZMod 2) (LowDeg (Fin n) K))

theorem finrank_lowDeg_pos (n k : ℕ) : 0 < finrank (ZMod 2) (LowDeg (Fin n) k) := by
  rw [finrank_lowDeg]
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, by simp, by simp⟩

theorem one_sub_eta (n K : ℕ) : 1 - eta n K =
    (2 * (finrank (ZMod 2) (LowDeg (Fin n) K) : ℝ) - finrank (ZMod 2) (LowDeg (Fin n) (K - 1))) /
      (2 * finrank (ZMod 2) (LowDeg (Fin n) K)) := by
  have h0 : (0 : ℝ) < finrank (ZMod 2) (LowDeg (Fin n) K) := by exact_mod_cast finrank_lowDeg_pos n K
  unfold eta
  rw [sub_div, div_self (by positivity)]

theorem one_sub_eta_nonneg (n K : ℕ) : 0 ≤ 1 - eta n K := by
  have h0 : (0 : ℝ) < finrank (ZMod 2) (LowDeg (Fin n) K) := by exact_mod_cast finrank_lowDeg_pos n K
  have h1 : (finrank (ZMod 2) (LowDeg (Fin n) (K - 1)) : ℝ) ≤ finrank (ZMod 2) (LowDeg (Fin n) K) := by
    exact_mod_cast Submodule.finrank_mono (lowDeg_mono (ι := Fin n) (Nat.sub_le K 1))
  rw [one_sub_eta]
  apply div_nonneg <;> linarith

/-- **Pang's Lemma 4.1** for the annihilator spaces. -/
theorem codim_ratio (I : PseudoIdeal n D) (L : LinClause n) {P : Fn n} {a K : ℕ}
    (hP : P ∈ LowDeg (Fin n) a) (hK : 1 ≤ K) (hbud : K + a + 1 ≤ D) :
    codim I L P K * finrank (ZMod 2) (LowDeg (Fin n) (K - 1)) ≤
      codim I L P (K - 1) * finrank (ZMod 2) (LowDeg (Fin n) K) := by
  have h := hilbert_ratio (annZ I L P K) K (annZ_le I L P K) (annZ_mul_var I L hP hK hbud)
  rw [annZ_inf_lowDeg I L P (Nat.sub_le K 1)] at h
  exact h

/-- **Lemma 4.2 iterated `t` times.** -/
theorem exists_approx (I : PseudoIdeal n D) (L : LinClause n) {K t : ℕ} (hK : 1 ≤ K)
    (hbud : K + t + 2 ≤ D) : ∃ P, IsApprox L t P ∧ (codim I L P K : ℝ) ≤
      (1 - eta n K) ^ t * ((finrank (ZMod 2) (LowDeg (Fin n) K) -
        finrank (ZMod 2) ↥(I.carrier ⊓ LowDeg (Fin n) K) : ℕ) : ℝ) := by
  have hN0 : (0 : ℝ) < finrank (ZMod 2) (LowDeg (Fin n) K) := by exact_mod_cast finrank_lowDeg_pos n K
  have hη0 := one_sub_eta_nonneg n K
  suffices H : ∀ j ≤ t, ∃ P, IsApprox L j P ∧ (codim I L P K : ℝ) ≤
      (1 - eta n K) ^ j * ((finrank (ZMod 2) (LowDeg (Fin n) K) -
        finrank (ZMod 2) ↥(I.carrier ⊓ LowDeg (Fin n) K) : ℕ) : ℝ) from H t le_rfl
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨1, isApprox_one L 0, ?_⟩
    have h1 := Submodule.finrank_mono (inf_le_annZ I L (one_mem_lowDeg 0) (by omega : K + 1 + 0 ≤ D))
    have h2 : codim I L 1 K ≤ finrank (ZMod 2) (LowDeg (Fin n) K) -
        finrank (ZMod 2) ↥(I.carrier ⊓ LowDeg (Fin n) K) := by
      unfold codim; omega
    rw [pow_zero, one_mul]
    exact_mod_cast h2
  | succ j ih =>
    intro hj
    obtain ⟨P, hP, hc⟩ := ih (by omega)
    obtain ⟨q, hq, hstep⟩ := approx_step I L hP.mem_lowDeg hK (by omega : K + j + 2 ≤ D)
    refine ⟨P * (1 + q), hP.mul hq, ?_⟩
    have hratio := codim_ratio I L hP.mem_lowDeg hK (by omega : K + j + 1 ≤ D)
    have e1 : (2 * codim I L (P * (1 + q)) K + codim I L P (K - 1) : ℝ) ≤ 2 * codim I L P K := by
      exact_mod_cast hstep
    have e2 : (codim I L P K * finrank (ZMod 2) (LowDeg (Fin n) (K - 1)) : ℝ) ≤
        codim I L P (K - 1) * finrank (ZMod 2) (LowDeg (Fin n) K) := by
      exact_mod_cast hratio
    have hc' : (codim I L (P * (1 + q)) K : ℝ) ≤ codim I L P K * (1 - eta n K) := by
      rw [one_sub_eta, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right e1 hN0.le]
    calc (codim I L (P * (1 + q)) K : ℝ) ≤ codim I L P K * (1 - eta n K) := hc'
      _ ≤ (1 - eta n K) ^ j * ((finrank (ZMod 2) (LowDeg (Fin n) K) -
            finrank (ZMod 2) ↥(I.carrier ⊓ LowDeg (Fin n) K) : ℕ) : ℝ) * (1 - eta n K) :=
          mul_le_mul_of_nonneg_right hc hη0
      _ = (1 - eta n K) ^ (j + 1) * ((finrank (ZMod 2) (LowDeg (Fin n) K) -
            finrank (ZMod 2) ↥(I.carrier ⊓ LowDeg (Fin n) K) : ℕ) : ℝ) := by ring

section Inter

variable (I : PseudoIdeal n D) (Pf : LinClause n → Fn n) (K : ℕ)

/-- Intersection of the annihilator spaces of the lines of `l`, inside `LowDeg K`. -/
def interAnn : List (LinClause n) → Submodule (ZMod 2) (Fn n)
  | [] => LowDeg (Fin n) K
  | L :: l => annZ I L (Pf L) K ⊓ interAnn l

theorem interAnn_le (l : List (LinClause n)) : interAnn I Pf K l ≤ LowDeg (Fin n) K := by
  cases l with
  | nil => exact le_rfl
  | cons L l => exact inf_le_left.trans (annZ_le I L (Pf L) K)

theorem mem_annZ_of_mem_interAnn {l : List (LinClause n)} {φ : Fn n} (h : φ ∈ interAnn I Pf K l)
    {L : LinClause n} (hL : L ∈ l) : φ ∈ annZ I L (Pf L) K := by
  induction l with
  | nil => simp at hL
  | cons L' l ih =>
    simp only [interAnn, Submodule.mem_inf] at h
    rcases List.mem_cons.mp hL with rfl | hL
    · exact h.1
    · exact ih h.2 hL

theorem finrank_interAnn (B : ℝ) (l : List (LinClause n))
    (hB : ∀ L ∈ l, (codim I L (Pf L) K : ℝ) ≤ B) :
    (finrank (ZMod 2) (LowDeg (Fin n) K) : ℝ) ≤ finrank (ZMod 2) (interAnn I Pf K l) + l.length * B := by
  induction l with
  | nil =>
    simp only [interAnn, List.length_nil, Nat.cast_zero, zero_mul, add_zero]
    exact le_refl _
  | cons L l ih =>
    have ih' := ih (fun L' hL' => hB L' (List.mem_cons_of_mem L hL'))
    have hBL := hB L (by simp)
    have e1 : finrank (ZMod 2) ↥(annZ I L (Pf L) K ⊔ interAnn I Pf K l) +
        finrank (ZMod 2) ↥(annZ I L (Pf L) K ⊓ interAnn I Pf K l) =
        finrank (ZMod 2) (annZ I L (Pf L) K) + finrank (ZMod 2) (interAnn I Pf K l) :=
      Submodule.finrank_sup_add_finrank_inf_eq (annZ I L (Pf L) K) (interAnn I Pf K l)
    have e2 : finrank (ZMod 2) ↥(annZ I L (Pf L) K ⊔ interAnn I Pf K l) ≤
        finrank (ZMod 2) (LowDeg (Fin n) K) :=
      Submodule.finrank_mono (sup_le (annZ_le I L (Pf L) K) (interAnn_le I Pf K l))
    have e3 := finrank_annZ_le I L (Pf L) K
    have hc : (codim I L (Pf L) K : ℝ) =
        (finrank (ZMod 2) (LowDeg (Fin n) K) : ℝ) - finrank (ZMod 2) (annZ I L (Pf L) K) := by
      unfold codim; rw [Nat.cast_sub e3]
    have e1' : (finrank (ZMod 2) ↥(annZ I L (Pf L) K ⊔ interAnn I Pf K l) : ℝ) +
        finrank (ZMod 2) ↥(annZ I L (Pf L) K ⊓ interAnn I Pf K l) =
        finrank (ZMod 2) (annZ I L (Pf L) K) + finrank (ZMod 2) (interAnn I Pf K l) := by
      exact_mod_cast e1
    have e2' : (finrank (ZMod 2) ↥(annZ I L (Pf L) K ⊔ interAnn I Pf K l) : ℝ) ≤
        finrank (ZMod 2) (LowDeg (Fin n) K) := by exact_mod_cast e2
    show (finrank (ZMod 2) (LowDeg (Fin n) K) : ℝ) ≤
      finrank (ZMod 2) ↥(annZ I L (Pf L) K ⊓ interAnn I Pf K l) + ((l.length + 1 : ℕ) : ℝ) * B
    push_cast
    rw [add_mul, one_mul]
    linarith

end Inter

/-- **Pang's Theorem 4.3 (p = 2, d = 1).** A common annihilator for `S` lines exists once
`S (1 - η)^t < 1`. -/
theorem common_annihilator (I : PseudoIdeal n D) (hI1 : (1 : Fn n) ∉ I.carrier) (Ls : List (LinClause n))
    {K t : ℕ} (hK : 1 ≤ K) (hbud : K + t + 2 ≤ D) (hS : (Ls.length : ℝ) * (1 - eta n K) ^ t < 1) :
    ∃ φ : Fn n, φ ∈ LowDeg (Fin n) K ∧ φ ∉ I.carrier ∧ ∃ P : LinClause n → Fn n,
      (∀ L ∈ Ls, IsApprox L t (P L)) ∧ ∀ L ∈ Ls, ∀ e ∈ L, φ * gEq e * P L ∈ I.carrier := by
  choose Pf hPf hcod using fun L => exists_approx I L hK hbud (t := t)
  have hlt : I.carrier ⊓ LowDeg (Fin n) K < LowDeg (Fin n) K := by
    refine lt_of_le_of_ne inf_le_right ?_
    intro heq
    have h1 : (1 : Fn n) ∈ I.carrier ⊓ LowDeg (Fin n) K := by rw [heq]; exact one_mem_lowDeg K
    exact hI1 h1.1
  have hfin := Submodule.finrank_lt_finrank_of_lt hlt
  have hnot : ¬ interAnn I Pf K Ls ≤ I.carrier ⊓ LowDeg (Fin n) K := by
    intro hle
    have e1 : (finrank (ZMod 2) (interAnn I Pf K Ls) : ℝ) ≤
        finrank (ZMod 2) ↥(I.carrier ⊓ LowDeg (Fin n) K) := by
      exact_mod_cast Submodule.finrank_mono hle
    have e2 := finrank_interAnn I Pf K _ Ls (fun L _ => hcod L)
    have hh : (((finrank (ZMod 2) (LowDeg (Fin n) K) -
        finrank (ZMod 2) ↥(I.carrier ⊓ LowDeg (Fin n) K) : ℕ) : ℝ)) =
        (finrank (ZMod 2) (LowDeg (Fin n) K) : ℝ) - finrank (ZMod 2) ↥(I.carrier ⊓ LowDeg (Fin n) K) :=
      Nat.cast_sub hfin.le
    have hpos : (0 : ℝ) < ((finrank (ZMod 2) (LowDeg (Fin n) K) -
        finrank (ZMod 2) ↥(I.carrier ⊓ LowDeg (Fin n) K) : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt hfin
    nlinarith [mul_lt_mul_of_pos_right hS hpos]
  obtain ⟨φ, hφW, hφn⟩ := SetLike.not_le_iff_exists.mp hnot
  refine ⟨φ, interAnn_le I Pf K Ls hφW, fun hI => hφn ⟨hI, interAnn_le I Pf K Ls hφW⟩, Pf,
    fun L _ => hPf L, fun L hL e he => (mem_annZ_of_mem_interAnn I Pf K hφW hL).2 e he⟩

end ResXor
