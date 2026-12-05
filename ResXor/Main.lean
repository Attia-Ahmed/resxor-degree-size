/-
Copyright (c) 2026 Attia Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Attia Ahmed
-/

module

public import ResXor.Annihilator
public import ResXor.Simulation
public import ResXor.StdLink

/-!
# Pang's Corollary 1.3 at `p = 2`, `r = 1`: proof of `PangCor13_v2` and the sharp form

* `pangSeq_sound` — every line of a `PangSeq` holds at every common solution of the initial clauses.
* `one_mem_of_unsat` — completeness of a pseudo-ideal of degree `D ≥ n + w` on an unsatisfiable `F`
  (`δ_a · q_C = δ_a`, `∑_a δ_a = 1`).
* `lowDeg_ratio` — `K · N(K) ≤ (n + 1) · N(K - 1)` for `1 ≤ K ≤ n + 1` (Pang's §6 count).
* `pang_lower_bound` — for every degree-`D` pseudo-ideal `I` with `1 ∉ I` containing the clause functions of `F`
  (width `≤ w`, `32 w ≤ D`), every `PangSeq` refutation of `F` has at least `exp(D² / (2048 n))` lines.
  Parameters `K = ⌊D/4⌋`, `t = ⌊D/8⌋`; the proof gives `ln S ≥ ⌊D/4⌋ ⌊D/8⌋ / (2 (n + 1))`.
* `pang_lower_bound_param`, `pang_lower_bound_sharp` — the free-parameter form and the sharp form
  (`K = ⌊(D-4)/2⌋`, `t = ⌊(D-4)/4⌋`): `exp(D² / (64 n))` lines when `4 w ≤ D` and `D ≥ 21`.
* `pangCor13_v2` — the statement `PangCor13_v2` of `PangV2.lean`, via `exists_pseudoIdeal`.
* `pangCor13_sharp`, `resxor_pc_of_size` — the sharp form under the standard-PC hypothesis, and its contrapositive.
-/

@[expose] public section

namespace ResXor

open Module

variable {n : ℕ}

/-! ### Soundness of `PangSeq` -/

/-- The linear clause `C` holds at `x`. -/
def LSat (C : LinClause n) (x : Fin n → ZMod 2) : Prop := ∃ e ∈ C, e.eval x = e.rhs

theorem falsePoly_eq_one_of_not_sat {C : LinClause n} {x : Fin n → ZMod 2} (h : ¬ LSat C x) :
    LinClause.falsePoly C x = 1 := by
  induction C with
  | nil => simp [LinClause.falsePoly]
  | cons e C ih =>
    rw [falsePoly_cons]
    show (e.eval x + e.rhs) * LinClause.falsePoly C x = 1
    have he : e.eval x ≠ e.rhs := fun h' => h ⟨e, by simp, h'⟩
    have hC : ¬ LSat C x := fun ⟨e', he', h'⟩ => h ⟨e', by simp [he'], h'⟩
    rw [ih hC, mul_one]
    have key : ∀ a b : ZMod 2, a ≠ b → a + b = 1 := by decide
    exact key _ _ he

theorem eval_eqLC (a b : ZMod 2) (e f : LinEq n) (x : Fin n → ZMod 2) :
    (eqLC a b e f).eval x = a * e.eval x + b * f.eval x := by
  simp only [eqLC, LinEq.eval, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]

theorem eval_eqSmul (c : ZMod 2) (e : LinEq n) (x : Fin n → ZMod 2) :
    (eqSmul c e).eval x = c * e.eval x := by
  simp only [eqSmul, LinEq.eval, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

theorem eval_of_coef_zero {e : LinEq n} (h : e.coef = 0) (x : Fin n → ZMod 2) : e.eval x = 0 := by
  simp [LinEq.eval, h]

/-- **Soundness.** -/
theorem pangSeq_sound {F L : List (LinClause n)} (h : PangSeq F L) {x : Fin n → ZMod 2}
    (hx : ∀ C ∈ F, LSat C x) : ∀ C ∈ L, LSat C x := by
  have step : ∀ {L : List (LinClause n)} {new : LinClause n}, (∀ C ∈ L, LSat C x) → LSat new x →
      ∀ C ∈ L ++ [new], LSat C x := by
    intro L new ih hnew C hC
    rcases List.mem_append.mp hC with h | h
    · exact ih C h
    · rw [List.mem_singleton.mp h]; exact hnew
  induction h with
  | nil => intro C hC; simp at hC
  | @ax L C _ hCF ih => exact step ih (hx C hCF)
  | @boolAx L i _ ih =>
    refine step ih ?_
    have hs : ∀ r : ZMod 2, (⟨Pi.single i 1, r⟩ : LinEq n).eval x = x i := by
      intro r; simp [LinEq.eval, Pi.single_apply]
    have hxi : x i = 0 ∨ x i = 1 := by
      have : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      exact this (x i)
    rcases hxi with h0 | h1
    · exact ⟨⟨Pi.single i 1, 0⟩, by simp, by rw [hs, h0]⟩
    · exact ⟨⟨Pi.single i 1, 1⟩, by simp, by rw [hs, h1]⟩
  | @zeroAx L _ ih =>
    exact step ih ⟨⟨0, 0⟩, by simp, by simp [LinEq.eval]⟩
  | @weaken L C B _ hC ih =>
    obtain ⟨e, he, hev⟩ := ih C hC
    exact step ih ⟨e, List.mem_append_right B he, hev⟩
  | @contract L C e _ hC ih =>
    obtain ⟨e', he', hev⟩ := ih _ hC
    refine step ih ⟨e', ?_, hev⟩
    simp only [List.mem_cons] at he' ⊢
    tauto
  | @perm L C C' _ hC hp ih =>
    obtain ⟨e, he, hev⟩ := ih C hC
    exact step ih ⟨e, hp.mem_iff.mp he, hev⟩
  | @dropFalse L C c _ hC h0 h1 ih =>
    obtain ⟨e, he, hev⟩ := ih _ hC
    refine step ih ⟨e, ?_, hev⟩
    rcases List.mem_cons.mp he with rfl | he
    · rw [eval_of_coef_zero h0] at hev; exact absurd hev.symm h1
    · exact he
  | @lincomb L C C' a b e f _ hC hC' ih =>
    obtain ⟨e₁, he₁, hev₁⟩ := ih _ hC
    obtain ⟨e₂, he₂, hev₂⟩ := ih _ hC'
    refine step ih ?_
    rcases List.mem_cons.mp he₁ with rfl | he₁
    · rcases List.mem_cons.mp he₂ with rfl | he₂
      · refine ⟨eqLC a b e₁ e₂, by simp, ?_⟩
        rw [eval_eqLC, hev₁, hev₂]; rfl
      · exact ⟨e₂, by simp [he₂], hev₂⟩
    · exact ⟨e₁, by simp [he₁], hev₁⟩
  | @mulConst L C c e _ hC ih =>
    obtain ⟨e', he', hev⟩ := ih _ hC
    refine step ih ?_
    rcases List.mem_cons.mp he' with rfl | he'
    · exact ⟨eqSmul c e', by simp, by rw [eval_eqSmul, hev]; rfl⟩
    · exact ⟨e', by simp [he'], hev⟩
  | @mulOfConst L C e g _ hC h0 ih =>
    obtain ⟨e', he', hev⟩ := ih _ hC
    refine step ih ?_
    rcases List.mem_cons.mp he' with rfl | he'
    · have hr : e'.rhs = 0 := by rw [← hev, eval_of_coef_zero h0]
      refine ⟨eqSmul e'.rhs g, by simp, ?_⟩
      rw [eval_eqSmul, hr]; simp [eqSmul]
    · exact ⟨e', by simp [he'], hev⟩

theorem unsat_of_refutes {F P : List (LinClause n)} (hP : PangRefutes F P) (x : Fin n → ZMod 2) :
    ∃ C ∈ F, ¬ LSat C x := by
  by_contra h
  push_neg at h
  obtain ⟨e, he, -⟩ := pangSeq_sound hP.1 h [] hP.2
  simp at he

/-! ### Completeness in degree `n + w` -/

theorem one_mem_of_unsat {D w : ℕ} (I : PseudoIdeal n D) {F : List (LinClause n)}
    (hax : ∀ C ∈ F, LinClause.falsePoly C ∈ I.carrier) (hw : ∀ C ∈ F, C.length ≤ w) (hD : n + w ≤ D)
    (hunsat : ∀ x, ∃ C ∈ F, ¬ LSat C x) : (1 : Fn n) ∈ I.carrier := by
  classical
  have hδ : ∀ a : Fin n → ZMod 2, (fun x => if x = a then (1 : ZMod 2) else 0) ∈ I.carrier := by
    intro a
    obtain ⟨C, hCF, hC⟩ := hunsat a
    have h1 : (fun x => if x = a then (1 : ZMod 2) else 0) =
        (fun x => if x = a then (1 : ZMod 2) else 0) * LinClause.falsePoly C := by
      funext x
      by_cases hxa : x = a
      · subst hxa; simp [falsePoly_eq_one_of_not_sat hC]
      · simp [hxa]
    rw [h1]
    have hδn : (fun x => if x = a then (1 : ZMod 2) else 0) ∈ LowDeg (Fin n) n := by
      rw [lowDeg_top]; exact Submodule.mem_top
    exact I.absorb' (hax C hCF) (lowDeg_mono (hw C hCF) (falsePoly_lowDeg C)) hδn (by omega)
  have hsum : (1 : Fn n) = ∑ a, (fun x => if x = a then (1 : ZMod 2) else 0) := by
    funext x; simp [Finset.sum_apply]
  rw [hsum]
  exact Submodule.sum_mem _ fun a _ => hδ a

/-! ### Parameters (Pang's §6) -/

theorem lowDeg_ratio (n K : ℕ) (hK1 : 1 ≤ K) (hKn : K ≤ n + 1) :
    K * finrank (ZMod 2) (LowDeg (Fin n) K) ≤ (n + 1) * finrank (ZMod 2) (LowDeg (Fin n) (K - 1)) := by
  rw [finrank_lowDeg, finrank_lowDeg]
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  rw [Nat.add_sub_cancel, Finset.sum_range_succ (fun j => n.choose j) (k + 1)]
  have h1 := Nat.choose_succ_right_eq n k
  have h2 : n.choose k ≤ ∑ j ∈ Finset.range (k + 1), n.choose j :=
    Finset.single_le_sum (f := fun j => n.choose j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_self k))
  have hnk : n - k + (k + 1) = n + 1 := by omega
  calc (k + 1) * (∑ j ∈ Finset.range (k + 1), n.choose j + n.choose (k + 1))
      = (k + 1) * (∑ j ∈ Finset.range (k + 1), n.choose j) + n.choose (k + 1) * (k + 1) := by ring
    _ = (k + 1) * (∑ j ∈ Finset.range (k + 1), n.choose j) + n.choose k * (n - k) := by rw [h1]
    _ ≤ (k + 1) * (∑ j ∈ Finset.range (k + 1), n.choose j) +
        (∑ j ∈ Finset.range (k + 1), n.choose j) * (n - k) := by gcongr
    _ = (n + 1) * (∑ j ∈ Finset.range (k + 1), n.choose j) := by rw [← hnk]; ring

theorem eta_ge (n K : ℕ) (hK1 : 1 ≤ K) (hKn : K ≤ n + 1) :
    (K : ℝ) / (2 * (n + 1)) ≤ eta n K := by
  have h0 : (0 : ℝ) < finrank (ZMod 2) (LowDeg (Fin n) K) := by exact_mod_cast finrank_lowDeg_pos n K
  have hr : (K : ℝ) * finrank (ZMod 2) (LowDeg (Fin n) K) ≤
      (n + 1) * finrank (ZMod 2) (LowDeg (Fin n) (K - 1)) := by
    exact_mod_cast lowDeg_ratio n K hK1 hKn
  unfold eta
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- `D² / (2048 n) ≤ ⌊D/4⌋ ⌊D/8⌋ / (2 (n + 1))` for `D ≥ 32`, `n ≥ 1`. -/
theorem param_bound (n D : ℕ) (hn : 1 ≤ n) (hD : 32 ≤ D) :
    (D : ℝ) ^ 2 / (2048 * n) ≤ ((D / 4 : ℕ) : ℝ) / (2 * (n + 1)) * ((D / 8 : ℕ) : ℝ) := by
  have h4 : (D : ℝ) ≤ 4 * ((D / 4 : ℕ) : ℝ) + 3 := by
    have : D ≤ 4 * (D / 4) + 3 := by omega
    exact_mod_cast this
  have h8 : (D : ℝ) ≤ 8 * ((D / 8 : ℕ) : ℝ) + 7 := by
    have : D ≤ 8 * (D / 8) + 7 := by omega
    exact_mod_cast this
  have hD' : (32 : ℝ) ≤ D := by exact_mod_cast hD
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hK0 : (0 : ℝ) ≤ ((D / 4 : ℕ) : ℝ) := Nat.cast_nonneg _
  have ht0 : (0 : ℝ) ≤ ((D / 8 : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hprod : ((D : ℝ) - 3) * (D - 7) ≤ 32 * (((D / 4 : ℕ) : ℝ) * ((D / 8 : ℕ) : ℝ)) := by
    nlinarith
  have hq : (4 : ℝ) * D ^ 2 ≤ 64 * ((D - 3) * (D - 7)) := by nlinarith
  have hX : (4 : ℝ) * D ^ 2 ≤ 2048 * (((D / 4 : ℕ) : ℝ) * ((D / 8 : ℕ) : ℝ)) := by linarith
  have h5 : (n : ℝ) * (4 * D ^ 2) ≤ n * (2048 * (((D / 4 : ℕ) : ℝ) * ((D / 8 : ℕ) : ℝ))) :=
    mul_le_mul_of_nonneg_left hX (by positivity)
  have h6 : (D : ℝ) ^ 2 * (2 * (n + 1)) ≤ D ^ 2 * (4 * n) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith [h5, h6]

/-! ### The lower bound -/

/-- **Pang's Corollary 1.3, p = 2, r = 1, for every degree-`D` pseudo-ideal.** -/
theorem pang_lower_bound {D w : ℕ} (I : PseudoIdeal n D) {F : List (LinClause n)}
    (hI1 : (1 : Fn n) ∉ I.carrier) (hax : ∀ C ∈ F, LinClause.falsePoly C ∈ I.carrier)
    (hw : ∀ C ∈ F, C.length ≤ w) (hD : 32 * w ≤ D) (P : List (LinClause n)) (hP : PangRefutes F P) :
    Real.exp ((D : ℝ) ^ 2 / (2048 * n)) ≤ P.length := by
  have hlen : (1 : ℝ) ≤ P.length := by
    have : 0 < P.length := List.length_pos_of_mem hP.2
    exact_mod_cast this
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · subst hn0; simp [hlen]
  have hunsat := unsat_of_refutes hP
  rcases Nat.eq_zero_or_pos w with hw0 | hw1
  · exfalso
    obtain ⟨C, hCF, -⟩ := hunsat 0
    have hC : C = [] := List.eq_nil_of_length_eq_zero (by have := hw C hCF; omega)
    subst hC
    apply hI1
    have := hax [] hCF
    rwa [falsePoly_nil] at this
  have hD32 : 32 ≤ D := by omega
  have hDn : D < n + w := by
    by_contra hge
    exact hI1 (one_mem_of_unsat I hax hw (by omega) hunsat)
  set K := D / 4 with hK
  set t := D / 8 with ht
  have hK1 : 1 ≤ K := by omega
  have hKn : K ≤ n + 1 := by omega
  by_contra hlt
  push Not at hlt
  have hkey : (D : ℝ) ^ 2 / (2048 * n) ≤ eta n K * t :=
    (param_bound n D hn hD32).trans (mul_le_mul_of_nonneg_right (eta_ge n K hK1 hKn) (Nat.cast_nonneg _))
  have hη0 := one_sub_eta_nonneg n K
  have hpow : (1 - eta n K) ^ t ≤ Real.exp (-(eta n K * t)) := by
    calc (1 - eta n K) ^ t ≤ Real.exp (-eta n K) ^ t := by
          apply pow_le_pow_left₀ hη0
          linarith [Real.add_one_le_exp (-eta n K)]
      _ = Real.exp (-(eta n K * t)) := by
          rw [← Real.exp_nat_mul]; ring_nf
  have hS : (P.length : ℝ) * (1 - eta n K) ^ t < 1 := by
    have hexp : Real.exp ((D : ℝ) ^ 2 / (2048 * n)) * Real.exp (-(eta n K * t)) ≤ 1 := by
      rw [← Real.exp_add]
      exact Real.exp_le_one_iff.mpr (by linarith)
    calc (P.length : ℝ) * (1 - eta n K) ^ t ≤ P.length * Real.exp (-(eta n K * t)) :=
          mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
      _ < Real.exp ((D : ℝ) ^ 2 / (2048 * n)) * Real.exp (-(eta n K * t)) :=
          mul_lt_mul_of_pos_right hlt (Real.exp_pos _)
      _ ≤ 1 := hexp
  obtain ⟨φ, hφ, hφI, Pf, hPf, ann⟩ :=
    common_annihilator I hI1 P hK1 (by omega : K + t + 2 ≤ D) hS
  exact not_refutes I hφ hφI hPf ann hax hw (by omega : K + 2 * t + 4 ≤ D)
    (by omega : K + t + w + 1 ≤ D) hP

/-- **Free-parameter form.** For every degree-`D` pseudo-ideal `I` with `1 ∉ I` containing the clause functions of
`F` (width `≤ w`), and all `K, t` with `1 ≤ K`, `K + 2t + 4 ≤ D`, `K + t + w + 1 ≤ D`, every `PangSeq` refutation of
`F` has at least `exp(K t / (2 (n + 1)))` lines. -/
theorem pang_lower_bound_param {D w : ℕ} (I : PseudoIdeal n D) {F : List (LinClause n)}
    (hI1 : (1 : Fn n) ∉ I.carrier) (hax : ∀ C ∈ F, LinClause.falsePoly C ∈ I.carrier)
    (hw : ∀ C ∈ F, C.length ≤ w) (K t : ℕ) (hK1 : 1 ≤ K) (hb1 : K + 2 * t + 4 ≤ D)
    (hb2 : K + t + w + 1 ≤ D) (P : List (LinClause n)) (hP : PangRefutes F P) :
    Real.exp ((K : ℝ) * t / (2 * (n + 1))) ≤ P.length := by
  have hunsat := unsat_of_refutes hP
  have hDn : D < n + w := by
    by_contra hge
    exact hI1 (one_mem_of_unsat I hax hw (by omega) hunsat)
  have hKn : K ≤ n + 1 := by omega
  by_contra hlt
  push Not at hlt
  have hkey : (K : ℝ) * t / (2 * (n + 1)) ≤ eta n K * t := by
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (eta_ge n K hK1 hKn) (Nat.cast_nonneg _)
  have hη0 := one_sub_eta_nonneg n K
  have hpow : (1 - eta n K) ^ t ≤ Real.exp (-(eta n K * t)) := by
    calc (1 - eta n K) ^ t ≤ Real.exp (-eta n K) ^ t := by
          apply pow_le_pow_left₀ hη0
          linarith [Real.add_one_le_exp (-eta n K)]
      _ = Real.exp (-(eta n K * t)) := by
          rw [← Real.exp_nat_mul]; ring_nf
  have hS : (P.length : ℝ) * (1 - eta n K) ^ t < 1 := by
    have hexp : Real.exp ((K : ℝ) * t / (2 * (n + 1))) * Real.exp (-(eta n K * t)) ≤ 1 := by
      rw [← Real.exp_add]
      exact Real.exp_le_one_iff.mpr (by linarith)
    calc (P.length : ℝ) * (1 - eta n K) ^ t ≤ P.length * Real.exp (-(eta n K * t)) :=
          mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
      _ < Real.exp ((K : ℝ) * t / (2 * (n + 1))) * Real.exp (-(eta n K * t)) :=
          mul_lt_mul_of_pos_right hlt (Real.exp_pos _)
      _ ≤ 1 := hexp
  obtain ⟨φ, hφ, hφI, Pf, hPf, ann⟩ :=
    common_annihilator I hI1 P hK1 (by omega : K + t + 2 ≤ D) hS
  exact not_refutes I hφ hφI hPf ann hax hw hb1 hb2 hP

/-- `D² / (64 n) ≤ ⌊(D-4)/2⌋ ⌊(D-4)/4⌋ / (2 (n + 1))` for `D ≥ 21`, `n ≥ 1`. -/
theorem param_bound_sharp (n D : ℕ) (hn : 1 ≤ n) (hD : 21 ≤ D) :
    (D : ℝ) ^ 2 / (64 * n) ≤ (((D - 4) / 2 : ℕ) : ℝ) * (((D - 4) / 4 : ℕ) : ℝ) / (2 * (n + 1)) := by
  have h2 : (D : ℝ) ≤ 2 * (((D - 4) / 2 : ℕ) : ℝ) + 5 := by
    have : D ≤ 2 * ((D - 4) / 2) + 5 := by omega
    exact_mod_cast this
  have h4 : (D : ℝ) ≤ 4 * (((D - 4) / 4 : ℕ) : ℝ) + 7 := by
    have : D ≤ 4 * ((D - 4) / 4) + 7 := by omega
    exact_mod_cast this
  have hD' : (21 : ℝ) ≤ D := by exact_mod_cast hD
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set K : ℝ := (((D - 4) / 2 : ℕ) : ℝ)
  set t : ℝ := (((D - 4) / 4 : ℕ) : ℝ)
  have hprod : ((D : ℝ) - 5) * (D - 7) ≤ (2 * K) * (4 * t) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hq : (D : ℝ) ^ 2 ≤ 16 * (K * t) := by nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h5 : (D : ℝ) ^ 2 * (2 * (n + 1)) ≤ D ^ 2 * (4 * n) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h6 : (D : ℝ) ^ 2 * (4 * n) ≤ 16 * (K * t) * (4 * n) :=
    mul_le_mul_of_nonneg_right hq (by positivity)
  nlinarith [h5, h6]

/-- **Headline (sharp constant).** For every degree-`D` pseudo-ideal `I` with `1 ∉ I` containing the clause
functions of `F`, if every clause has width `≤ w`, `4 w ≤ D` and `D ≥ 21`, then every `PangSeq` refutation of `F` has
at least `exp(D² / (64 n))` lines (Pang's Corollary 1.3 has `32 w ≤ D` and `exp(D² / (2048 n))`). -/
theorem pang_lower_bound_sharp {D w : ℕ} (I : PseudoIdeal n D) {F : List (LinClause n)}
    (hI1 : (1 : Fn n) ∉ I.carrier) (hax : ∀ C ∈ F, LinClause.falsePoly C ∈ I.carrier)
    (hw : ∀ C ∈ F, C.length ≤ w) (hD : 21 ≤ D) (hwD : 4 * w ≤ D) (P : List (LinClause n))
    (hP : PangRefutes F P) : Real.exp ((D : ℝ) ^ 2 / (64 * n)) ≤ P.length := by
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · subst hn0
    have : 0 < P.length := List.length_pos_of_mem hP.2
    have h1 : (1 : ℝ) ≤ P.length := by exact_mod_cast this
    simp [h1]
  exact (Real.exp_le_exp.mpr (param_bound_sharp n D hn hD)).trans
    (pang_lower_bound_param I hI1 hax hw _ _ (by omega) (by omega) (by omega) P hP)

/-! ### Pang's statement and the sharp form -/

theorem one_isMultilinear : IsMultilinear (1 : MvPolynomial (Fin n) (ZMod 2)) := by
  intro m hm i
  rw [MvPolynomial.support_one, Finset.mem_singleton] at hm
  simp [hm]

/-- **`PangCor13_v2` is proved** (sorry-free). -/
theorem pangCor13_v2 : PangCor13_v2 := by
  intro n F w D hw hD hstd P hP
  by_cases hD2 : 2 ≤ D
  · obtain ⟨I, hI1, hax⟩ := exists_pseudoIdeal hD2 hstd
    exact pang_lower_bound I hI1 (fun C hC => hax C hC ((hw C hC).trans (by omega))) hw hD P hP
  · exfalso
    apply hstd
    obtain ⟨C, hCF, -⟩ := unsat_of_refutes hP 0
    have hC : C = [] := List.eq_nil_of_length_eq_zero (by have := hw C hCF; omega)
    subst hC
    refine StdPCDerivable.ax (Or.inr ⟨one_isMultilinear, [], hCF, fun x => ?_⟩) (by simp)
    simp [LinClause.falsePoly]

/-- **Sharp form of Pang's Corollary 1.3 (p = 2, r = 1), standard PC hypothesis.** If `Q(F) ⊬_D 1` in standard
degree-`D` PC, every clause of `F` has at most `w` affine equations, `4 w ≤ D` and `D ≥ 21`, then every `Res(⊕)`
(`PangSeq`) refutation of `F` has at least `exp(D² / (64 n))` lines. -/
theorem pangCor13_sharp : ∀ (n : ℕ) (F : List (LinClause n)) (w D : ℕ), (∀ C ∈ F, C.length ≤ w) → 4 * w ≤ D →
    21 ≤ D → ¬ StdPCDerivable D (QF F) 1 → ∀ P : List (LinClause n), PangRefutes F P →
      Real.exp ((D : ℝ) ^ 2 / (64 * n)) ≤ P.length := by
  intro n F w D hw hwD hD hstd P hP
  obtain ⟨I, hI1, hax⟩ := exists_pseudoIdeal (by omega : 2 ≤ D) hstd
  exact pang_lower_bound_sharp I hI1 (fun C hC => hax C hC ((hw C hC).trans (by omega))) hw hD hwD P hP

/-- **Size–degree form (contrapositive of `pangCor13_sharp`).** A `Res(⊕)` refutation with fewer than
`exp(D² / (64 n))` lines forces a degree-`D` standard PC refutation of `Q(F)`, whenever `4 w ≤ D` and `D ≥ 21`. -/
theorem resxor_pc_of_size {n : ℕ} {F : List (LinClause n)} {w D : ℕ} (hw : ∀ C ∈ F, C.length ≤ w)
    (hwD : 4 * w ≤ D) (hD : 21 ≤ D) {P : List (LinClause n)} (hP : PangRefutes F P)
    (hS : (P.length : ℝ) < Real.exp ((D : ℝ) ^ 2 / (64 * n))) : StdPCDerivable D (QF F) 1 := by
  by_contra h
  exact absurd (pangCor13_sharp n F w D hw hwD hD h P hP) (not_le.mpr hS)

end ResXor
