/-
Copyright (c) 2026 Attia Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Attia Ahmed
-/

module

public import ResXor.Basic
public import ResXor.PangV2

/-!
# Pang's simulation (Proposition 5.1) at `p = 2`, `r = 1`

Let `I` be a degree-`D` pseudo-ideal containing the clause functions of `F`, `φ` a function of degree `≤ K`, and
`P L` an approximator (`IsApprox L t (P L)`) for every line `L` of a `PangSeq` line list, such that
`φ · gEq e · P L ∈ I` for every equation `e` of every line (the common annihilator of Theorem 4.3). Then
`φ · P L ∈ I` for every line (`simulate`). For the empty clause `P [] = 1`, so `φ ∈ I` (`not_refutes`).

Budgets: `K + 2t + 4 ≤ D` (linear combination, the worst rule) and `K + t + w + 1 ≤ D` (initial clauses of
width `≤ w`). The deletion rule uses `gEq c = 0` for the false equation `0 = 1`; semantic weakening and the
multiplication rules reduce to `transfer`.
-/

@[expose] public section

namespace ResXor

variable {n D : ℕ}

/-! ### Pointwise identities on the cube -/

theorem fn_add_self (f : Fn n) : f + f = 0 := by
  funext x
  have h : ∀ a : ZMod 2, a + a = 0 := by decide
  exact h (f x)

theorem fn_mul_one_add_self (f : Fn n) : f * (1 + f) = 0 := by
  rw [mul_add, mul_one, fun_mul_self, fn_add_self]

/-- `x = x (1 + y) + x y` (characteristic `2`). -/
theorem fn_split (x y : Fn n) : x = x * (1 + y) + x * y := by
  rw [mul_add, mul_one, add_assoc, fn_add_self, add_zero]

theorem gEq_zero_zero : gEq (⟨0, 0⟩ : LinEq n) = 1 := by
  funext x; simp [gEq, LinEq.eval]

theorem gEq_false {c : LinEq n} (h0 : c.coef = 0) (h1 : c.rhs ≠ 0) : gEq c = 0 := by
  funext x
  have hr : c.rhs = 1 := by
    have : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    exact this _ h1
  simp only [gEq, LinEq.eval, h0, hr, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
  decide

theorem gEq_bool_sum (i : Fin n) :
    gEq (⟨Pi.single i 1, 0⟩ : LinEq n) + gEq ⟨Pi.single i 1, 1⟩ = 1 := by
  funext x
  have hs : ∀ r : ZMod 2, (⟨Pi.single i 1, r⟩ : LinEq n).eval x = x i := by
    intro r; simp [LinEq.eval, Pi.single_apply]
  simp only [gEq, Pi.add_apply, Pi.one_apply, hs]
  generalize x i = a
  revert a; decide

theorem eqSmul_one (e : LinEq n) : eqSmul 1 e = e := by
  cases e; simp [eqSmul]

theorem eqSmul_zero (e : LinEq n) : eqSmul 0 e = ⟨0, 0⟩ := by
  simp [eqSmul]

/-- If `e` and `f` hold then every combination `a e + b f` holds. -/
theorem gEq_lincomb (a b : ZMod 2) (e f : LinEq n) :
    gEq e * gEq f * (1 + gEq (eqLC a b e f)) = 0 := by
  funext x
  have hr : (eqLC a b e f).eval x + (eqLC a b e f).rhs =
      a * (e.eval x + e.rhs) + b * (f.eval x + f.rhs) := by
    simp only [eqLC, LinEq.eval, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    ring
  simp only [gEq, Pi.mul_apply, Pi.add_apply, Pi.one_apply, Pi.zero_apply]
  rw [hr]
  clear hr
  generalize e.eval x + e.rhs = E
  generalize f.eval x + f.rhs = F
  revert E F a b; decide

/-! ### Ideal bookkeeping -/

theorem gIdeal_mono_clause {L L' : LinClause n} (h : ∀ e ∈ L, e ∈ L') {s : ℕ} :
    gIdeal L s ≤ gIdeal L' s := by
  apply Submodule.span_mono
  rintro f ⟨e, he, u, hu, rfl⟩
  exact ⟨e, h e he, u, hu, rfl⟩

theorem gEq_mul_mem_gIdeal {L : LinClause n} {e : LinEq n} (he : e ∈ L) {s : ℕ} {u : Fn n}
    (hu : u ∈ LowDeg (Fin n) s) : u * gEq e ∈ gIdeal L s :=
  Submodule.subset_span ⟨e, he, u, hu, rfl⟩

theorem mul_mem_gIdeal' {L : LinClause n} {a s : ℕ} {u h : Fn n} (hu : u ∈ LowDeg (Fin n) a)
    (hh : h ∈ gIdeal L s) : u * h ∈ gIdeal L (a + s) := by
  induction hh using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨e, he, v, hv, rfl⟩ := hf
    rw [← mul_assoc]
    exact gEq_mul_mem_gIdeal he (lowDeg_mul hu hv)
  | zero => rw [mul_zero]; exact zero_mem _
  | add f₁ f₂ _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
  | smul c f _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h

/-- If `Q · gEq e` lies in the ideal of `L` for every `e ∈ L₁`, then `Q` maps the ideal of `L₁` into it. -/
theorem mul_gIdeal_cover {L L₁ : LinClause n} {s r : ℕ} {Q h : Fn n}
    (hcov : ∀ e ∈ L₁, Q * gEq e ∈ gIdeal L s) (hh : h ∈ gIdeal L₁ r) : Q * h ∈ gIdeal L (r + s) := by
  induction hh using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨e, he, u, hu, rfl⟩ := hf
    rw [show Q * (u * gEq e) = u * (Q * gEq e) by ring]
    exact mul_mem_gIdeal' hu (hcov e he)
  | zero => rw [mul_zero]; exact zero_mem _
  | add f₁ f₂ _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
  | smul c f _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h

/-- `1 + falsePoly C = ∑_e U_e · gEq e` with `deg U_e ≤ |C| - 1`. -/
theorem one_add_falsePoly_mem (C : LinClause n) : 1 + LinClause.falsePoly C ∈ gIdeal C (C.length - 1) := by
  induction C with
  | nil =>
    rw [falsePoly_nil]
    have h : (1 : Fn n) + (fun _ => 1) = 0 := by
      funext x; simp only [Pi.add_apply, Pi.one_apply, Pi.zero_apply]; decide
    rw [h]; exact zero_mem _
  | cons e C ih =>
    have hfp : LinClause.falsePoly (e :: C) = (1 + gEq e) * LinClause.falsePoly C := by
      rw [falsePoly_cons, ← falseFactor_eq]; rfl
    rw [hfp, List.length_cons, Nat.add_sub_cancel]
    have e1 : (1 : Fn n) + (1 + gEq e) * LinClause.falsePoly C = (1 + LinClause.falsePoly C) + LinClause.falsePoly C * gEq e := by
      ring
    rw [e1]
    refine add_mem ?_ (gEq_mul_mem_gIdeal (by simp) (falsePoly_lowDeg C))
    exact gIdeal_mono (Nat.sub_le _ _)
      (gIdeal_mono_clause (fun e' he' => List.mem_cons_of_mem e he') ih)

/-! ### The transfer step -/

section Transfer

variable (I : PseudoIdeal n D)

/-- Annihilation extends to the ideal of the line. -/
theorem ann_ideal {K t r : ℕ} {φ P h : Fn n} {L : LinClause n}
    (hφ : φ ∈ LowDeg (Fin n) K) (hP : P ∈ LowDeg (Fin n) t)
    (ann : ∀ e ∈ L, φ * gEq e * P ∈ I.carrier) (hh : h ∈ gIdeal L r) (hbud : K + 1 + t + r ≤ D) :
    φ * P * h ∈ I.carrier := by
  induction hh using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨e, he, v, hv, rfl⟩ := hf
    rw [show φ * P * (v * gEq e) = (φ * gEq e * P) * v by ring]
    exact I.absorb (ann e he) (lowDeg_mul (lowDeg_mul hφ (gEq_mem_lowDeg e)) hP) hv hbud
  | zero => rw [mul_zero]; exact zero_mem _
  | add f₁ f₂ _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
  | smul c f _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h

/-- **Transfer.** From `φ P₁ ∈ I` for an old line `L₁` and annihilation on the new line `L`, get `φ P Q ∈ I`
whenever `Q · gEq e` is expressible through `L` for every equation `e` of `L₁`. -/
theorem transfer {K t s : ℕ} {φ P P₁ Q : Fn n} {L L₁ : LinClause n}
    (hφ : φ ∈ LowDeg (Fin n) K) (hP : IsApprox L t P) (hP₁ : IsApprox L₁ t P₁)
    (hQ : Q ∈ LowDeg (Fin n) s) (ann : ∀ e ∈ L, φ * gEq e * P ∈ I.carrier)
    (good : φ * P₁ ∈ I.carrier) (hcov : ∀ e ∈ L₁, Q * gEq e ∈ gIdeal L s)
    (hbud : K + 2 * t + s + 1 ≤ D) : φ * P * Q ∈ I.carrier := by
  rw [fn_split (φ * P * Q) P₁]
  refine add_mem ?_ ?_
  · have h1 : Q * (1 + P₁) ∈ gIdeal L (t - 1 + s) := mul_gIdeal_cover hcov hP₁.one_add_mem
    have h2 := ann_ideal I hφ hP.mem_lowDeg ann h1 (by omega)
    rwa [show φ * P * Q * (1 + P₁) = φ * P * (Q * (1 + P₁)) by ring]
  · rw [show φ * P * Q * P₁ = (φ * P₁) * (P * Q) by ring]
    exact I.absorb good (lowDeg_mul hφ hP₁.mem_lowDeg) (lowDeg_mul hP.mem_lowDeg hQ) (by omega)

theorem good_of_one_mem {K t : ℕ} {φ P : Fn n} {L : LinClause n} (hφ : φ ∈ LowDeg (Fin n) K)
    (hP : IsApprox L t P) (ann : ∀ e ∈ L, φ * gEq e * P ∈ I.carrier) (h1 : (1 : Fn n) ∈ gIdeal L 0)
    (hbud : K + 1 + t ≤ D) : φ * P ∈ I.carrier := by
  have := ann_ideal I hφ hP.mem_lowDeg ann h1 (by omega)
  rwa [mul_one] at this

theorem good_of_sub {K t : ℕ} {φ P P₁ : Fn n} {L L₁ : LinClause n} (hφ : φ ∈ LowDeg (Fin n) K)
    (hP : IsApprox L t P) (hP₁ : IsApprox L₁ t P₁) (ann : ∀ e ∈ L, φ * gEq e * P ∈ I.carrier)
    (good : φ * P₁ ∈ I.carrier) (hsub : ∀ e ∈ L₁, e ∈ L ∨ gEq e = 0) (hbud : K + 2 * t + 1 ≤ D) :
    φ * P ∈ I.carrier := by
  have hcov : ∀ e ∈ L₁, 1 * gEq e ∈ gIdeal L 0 := by
    intro e he
    rcases hsub e he with h | h
    · exact gEq_mul_mem_gIdeal h (one_mem_lowDeg 0)
    · rw [h, mul_zero]; exact zero_mem _
  have := transfer I hφ hP hP₁ (one_mem_lowDeg 0) ann good hcov (by omega)
  rwa [mul_one] at this

theorem good_axiom {K t w : ℕ} {φ P : Fn n} {C : LinClause n} (hφ : φ ∈ LowDeg (Fin n) K)
    (hP : IsApprox C t P) (ann : ∀ e ∈ C, φ * gEq e * P ∈ I.carrier) (hfp : LinClause.falsePoly C ∈ I.carrier)
    (hw : C.length ≤ w) (hbud : K + t + w + 1 ≤ D) : φ * P ∈ I.carrier := by
  rw [fn_split (φ * P) (LinClause.falsePoly C)]
  refine add_mem (ann_ideal I hφ hP.mem_lowDeg ann (one_add_falsePoly_mem C) (by omega)) ?_
  rw [show φ * P * LinClause.falsePoly C = LinClause.falsePoly C * (φ * P) by ring]
  exact I.absorb hfp (falsePoly_lowDeg C) (lowDeg_mul hφ hP.mem_lowDeg) (by omega)

theorem good_lincomb {K t : ℕ} {φ P P₁ P₂ : Fn n} {e f r : LinEq n} {C C' : LinClause n}
    (hφ : φ ∈ LowDeg (Fin n) K) (hP : IsApprox (r :: (C ++ C')) t P) (hP₁ : IsApprox (e :: C) t P₁)
    (hP₂ : IsApprox (f :: C') t P₂) (ann : ∀ c ∈ r :: (C ++ C'), φ * gEq c * P ∈ I.carrier)
    (good₁ : φ * P₁ ∈ I.carrier) (good₂ : φ * P₂ ∈ I.carrier)
    (hr : gEq e * gEq f * (1 + gEq r) = 0) (hbud : K + 2 * t + 4 ≤ D) : φ * P ∈ I.carrier := by
  have hg1 : ∀ c : LinEq n, 1 + gEq c ∈ LowDeg (Fin n) 1 :=
    fun c => add_mem (one_mem_lowDeg 1) (gEq_mem_lowDeg c)
  rw [fn_split (φ * P) (gEq r)]
  refine add_mem ?_ ?_
  · have hA := fn_add_self (φ * P * (1 + gEq r) * gEq e)
    have hB := fn_add_self (φ * P * (1 + gEq r) * gEq e * gEq f)
    have hsplit : φ * P * (1 + gEq r) = φ * P * ((1 + gEq r) * (1 + gEq e)) +
        φ * P * ((1 + gEq r) * gEq e * (1 + gEq f)) + φ * P * (gEq e * gEq f * (1 + gEq r)) := by
      linear_combination -hA - hB
    rw [hsplit, hr, mul_zero, add_zero]
    refine add_mem ?_ ?_
    · refine transfer I (s := 2) hφ hP hP₁ (lowDeg_mono (by norm_num) (lowDeg_mul (hg1 r) (hg1 e))) ann good₁
        ?_ (by omega)
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · rw [show (1 + gEq r) * (1 + gEq c) * gEq c = (1 + gEq r) * (gEq c * (1 + gEq c)) by ring,
          fn_mul_one_add_self, mul_zero]
        exact zero_mem _
      · exact gEq_mul_mem_gIdeal (by simp [hc])
          (lowDeg_mono (by norm_num) (lowDeg_mul (hg1 r) (hg1 e)))
    · refine transfer I (s := 3) hφ hP hP₂
        (lowDeg_mono (by norm_num) (lowDeg_mul (lowDeg_mul (hg1 r) (gEq_mem_lowDeg e)) (hg1 f))) ann
        good₂ ?_ (by omega)
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · rw [show (1 + gEq r) * gEq e * (1 + gEq c) * gEq c =
            (1 + gEq r) * gEq e * (gEq c * (1 + gEq c)) by ring, fn_mul_one_add_self, mul_zero]
        exact zero_mem _
      · exact gEq_mul_mem_gIdeal (by simp [hc])
          (lowDeg_mono (by norm_num) (lowDeg_mul (lowDeg_mul (hg1 r) (gEq_mem_lowDeg e)) (hg1 f)))
  · rw [show φ * P * gEq r = φ * gEq r * P by ring]
    exact ann r (by simp)

end Transfer

/-! ### Simulation of `PangSeq` -/

/-- **Proposition 5.1 (p = 2, r = 1).** Every line `C` of a `PangSeq` line list satisfies `φ · P C ∈ I`. -/
theorem simulate (I : PseudoIdeal n D) {K t w : ℕ} {F Ls : List (LinClause n)} {φ : Fn n}
    {P : LinClause n → Fn n} (hφ : φ ∈ LowDeg (Fin n) K) (hP : ∀ L ∈ Ls, IsApprox L t (P L))
    (ann : ∀ L ∈ Ls, ∀ e ∈ L, φ * gEq e * P L ∈ I.carrier)
    (hax : ∀ C ∈ F, LinClause.falsePoly C ∈ I.carrier) (hw : ∀ C ∈ F, C.length ≤ w)
    (hbud : K + 2 * t + 4 ≤ D) (hbudw : K + t + w + 1 ≤ D) :
    ∀ L', PangSeq F L' → (∀ C ∈ L', C ∈ Ls) → ∀ C ∈ L', φ * P C ∈ I.carrier := by
  have step : ∀ {L : List (LinClause n)} {new : LinClause n},
      ((∀ C ∈ L, C ∈ Ls) → ∀ C ∈ L, φ * P C ∈ I.carrier) →
      ((∀ C ∈ L ++ [new], C ∈ Ls) → φ * P new ∈ I.carrier) →
      (∀ C ∈ L ++ [new], C ∈ Ls) → ∀ C ∈ L ++ [new], φ * P C ∈ I.carrier := by
    intro L new ih hnew hsub C hC
    rcases List.mem_append.mp hC with h | h
    · exact ih (fun C' hC' => hsub C' (List.mem_append_left _ hC')) C h
    · rw [List.mem_singleton.mp h]; exact hnew hsub
  have inL : ∀ {L : List (LinClause n)} {new C : LinClause n}, (∀ C ∈ L ++ [new], C ∈ Ls) →
      C ∈ L → C ∈ Ls := fun hsub hC => hsub _ (List.mem_append_left _ hC)
  have inN : ∀ {L : List (LinClause n)} {new : LinClause n}, (∀ C ∈ L ++ [new], C ∈ Ls) →
      new ∈ Ls := fun hsub => hsub _ (by simp)
  have goodL : ∀ {L : List (LinClause n)} {new C : LinClause n},
      ((∀ C ∈ L, C ∈ Ls) → ∀ C ∈ L, φ * P C ∈ I.carrier) → (∀ C ∈ L ++ [new], C ∈ Ls) →
      C ∈ L → φ * P C ∈ I.carrier :=
    fun ih hsub hC => ih (fun C' hC' => hsub C' (List.mem_append_left _ hC')) _ hC
  intro L' hseq
  induction hseq with
  | nil => intro _ C hC; simp at hC
  | @ax L C _ hCF ih =>
    refine step ih fun hsub => ?_
    exact good_axiom I hφ (hP C (inN hsub)) (ann C (inN hsub)) (hax C hCF) (hw C hCF) hbudw
  | @boolAx L i _ ih =>
    refine step ih fun hsub => ?_
    refine good_of_one_mem I hφ (hP _ (inN hsub)) (ann _ (inN hsub)) ?_ (by omega)
    rw [← gEq_bool_sum i, show gEq (⟨Pi.single i 1, 0⟩ : LinEq n) + gEq ⟨Pi.single i 1, 1⟩ =
      1 * gEq (⟨Pi.single i 1, 0⟩ : LinEq n) + 1 * gEq ⟨Pi.single i 1, 1⟩ by ring]
    exact add_mem (gEq_mul_mem_gIdeal (by simp) (one_mem_lowDeg 0))
      (gEq_mul_mem_gIdeal (by simp) (one_mem_lowDeg 0))
  | @zeroAx L _ ih =>
    refine step ih fun hsub => ?_
    refine good_of_one_mem I hφ (hP _ (inN hsub)) (ann _ (inN hsub)) ?_ (by omega)
    rw [← gEq_zero_zero (n := n), ← one_mul (gEq (⟨0, 0⟩ : LinEq n))]
    exact gEq_mul_mem_gIdeal (by simp) (one_mem_lowDeg 0)
  | @weaken L C B _ hC ih =>
    refine step ih fun hsub => ?_
    exact good_of_sub I hφ (hP _ (inN hsub)) (hP C (inL hsub hC)) (ann _ (inN hsub))
      (goodL ih hsub hC) (fun e he => Or.inl (List.mem_append_right B he)) (by omega)
  | @contract L C e _ hC ih =>
    refine step ih fun hsub => ?_
    refine good_of_sub I hφ (hP _ (inN hsub)) (hP _ (inL hsub hC)) (ann _ (inN hsub))
      (goodL ih hsub hC) (fun e' he' => Or.inl ?_) (by omega)
    simp only [List.mem_cons] at he' ⊢
    tauto
  | @perm L C C' _ hC hp ih =>
    refine step ih fun hsub => ?_
    exact good_of_sub I hφ (hP _ (inN hsub)) (hP _ (inL hsub hC)) (ann _ (inN hsub))
      (goodL ih hsub hC) (fun e he => Or.inl (hp.mem_iff.mp he)) (by omega)
  | @dropFalse L C c _ hC h0 h1 ih =>
    refine step ih fun hsub => ?_
    refine good_of_sub I hφ (hP _ (inN hsub)) (hP _ (inL hsub hC)) (ann _ (inN hsub))
      (goodL ih hsub hC) (fun e he => ?_) (by omega)
    rcases List.mem_cons.mp he with rfl | he
    · exact Or.inr (gEq_false h0 h1)
    · exact Or.inl he
  | @lincomb L C C' a b e f _ hC hC' ih =>
    refine step ih fun hsub => ?_
    exact good_lincomb I hφ (hP _ (inN hsub)) (hP _ (inL hsub hC)) (hP _ (inL hsub hC'))
      (ann _ (inN hsub)) (goodL ih hsub hC) (goodL ih hsub hC') (gEq_lincomb a b e f) hbud
  | @mulConst L C c e _ hC ih =>
    refine step ih fun hsub => ?_
    have hc : c = 0 ∨ c = 1 := by
      have : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      exact this c
    rcases hc with rfl | rfl
    · refine good_of_one_mem I hφ (hP _ (inN hsub)) (ann _ (inN hsub)) ?_ (by omega)
      rw [eqSmul_zero, ← gEq_zero_zero (n := n), ← one_mul (gEq (⟨0, 0⟩ : LinEq n))]
      exact gEq_mul_mem_gIdeal (by simp) (one_mem_lowDeg 0)
    · rw [eqSmul_one]
      exact goodL ih hsub hC
  | @mulOfConst L C e g _ hC h0 ih =>
    refine step ih fun hsub => ?_
    have hc : e.rhs = 0 ∨ e.rhs = 1 := by
      have : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      exact this e.rhs
    rcases hc with hc | hc
    · refine good_of_one_mem I hφ (hP _ (inN hsub)) (ann _ (inN hsub)) ?_ (by omega)
      rw [hc, eqSmul_zero, ← gEq_zero_zero (n := n), ← one_mul (gEq (⟨0, 0⟩ : LinEq n))]
      exact gEq_mul_mem_gIdeal (by simp) (one_mem_lowDeg 0)
    · have hnew := inN hsub
      rw [hc, eqSmul_one] at hnew ⊢
      refine good_of_sub I hφ (hP _ hnew) (hP _ (inL hsub hC)) (ann _ hnew)
        (goodL ih hsub hC) (fun e' he' => ?_) (by omega)
      rcases List.mem_cons.mp he' with rfl | he'
      · exact Or.inr (gEq_false h0 (by rw [hc]; exact one_ne_zero))
      · exact Or.inl (List.mem_cons_of_mem _ he')

/-- **No short refutation survives a common annihilator.** -/
theorem not_refutes (I : PseudoIdeal n D) {K t w : ℕ} {F Pf : List (LinClause n)} {φ : Fn n}
    {P : LinClause n → Fn n} (hφ : φ ∈ LowDeg (Fin n) K) (hφI : φ ∉ I.carrier)
    (hP : ∀ L ∈ Pf, IsApprox L t (P L)) (ann : ∀ L ∈ Pf, ∀ e ∈ L, φ * gEq e * P L ∈ I.carrier)
    (hax : ∀ C ∈ F, LinClause.falsePoly C ∈ I.carrier) (hw : ∀ C ∈ F, C.length ≤ w)
    (hbud : K + 2 * t + 4 ≤ D) (hbudw : K + t + w + 1 ≤ D) : ¬ PangRefutes F Pf := by
  rintro ⟨hseq, hnil⟩
  have h := simulate I hφ hP ann hax hw hbud hbudw Pf hseq (fun C hC => hC) [] hnil
  rw [(hP [] hnil).eq_one_of_nil, mul_one] at h
  exact hφI h

end ResXor
