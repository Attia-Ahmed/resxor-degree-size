/-
Copyright (c) 2026 Attia Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Attia Ahmed
-/

module

public import ResXor.Core

/-!
# Pang's degree–size relation over `𝔽₂`: shared definitions

Function model for the formalisation of S. Pang, *A Degree–Size Relation for Resolution over Polynomials*
(arXiv 2610.00837v2), Corollary 1.3 at `p = 2`, `r = 1`.

* `Fn n` — functions on the cube `𝔽₂ⁿ`; pointwise `f * f = f` (`fun_mul_self`), so the Boolean identities
  (`q² = q`, `g² = g`, Pang's Fact 2.2) hold on the nose.
* `lowDeg_mul` — degrees add under multiplication.
* `PseudoIdeal n D` — a subspace of degree-`≤ D` functions that absorbs products within the degree budget
  (Pang's Fact 2.1). The derivable lines of degree-`D` polynomial calculus form one (`StdLink.lean`).
* `gEq e` — truth indicator of a linear equation; `gSpan L` — span of the indicators of a linear clause;
  `gIdeal L s` — combinations `∑ u_e · gEq e` with multipliers of degree `≤ s`;
  `IsApprox L t P` — Pang's approximator `P = ∏_{j<t} (1 + q_j)` with `q_j ∈ gSpan L`, and its prefix identity
  `1 + P ∈ gIdeal L (t - 1)` (Pang's (45) at `p = 2`, `d = 1`).
-/

@[expose] public section

namespace ResXor

/-- Functions on the Boolean cube `𝔽₂ⁿ`. -/
abbrev Fn (n : ℕ) := (Fin n → ZMod 2) → ZMod 2

section General

variable {ι : Type*}

/-- Every function on the cube is idempotent under pointwise multiplication. -/
theorem fun_mul_self (f : (ι → ZMod 2) → ZMod 2) : f * f = f := by
  funext x; exact zmod2_mul_self (f x)

/-- Monomials multiply by union on the cube. -/
theorem mono_union [DecidableEq ι] (S T : Finset ι) : mono (S ∪ T) = mono S * mono T := by
  induction S using Finset.induction_on with
  | empty => funext x; simp [mono]
  | insert i S hi ih =>
    funext x
    rw [Finset.insert_union, Pi.mul_apply, ← mono_insert i (S ∪ T) x, ← mono_insert i S x,
      congrFun ih x, Pi.mul_apply, mul_assoc]

/-- Degrees add under multiplication. -/
theorem lowDeg_mul {a b : ℕ} {f g : (ι → ZMod 2) → ZMod 2} (hf : f ∈ LowDeg ι a)
    (hg : g ∈ LowDeg ι b) : f * g ∈ LowDeg ι (a + b) := by
  classical
  induction hf using Submodule.span_induction with
  | mem f' hf' =>
    obtain ⟨S, hS, rfl⟩ := hf'
    induction hg using Submodule.span_induction with
    | mem g' hg' =>
      obtain ⟨T, hT, rfl⟩ := hg'
      rw [← mono_union]
      exact mono_mem_lowDeg _ ((Finset.card_union_le S T).trans (by omega))
    | zero => rw [mul_zero]; exact zero_mem _
    | add g₁ g₂ _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
    | smul c g' _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
  | zero => rw [zero_mul]; exact zero_mem _
  | add f₁ f₂ _ _ h₁ h₂ => rw [add_mul]; exact add_mem h₁ h₂
  | smul c f' _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h

theorem one_mem_lowDeg (k : ℕ) : (1 : (ι → ZMod 2) → ZMod 2) ∈ LowDeg ι k := by
  have h : (1 : (ι → ZMod 2) → ZMod 2) = mono ∅ := by funext x; simp [mono]
  rw [h]; exact mono_mem_lowDeg _ (by simp)

theorem var_mem_lowDeg (j : ι) : (fun x : ι → ZMod 2 => x j) ∈ LowDeg ι 1 := by
  rw [← mono_single]; exact mono_mem_lowDeg _ (by simp)

/-- A product of `m` functions of degree `≤ 1` has degree `≤ m`. -/
theorem prod_mem_lowDeg (l : List ((ι → ZMod 2) → ZMod 2)) (hl : ∀ f ∈ l, f ∈ LowDeg ι 1) :
    l.prod ∈ LowDeg ι l.length := by
  induction l with
  | nil => simpa using one_mem_lowDeg (ι := ι) 0
  | cons f l ih =>
    rw [List.prod_cons, List.length_cons]
    exact lowDeg_mono (by omega)
      (lowDeg_mul (hl f (by simp)) (ih fun g hg => hl g (List.mem_cons_of_mem f hg)))

end General

/-- A degree-`D` pseudo-ideal of cube functions: a subspace of degree-`≤ D` functions that absorbs products
within the degree budget (Pang's Fact 2.1). -/
structure PseudoIdeal (n D : ℕ) where
  carrier : Submodule (ZMod 2) (Fn n)
  le_lowDeg : carrier ≤ LowDeg (Fin n) D
  absorb : ∀ {a b : ℕ} {f g : Fn n}, f ∈ carrier → f ∈ LowDeg (Fin n) a → g ∈ LowDeg (Fin n) b →
    a + b ≤ D → f * g ∈ carrier

namespace PseudoIdeal

variable {n D : ℕ} (I : PseudoIdeal n D)

theorem absorb' {a b : ℕ} {f g : Fn n} (hf : f ∈ I.carrier) (hfa : f ∈ LowDeg (Fin n) a)
    (hg : g ∈ LowDeg (Fin n) b) (hab : a + b ≤ D) : g * f ∈ I.carrier := by
  rw [mul_comm]; exact I.absorb hf hfa hg hab

end PseudoIdeal

section Clauses

variable {n : ℕ}

/-- Truth indicator of the linear equation `e`: value `1` iff `e.eval x = e.rhs`. -/
def gEq (e : LinEq n) : Fn n := fun x => e.eval x + e.rhs + 1

theorem gEq_mem_lowDeg (e : LinEq n) : gEq e ∈ LowDeg (Fin n) 1 := by
  have h : gEq e = (fun x => (e.eval x + e.rhs) * (1 : Fn n) x) + 1 := by
    funext x; simp [gEq]
  rw [h]
  exact add_mem (affine_mul_lowDeg e (one_mem_lowDeg 0)) (one_mem_lowDeg 1)

/-- The falsity factor of `e` is `1 + gEq e`. -/
theorem falseFactor_eq (e : LinEq n) : (fun x => e.eval x + e.rhs) = 1 + gEq e := by
  funext x
  simp only [gEq, Pi.add_apply, Pi.one_apply]
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  rw [show (1 : ZMod 2) + (e.eval x + e.rhs + 1) = e.eval x + e.rhs + (1 + 1) by ring, h, add_zero]

/-- Span of the truth indicators of the equations of a linear clause. -/
def gSpan (L : LinClause n) : Submodule (ZMod 2) (Fn n) :=
  Submodule.span (ZMod 2) {f | ∃ e ∈ L, f = gEq e}

theorem gSpan_le_lowDeg (L : LinClause n) : gSpan L ≤ LowDeg (Fin n) 1 :=
  Submodule.span_le.mpr (by rintro f ⟨e, -, rfl⟩; exact gEq_mem_lowDeg e)

theorem gEq_mem_gSpan {L : LinClause n} {e : LinEq n} (he : e ∈ L) : gEq e ∈ gSpan L :=
  Submodule.subset_span ⟨e, he, rfl⟩

/-- Combinations `∑ u_e · gEq e`, `e ∈ L`, with multipliers of degree `≤ s`. -/
def gIdeal (L : LinClause n) (s : ℕ) : Submodule (ZMod 2) (Fn n) :=
  Submodule.span (ZMod 2) {f | ∃ e ∈ L, ∃ u ∈ LowDeg (Fin n) s, f = u * gEq e}

theorem gIdeal_mono {L : LinClause n} {s s' : ℕ} (h : s ≤ s') : gIdeal L s ≤ gIdeal L s' := by
  apply Submodule.span_mono
  rintro f ⟨e, he, u, hu, rfl⟩
  exact ⟨e, he, u, lowDeg_mono h hu, rfl⟩

theorem mul_mem_gIdeal {L : LinClause n} {s : ℕ} {u q : Fn n} (hu : u ∈ LowDeg (Fin n) s)
    (hq : q ∈ gSpan L) : u * q ∈ gIdeal L s := by
  induction hq using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨e, he, rfl⟩ := hf
    exact Submodule.subset_span ⟨e, he, u, hu, rfl⟩
  | zero => rw [mul_zero]; exact zero_mem _
  | add f₁ f₂ _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
  | smul c f _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h

/-- Pang's approximator: `P = ∏_{j} (1 + q_j)` with at most `t` factors, `q_j ∈ gSpan L`. -/
def IsApprox (L : LinClause n) (t : ℕ) (P : Fn n) : Prop :=
  ∃ qs : List (Fn n), qs.length ≤ t ∧ (∀ q ∈ qs, q ∈ gSpan L) ∧ P = (qs.map fun q => 1 + q).prod

theorem IsApprox.mem_lowDeg {L : LinClause n} {t : ℕ} {P : Fn n} (h : IsApprox L t P) :
    P ∈ LowDeg (Fin n) t := by
  obtain ⟨qs, hlen, hqs, rfl⟩ := h
  have := prod_mem_lowDeg (qs.map fun q => 1 + q) (by
    intro f hf
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hf
    exact add_mem (one_mem_lowDeg 1) (gSpan_le_lowDeg L (hqs q hq)))
  rw [List.length_map] at this
  exact lowDeg_mono hlen this

theorem isApprox_one (L : LinClause n) (t : ℕ) : IsApprox L t 1 :=
  ⟨[], Nat.zero_le t, by simp, by simp⟩

/-- Appending a factor `1 + q`. -/
theorem IsApprox.mul {L : LinClause n} {t : ℕ} {P q : Fn n} (h : IsApprox L t P) (hq : q ∈ gSpan L) :
    IsApprox L (t + 1) (P * (1 + q)) := by
  obtain ⟨qs, hlen, hqs, rfl⟩ := h
  refine ⟨qs ++ [q], by simp; omega, ?_, by simp⟩
  intro q' hq'
  rcases List.mem_append.mp hq' with h' | h'
  · exact hqs q' h'
  · rw [List.mem_singleton.mp h']; exact hq

/-- The approximator of the empty clause is `1`. -/
theorem IsApprox.eq_one_of_nil {t : ℕ} {P : Fn n} (h : IsApprox ([] : LinClause n) t P) : P = 1 := by
  obtain ⟨qs, -, hqs, rfl⟩ := h
  have h0 : ∀ q ∈ qs, q = 0 := by
    intro q hq
    have hq' := hqs q hq
    simpa [gSpan] using hq'
  clear hqs
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [List.map_cons, List.prod_cons, h0 q (by simp), ih (fun q' hq' => h0 q' (by simp [hq']))]
    simp

/-- Prefix identity (Pang (45) at `p = 2`, `d = 1`): `1 + P = ∑_e U_e · gEq e` with `deg U_e ≤ t - 1`. -/
theorem IsApprox.one_add_mem {L : LinClause n} {t : ℕ} {P : Fn n} (h : IsApprox L t P) :
    1 + P ∈ gIdeal L (t - 1) := by
  obtain ⟨qs, hlen, hqs, rfl⟩ := h
  apply gIdeal_mono (Nat.sub_le_sub_right hlen 1)
  clear hlen
  induction qs with
  | nil =>
    have h2 : (1 : Fn n) + 1 = 0 := by
      funext x; simp only [Pi.add_apply, Pi.one_apply, Pi.zero_apply]; decide
    simp only [List.map_nil, List.prod_nil, h2]
    exact zero_mem _
  | cons q qs ih =>
    have hqs' : ∀ q' ∈ qs, q' ∈ gSpan L := fun q' hq' => hqs q' (List.mem_cons_of_mem q hq')
    have hP := prod_mem_lowDeg (qs.map fun q => 1 + q) (by
      intro f hf
      obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hf
      exact add_mem (one_mem_lowDeg 1) (gSpan_le_lowDeg L (hqs' q' hq')))
    rw [List.length_map] at hP
    have e1 : (1 : Fn n) + ((q :: qs).map fun q => 1 + q).prod =
        (1 + (qs.map fun q => 1 + q).prod) + (qs.map fun q => 1 + q).prod * q := by
      rw [List.map_cons, List.prod_cons]; ring
    rw [e1, List.length_cons, Nat.add_sub_cancel]
    refine add_mem (gIdeal_mono (Nat.sub_le qs.length 1) (ih hqs')) ?_
    exact mul_mem_gIdeal hP (hqs q (by simp))

end Clauses

end ResXor
