/-
Copyright (c) 2026 Attia Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Attia Ahmed
-/

module

public import Mathlib

/-!
# Leading terms of subspaces

General linear algebra used for Pang's Lemma 4.1 (standard monomials). Let `b` be a basis of `V` indexed by a
finite type `β`, and let `key : β → ℕ` be injective (a total order on the basis). An index `β₀` is a *lead* of
a subspace `Z` if some `f ∈ Z` has a nonzero `β₀`-coefficient and no nonzero coefficient of larger key.

* `finrank_eq_card_isLead` — `finrank Z` equals the number of leads of `Z`.
-/

@[expose] public section

namespace ResXor

open Module

variable {K V β : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype β]

/-- `β₀` is a lead of `Z`: some member of `Z` has a nonzero `β₀`-coefficient and vanishing coefficients above
`β₀` in the `key` order. -/
def IsLead (b : Basis β K V) (key : β → ℕ) (Z : Submodule K V) (β₀ : β) : Prop :=
  ∃ f ∈ Z, b.repr f β₀ ≠ 0 ∧ ∀ γ, key β₀ < key γ → b.repr f γ = 0

omit [Fintype β] in
/-- A nonzero vector has a lead: its coefficient of largest key. -/
theorem exists_lead_of_ne_zero (b : Basis β K V) (key : β → ℕ) {f : V} (hf : f ≠ 0) :
    ∃ β₀, b.repr f β₀ ≠ 0 ∧ ∀ γ, key β₀ < key γ → b.repr f γ = 0 := by
  have hr : b.repr f ≠ 0 := by rwa [Ne, LinearEquiv.map_eq_zero_iff]
  have hsupp : (b.repr f).support.Nonempty := Finsupp.support_nonempty_iff.mpr hr
  obtain ⟨β₀, hβ₀, hmax⟩ := Finset.exists_max_image _ key hsupp
  refine ⟨β₀, Finsupp.mem_support_iff.mp hβ₀, fun γ hγ => ?_⟩
  by_contra hne
  have := hmax γ (Finsupp.mem_support_iff.mpr hne)
  omega

open scoped Classical in
/-- **Leading terms count dimension.** -/
theorem finrank_eq_card_isLead (b : Basis β K V) (key : β → ℕ) (hkey : Function.Injective key)
    (Z : Submodule K V) : finrank K Z = (Finset.univ.filter (IsLead b key Z)).card := by
  have : FiniteDimensional K V := Module.Finite.of_basis b
  set A := Finset.univ.filter (IsLead b key Z) with hA
  have hmemA : ∀ a : A, IsLead b key Z (a : β) := fun a => (Finset.mem_filter.mp a.2).2
  apply le_antisymm
  · -- coefficients on the lead set determine a member of `Z`
    let Φ : Z →ₗ[K] (A → K) :=
      { toFun := fun f a => b.repr f a
        map_add' := by intro f g; funext a; simp
        map_smul' := by intro c f; funext a; simp }
    have hΦ : Function.Injective Φ := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro f hf
      by_contra hne
      have hf0 : (f : V) ≠ 0 := fun h => hne (Subtype.ext h)
      obtain ⟨β₀, h0, htop⟩ := exists_lead_of_ne_zero b key hf0
      have hlead : β₀ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, f.2, h0, htop⟩
      have := congrFun hf ⟨β₀, hlead⟩
      exact h0 (by simpa [Φ] using this)
    have h := LinearMap.finrank_le_finrank_of_injective hΦ
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h
  · -- the chosen lead witnesses are linearly independent (triangularity)
    let w : A → V := fun a => Classical.choose (hmemA a)
    have hwZ : ∀ a, w a ∈ Z := fun a => (Classical.choose_spec (hmemA a)).1
    have hw0 : ∀ a : A, b.repr (w a) a ≠ 0 := fun a => (Classical.choose_spec (hmemA a)).2.1
    have hwt : ∀ a : A, ∀ γ, key a < key γ → b.repr (w a) γ = 0 :=
      fun a => (Classical.choose_spec (hmemA a)).2.2
    let v : A → Z := fun a => ⟨w a, hwZ a⟩
    have hli : LinearIndependent K v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      by_contra hne
      obtain ⟨i, hi⟩ := not_forall.mp hne
      have hS : (Finset.univ.filter fun a => g a ≠ 0).Nonempty := ⟨i, by simpa using hi⟩
      obtain ⟨a₀, ha₀, hmax⟩ := Finset.exists_max_image _ (fun a : A => key a) hS
      have hga₀ : g a₀ ≠ 0 := (Finset.mem_filter.mp ha₀).2
      have hsum : ∑ a, g a • w a = 0 := by
        have := congrArg Subtype.val hg
        simpa [v] using this
      have hcoef := congrArg (fun f => b.repr f (a₀ : β)) hsum
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
        smul_eq_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply] at hcoef
      rw [Finset.sum_eq_single a₀] at hcoef
      · exact mul_ne_zero hga₀ (hw0 a₀) hcoef
      · intro a _ hne
        by_cases hga : g a = 0
        · simp [hga]
        · have hle := hmax a (by simpa using hga)
          have hne' : (a : β) ≠ a₀ := fun h => hne (Subtype.ext h)
          have hlt : key a < key a₀ := lt_of_le_of_ne hle (fun h => hne' (hkey h))
          rw [hwt a a₀ hlt, mul_zero]
      · intro h; exact absurd (Finset.mem_univ a₀) h
    have h := hli.fintype_card_le_finrank
    rwa [Fintype.card_coe] at h

end ResXor
