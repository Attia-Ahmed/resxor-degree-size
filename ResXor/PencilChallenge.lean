/-
Copyright (c) 2026 Attia Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Attia Ahmed
-/

module

public import Mathlib

/-!
# Challenge: rank retention for Boolean pencils in characteristic two

Statements of the pencil lemmas, with `sorry`; the proofs are in `ResXor.PencilRank`. This file imports only
Mathlib and uses no definitions of its own: the statements are general linear algebra over a field.

* `two_map_le` — the two-map inequality.
* `pencil_average` — Boolean pencil averaging: for linear maps `G i` (`i ∈ s`) over a field of characteristic two
  that are idempotent and pairwise commuting modulo a two-level flag `Z ≤ Z'` (with `T ∩ Z' ⊆ Z`), the average
  over `c ⊆ s` of the rank of `∑_{i ∈ c} G i` modulo `Z` on `A` is at least half the rank of the stacked map.
* `exists_pencil_good` — some `c ⊆ s` attains this bound.
-/

@[expose] public section

namespace ResXor

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **Two-map inequality.** If `X` is idempotent and commutes with `Y` on `A` up to `Z'`, both map
`Z` into `Z'`, `X A ⊆ T` and `T ∩ Z' ⊆ Z`, then the kernels (mod `Z`) of `X`, `Y`, `X + Y` on `A` are
independent modulo their common part:
`dim (A ∩ N_X) + dim (A ∩ N_Y) + dim (A ∩ N_{X+Y}) ≤ dim A + 2 dim (A ∩ N_Y ∩ N_X)`. -/
theorem two_map_le (X Y : V →ₗ[K] V) (Z Z' T A : Submodule K V)
    (hXA : ∀ u ∈ A, X u ∈ T) (hXZ : ∀ z ∈ Z, X z ∈ Z') (hYZ : ∀ z ∈ Z, Y z ∈ Z')
    (hT : ∀ w ∈ T, w ∈ Z' → w ∈ Z)
    (hidem : ∀ u ∈ A, X (X u) - X u ∈ Z') (hcomm : ∀ u ∈ A, X (Y u) - Y (X u) ∈ Z') :
    finrank K ↥(A ⊓ Z.comap X) + finrank K ↥(A ⊓ Z.comap Y) + finrank K ↥(A ⊓ Z.comap (X + Y)) ≤
      finrank K ↥A + 2 * finrank K ↥(A ⊓ Z.comap Y ⊓ Z.comap X) := by
  sorry

variable [CharP K 2] {ι : Type*} [DecidableEq ι]

/-- **Boolean pencil averaging** (characteristic two). With `N_c = (∑_{i ∈ c} G i)⁻¹ Z`, for every
`A' ≤ A`: `2 ∑_{c ⊆ s} dim (A' ∩ N_c) ≤ 2^{|s|} (dim A' + dim (A' ∩ ⋂_{i ∈ s} (G i)⁻¹ Z))`. -/
theorem pencil_average (G : ι → V →ₗ[K] V) (Z Z' T A : Submodule K V)
    (hT : ∀ w ∈ T, w ∈ Z' → w ∈ Z) :
    ∀ s : Finset ι, (∀ i ∈ s, ∀ u ∈ A, G i u ∈ T) → (∀ i ∈ s, ∀ z ∈ Z, G i z ∈ Z') →
      (∀ i ∈ s, ∀ j ∈ s, ∀ u ∈ A, G i (G j u) - G j (G i u) ∈ Z') →
      (∀ i ∈ s, ∀ u ∈ A, G i (G i u) - G i u ∈ Z') →
      ∀ A' ≤ A, 2 * ∑ c ∈ s.powerset, finrank K ↥(A' ⊓ Z.comap (∑ i ∈ c, G i)) ≤
        2 ^ s.card * (finrank K ↥A' + finrank K ↥(A' ⊓ ⨅ i ∈ s, Z.comap (G i))) := by
  sorry

/-- Some partial sum `∑_{i ∈ c} G i` retains at least half of the stacked rank:
`2 dim (A ∩ N_c) ≤ dim A + dim (A ∩ ⋂_{i ∈ s} (G i)⁻¹ Z)`. -/
theorem exists_pencil_good (G : ι → V →ₗ[K] V) (Z Z' T A : Submodule K V) (s : Finset ι)
    (hT : ∀ w ∈ T, w ∈ Z' → w ∈ Z)
    (hGA : ∀ i ∈ s, ∀ u ∈ A, G i u ∈ T) (hZ : ∀ i ∈ s, ∀ z ∈ Z, G i z ∈ Z')
    (hcomm : ∀ i ∈ s, ∀ j ∈ s, ∀ u ∈ A, G i (G j u) - G j (G i u) ∈ Z')
    (hidem : ∀ i ∈ s, ∀ u ∈ A, G i (G i u) - G i u ∈ Z') :
    ∃ c ⊆ s, 2 * finrank K ↥(A ⊓ Z.comap (∑ i ∈ c, G i)) ≤
      finrank K ↥A + finrank K ↥(A ⊓ ⨅ i ∈ s, Z.comap (G i)) := by
  sorry

end ResXor
