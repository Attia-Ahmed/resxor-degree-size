/-
Copyright (c) 2026 Attia Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Attia Ahmed
-/

module

public import ResXor.PencilRank

/-!
# Scope of the Boolean pencil averaging lemma

`pencil_average` / `exists_pencil_good` (PencilRank.lean) compare the average rank of `∑_{i∈c} G i` (modulo `Z`,
on `A`) with the rank of the VERTICAL stack `u ↦ (G i u)_i` (its kernel is `A ⊓ ⨅ i, Z.comap (G i)`). Without the
Boolean hypotheses this comparison is false: for the rank-one family `G i = e₀ eᵢᵀ` on `𝔽₂³` every nonempty
subset sum has rank `1` while the vertical stack has rank `3`. This file pins that the family violates the
hypotheses `hidem` (idempotence modulo `Z'`) and `hcomm` (commutation modulo `Z'`) already with `Z = Z' = ⊥`,
`T = A = ⊤`, so the lemma does not apply to it.
-/

@[expose] public section

namespace ResXor.Scope

/-- The family `G i = e₀ eᵢᵀ` on `𝔽₂³`: `u ↦ u i • e₀`. -/
def G (i : Fin 3) : (Fin 3 → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
  (LinearMap.single (ZMod 2) (fun _ : Fin 3 => ZMod 2) 0).comp (LinearMap.proj i)

theorem G_apply (i : Fin 3) (u : Fin 3 → ZMod 2) : G i u = Pi.single 0 (u i) := rfl

/-- `hidem` fails for `i = 1`: `G 1 (G 1 u) - G 1 u ≠ 0` at `u = e₁`. -/
theorem not_hidem : ¬ ∀ u : Fin 3 → ZMod 2, G 1 (G 1 u) - G 1 u ∈ (⊥ : Submodule (ZMod 2) (Fin 3 → ZMod 2)) := by
  intro h
  have h1 := congrFun ((Submodule.mem_bot _).mp (h (Pi.single 1 1))) 0
  simp [G_apply] at h1

/-- `hcomm` fails for `(i, j) = (0, 1)` at `u = e₁`. -/
theorem not_hcomm :
    ¬ ∀ u : Fin 3 → ZMod 2, G 0 (G 1 u) - G 1 (G 0 u) ∈ (⊥ : Submodule (ZMod 2) (Fin 3 → ZMod 2)) := by
  intro h
  have h1 := congrFun ((Submodule.mem_bot _).mp (h (Pi.single 1 1))) 0
  simp [G_apply] at h1

/-- Every nonempty subset sum of the family is `u ↦ (∑_{i∈c} u i) • e₀` (rank `≤ 1`), while the vertical stack is
injective (rank `3`): the conclusion of `exists_pencil_good` would need some subset sum of rank `≥ 3/2`. -/
theorem sum_apply (c : Finset (Fin 3)) (u : Fin 3 → ZMod 2) :
    (∑ i ∈ c, G i) u = Pi.single 0 (∑ i ∈ c, u i) := by
  funext r
  rw [LinearMap.sum_apply, Finset.sum_apply]
  simp only [G_apply, Pi.single_apply]
  split_ifs <;> simp

theorem stack_injective (u : Fin 3 → ZMod 2) (h : ∀ i, G i u = 0) : u = 0 := by
  funext i
  have := congrFun (h i) 0
  simpa [G_apply] using this

end ResXor.Scope
