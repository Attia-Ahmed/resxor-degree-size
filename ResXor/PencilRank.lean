/-
Copyright (c) 2026 Attia Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Attia Ahmed
-/

module

public import Mathlib

/-!
# Rank retention for Boolean pencils in characteristic two

General linear algebra used by the `p = 2` case of Pang's degree–size relation for `Res(⊕)`
(arXiv 2610.00837v2, §3–§4). It replaces, for `p = 2`, the route through the multiplicity
Schwartz–Zippel lemma and Frobenius descent over `𝔽_p(λ)` (Lemmas 3.1–3.3, Corollary 3.5 there).

* `finrank_map_add_finrank_inf_ker` — rank–nullity on a subspace.
* `finrank_sup_map_add_finrank_inf_comap` — `dim (Z + G A) + dim (A ∩ G⁻¹ Z) = dim Z + dim A`:
  the rank of `A → V/Z, u ↦ [G u]` is `dim A - dim (A ∩ G⁻¹ Z)`.
* `two_map_le` — the two-map inequality behind the averaging.
* `pencil_average` — **Boolean pencil averaging.** Let `G i` (`i ∈ s`) be linear maps on `V` over a
  field of characteristic two and `Z ≤ Z'`, `T`, `A` subspaces with `G i A ⊆ T`, `G i Z ⊆ Z'`,
  `T ∩ Z' ⊆ Z`, and, on `A`, `G i G j - G j G i` and `G i G i - G i` with values in `Z'`.
  Then the average over `c ⊆ s` of the rank of `∑_{i ∈ c} G i` (from `A` to `V/Z`) is at least half
  the rank of the stacked map `u ↦ ([G i u])_{i ∈ s}`:
  `2 ∑_{c ⊆ s} dim (A ∩ N_c) ≤ 2^{|s|} (dim A + dim (A ∩ ⋂_{i ∈ s} N_{i}))`.
* `exists_pencil_good` — some `c ⊆ s` has `2 dim (A ∩ N_c) ≤ dim A + dim (A ∩ ⋂ N_i)`.

The hypotheses say that the `G i` act like commuting idempotents up to one extra level `Z'`; no
extension field and no multiplicities are used. All results are proved; no `sorry`, no axioms beyond
the standard three.
-/

@[expose] public section

namespace ResXor

open Module

section RankNullity

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W]

/-- Rank–nullity on a subspace: `dim G(A) + dim (A ∩ ker G) = dim A`. -/
theorem finrank_map_add_finrank_inf_ker (G : V →ₗ[K] W) (A : Submodule K V) :
    finrank K ↥(A.map G) + finrank K ↥(A ⊓ LinearMap.ker G) = finrank K ↥A := by
  have h := (G.domRestrict A).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  have h2 := Submodule.finrank_map_subtype_eq A ((LinearMap.ker G).comap A.subtype)
  rw [Submodule.map_comap_subtype] at h2
  omega

/-- The rank of `u ↦ [G u]` from `A` to `W / Z`, in additive form:
`dim (Z ⊔ G A) + dim (A ⊓ G⁻¹ Z) = dim Z + dim A`. -/
theorem finrank_sup_map_add_finrank_inf_comap [FiniteDimensional K W] (G : V →ₗ[K] W) (Z : Submodule K W)
    (A : Submodule K V) :
    finrank K ↥(Z ⊔ A.map G) + finrank K ↥(A ⊓ Z.comap G) = finrank K ↥Z + finrank K ↥A := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq Z (A.map G)
  have h2 := finrank_map_add_finrank_inf_ker G A
  have h3 := finrank_map_add_finrank_inf_ker G (A ⊓ Z.comap G)
  have e1 : Z ⊓ A.map G = (A ⊓ Z.comap G).map G := by
    ext w
    simp only [Submodule.mem_inf, Submodule.mem_map, Submodule.mem_comap]
    constructor
    · rintro ⟨hz, u, hu, rfl⟩
      exact ⟨u, ⟨hu, hz⟩, rfl⟩
    · rintro ⟨u, ⟨hu, hz⟩, rfl⟩
      exact ⟨hz, u, hu, rfl⟩
  have e2 : A ⊓ Z.comap G ⊓ LinearMap.ker G = A ⊓ LinearMap.ker G := by
    ext u
    simp only [Submodule.mem_inf, Submodule.mem_comap, LinearMap.mem_ker]
    constructor
    · rintro ⟨⟨hu, _⟩, hk⟩
      exact ⟨hu, hk⟩
    · rintro ⟨hu, hk⟩
      exact ⟨⟨hu, by rw [hk]; exact Z.zero_mem⟩, hk⟩
  rw [e1] at h1
  rw [e2] at h3
  omega

end RankNullity

section Pencil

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
  have hPQ : (A ⊓ Z.comap X) ⊓ (A ⊓ Z.comap Y) = A ⊓ Z.comap Y ⊓ Z.comap X := by
    ext u
    simp only [Submodule.mem_inf, Submodule.mem_comap]
    tauto
  have hPQR : ((A ⊓ Z.comap X) ⊔ (A ⊓ Z.comap Y)) ⊓ (A ⊓ Z.comap (X + Y)) =
      A ⊓ Z.comap Y ⊓ Z.comap X := by
    apply le_antisymm
    · intro x hx
      rw [Submodule.mem_inf, Submodule.mem_sup] at hx
      obtain ⟨⟨y, hy, z, hz, rfl⟩, hR⟩ := hx
      simp only [Submodule.mem_inf, Submodule.mem_comap] at hy hz hR ⊢
      have h1 : X z + Y y ∈ Z := by
        have h := hR.2
        rw [LinearMap.add_apply, map_add, map_add] at h
        have e : X z + Y y = X y + X z + (Y y + Y z) - X y - Y z := by abel
        rw [e]
        exact Z.sub_mem (Z.sub_mem h hy.2) hz.2
      have h2 : X z ∈ Z := by
        apply hT _ (hXA z hz.1)
        have e : X z = X (X z + Y y) - (X (X z) - X z) - (X (Y y) - Y (X y)) - Y (X y) := by
          rw [map_add]; abel
        rw [e]
        exact Z'.sub_mem (Z'.sub_mem (Z'.sub_mem (hXZ _ h1) (hidem z hz.1)) (hcomm y hy.1))
          (hYZ _ hy.2)
      have h3 : Y y ∈ Z := by
        have e : Y y = (X z + Y y) - X z := by abel
        rw [e]
        exact Z.sub_mem h1 h2
      refine ⟨⟨hR.1, ?_⟩, ?_⟩
      · rw [map_add]; exact Z.add_mem h3 hz.2
      · rw [map_add]; exact Z.add_mem hy.2 h2
    · intro x hx
      simp only [Submodule.mem_inf, Submodule.mem_comap] at hx
      refine Submodule.mem_inf.mpr ⟨Submodule.mem_sup_left (Submodule.mem_inf.mpr ⟨hx.1.1, hx.2⟩),
        Submodule.mem_inf.mpr ⟨hx.1.1, ?_⟩⟩
      rw [Submodule.mem_comap, LinearMap.add_apply]
      exact Z.add_mem hx.2 hx.1.2
  have d1 := Submodule.finrank_sup_add_finrank_inf_eq (A ⊓ Z.comap X) (A ⊓ Z.comap Y)
  have d2 := Submodule.finrank_sup_add_finrank_inf_eq ((A ⊓ Z.comap X) ⊔ (A ⊓ Z.comap Y))
    (A ⊓ Z.comap (X + Y))
  have d3 : finrank K ↥((A ⊓ Z.comap X) ⊔ (A ⊓ Z.comap Y) ⊔ (A ⊓ Z.comap (X + Y))) ≤
      finrank K ↥A :=
    Submodule.finrank_mono (sup_le (sup_le inf_le_left inf_le_left) inf_le_left)
  rw [hPQ] at d1
  rw [hPQR] at d2
  omega

variable [CharP K 2] {ι : Type*} [DecidableEq ι]

omit [FiniteDimensional K V] [CharP K 2] [DecidableEq ι] in
/-- A sum of maps sends `v` into `S` when each summand does. -/
theorem sum_apply_mem (G : ι → V →ₗ[K] V) (c : Finset ι) {S : Submodule K V} (v : V)
    (h : ∀ i ∈ c, G i v ∈ S) : (∑ i ∈ c, G i) v ∈ S := by
  rw [LinearMap.sum_apply]
  exact S.sum_mem h

omit [FiniteDimensional K V] [CharP K 2] [DecidableEq ι] in
/-- Commutation of a partial sum with one more map, up to `Z'`. -/
theorem sum_comm_mem (G : ι → V →ₗ[K] V) (c : Finset ι) (a : ι) (Z' : Submodule K V) (u : V)
    (h : ∀ i ∈ c, G i (G a u) - G a (G i u) ∈ Z') :
    (∑ i ∈ c, G i) (G a u) - G a ((∑ i ∈ c, G i) u) ∈ Z' := by
  rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum, ← Finset.sum_sub_distrib]
  exact Z'.sum_mem h

omit [FiniteDimensional K V] in
/-- In characteristic two a sum of pairwise commuting idempotents (up to `Z'`) is idempotent
(up to `Z'`). -/
theorem sum_idem_mem (G : ι → V →ₗ[K] V) (Z' A : Submodule K V) :
    ∀ c : Finset ι, (∀ i ∈ c, ∀ u ∈ A, G i (G i u) - G i u ∈ Z') →
      (∀ i ∈ c, ∀ j ∈ c, ∀ u ∈ A, G i (G j u) - G j (G i u) ∈ Z') →
      ∀ u ∈ A, (∑ i ∈ c, G i) ((∑ i ∈ c, G i) u) - (∑ i ∈ c, G i) u ∈ Z' := by
  intro c
  induction c using Finset.induction_on with
  | empty =>
    intro _ _ u _
    simp
  | insert a c ha ih =>
    intro hidem hcomm u hu
    have ih' := ih (fun i hi => hidem i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj => hcomm i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)) u hu
    have hc := sum_comm_mem G c a Z' u
      (fun i hi => hcomm i (Finset.mem_insert_of_mem hi) a (Finset.mem_insert_self a c) u hu)
    have ha' := hidem a (Finset.mem_insert_self a c) u hu
    rw [Finset.sum_insert ha]
    have two : G a ((∑ i ∈ c, G i) u) + G a ((∑ i ∈ c, G i) u) = 0 := by
      rw [← two_smul K (G a ((∑ i ∈ c, G i) u)), CharTwo.two_eq_zero, zero_smul]
    have e : (G a + ∑ i ∈ c, G i) ((G a + ∑ i ∈ c, G i) u) - (G a + ∑ i ∈ c, G i) u =
        (G a (G a u) - G a u) + ((∑ i ∈ c, G i) ((∑ i ∈ c, G i) u) - (∑ i ∈ c, G i) u) +
          ((∑ i ∈ c, G i) (G a u) - G a ((∑ i ∈ c, G i) u)) +
          (G a ((∑ i ∈ c, G i) u) + G a ((∑ i ∈ c, G i) u)) := by
      simp only [LinearMap.add_apply, map_add]
      abel
    rw [e, two, add_zero]
    exact Z'.add_mem (Z'.add_mem ha' ih') hc

/-- **Boolean pencil averaging** (characteristic two). With `N_c = (∑_{i ∈ c} G i)⁻¹ Z`, for every
`A' ≤ A`: `2 ∑_{c ⊆ s} dim (A' ∩ N_c) ≤ 2^{|s|} (dim A' + dim (A' ∩ ⋂_{i ∈ s} (G i)⁻¹ Z))`. -/
theorem pencil_average (G : ι → V →ₗ[K] V) (Z Z' T A : Submodule K V)
    (hT : ∀ w ∈ T, w ∈ Z' → w ∈ Z) :
    ∀ s : Finset ι, (∀ i ∈ s, ∀ u ∈ A, G i u ∈ T) → (∀ i ∈ s, ∀ z ∈ Z, G i z ∈ Z') →
      (∀ i ∈ s, ∀ j ∈ s, ∀ u ∈ A, G i (G j u) - G j (G i u) ∈ Z') →
      (∀ i ∈ s, ∀ u ∈ A, G i (G i u) - G i u ∈ Z') →
      ∀ A' ≤ A, 2 * ∑ c ∈ s.powerset, finrank K ↥(A' ⊓ Z.comap (∑ i ∈ c, G i)) ≤
        2 ^ s.card * (finrank K ↥A' + finrank K ↥(A' ⊓ ⨅ i ∈ s, Z.comap (G i))) := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ _ _ _ A' _
    have h1 : A' ≤ A' ⊓ ⨅ i ∈ (∅ : Finset ι), Z.comap (G i) :=
      le_inf le_rfl (le_iInf₂ fun i hi => absurd hi (Finset.notMem_empty i))
    have h2 := Submodule.finrank_mono h1
    have h3 := Submodule.finrank_mono (inf_le_left : A' ⊓ Z.comap (∑ i ∈ (∅ : Finset ι), G i) ≤ A')
    rw [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero]
    omega
  | insert a s ha ih =>
    intro hGA hZ hcomm hidem A' hA'
    have hA'' : A' ⊓ Z.comap (G a) ≤ A := le_trans inf_le_left hA'
    have IH := ih (fun i hi => hGA i (Finset.mem_insert_of_mem hi))
      (fun i hi => hZ i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj => hcomm i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
      (fun i hi => hidem i (Finset.mem_insert_of_mem hi)) _ hA''
    have key : ∀ c ∈ s.powerset,
        finrank K ↥(A' ⊓ Z.comap (∑ i ∈ c, G i)) +
            finrank K ↥(A' ⊓ Z.comap (∑ i ∈ insert a c, G i)) +
            finrank K ↥(A' ⊓ Z.comap (G a)) ≤
          finrank K ↥A' + 2 * finrank K ↥(A' ⊓ Z.comap (G a) ⊓ Z.comap (∑ i ∈ c, G i)) := by
      intro c hc
      rw [Finset.mem_powerset] at hc
      have hac : a ∉ c := fun h => ha (hc h)
      have hcs : ∀ i ∈ c, i ∈ insert a s := fun i hi => Finset.mem_insert_of_mem (hc hi)
      have h2 := two_map_le (∑ i ∈ c, G i) (G a) Z Z' T A'
        (fun u hu => sum_apply_mem G c u fun i hi => hGA i (hcs i hi) u (hA' hu))
        (fun z hz => sum_apply_mem G c z fun i hi => hZ i (hcs i hi) z hz)
        (hZ a (Finset.mem_insert_self a s)) hT
        (sum_idem_mem G Z' A' c (fun i hi u hu => hidem i (hcs i hi) u (hA' hu))
          (fun i hi j hj u hu => hcomm i (hcs i hi) j (hcs j hj) u (hA' hu)))
        (fun u hu => sum_comm_mem G c a Z' u
          (fun i hi => hcomm i (hcs i hi) a (Finset.mem_insert_self a s) u (hA' hu)))
      rw [Finset.sum_insert hac, add_comm (G a)]
      omega
    have hsum := Finset.sum_le_sum key
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_add_distrib,
      Finset.sum_const, ← Finset.mul_sum, Finset.card_powerset, smul_eq_mul, smul_eq_mul] at hsum
    have hinf : A' ⊓ ⨅ i ∈ insert a s, Z.comap (G i) =
        A' ⊓ Z.comap (G a) ⊓ ⨅ i ∈ s, Z.comap (G i) := by
      rw [Finset.iInf_insert, inf_assoc]
    rw [Finset.sum_powerset_insert ha, Finset.card_insert_of_notMem ha, pow_succ, hinf]
    nlinarith [IH, hsum]

/-- Some partial sum `∑_{i ∈ c} G i` retains at least half of the stacked rank:
`2 dim (A ∩ N_c) ≤ dim A + dim (A ∩ ⋂_{i ∈ s} (G i)⁻¹ Z)`. -/
theorem exists_pencil_good (G : ι → V →ₗ[K] V) (Z Z' T A : Submodule K V) (s : Finset ι)
    (hT : ∀ w ∈ T, w ∈ Z' → w ∈ Z)
    (hGA : ∀ i ∈ s, ∀ u ∈ A, G i u ∈ T) (hZ : ∀ i ∈ s, ∀ z ∈ Z, G i z ∈ Z')
    (hcomm : ∀ i ∈ s, ∀ j ∈ s, ∀ u ∈ A, G i (G j u) - G j (G i u) ∈ Z')
    (hidem : ∀ i ∈ s, ∀ u ∈ A, G i (G i u) - G i u ∈ Z') :
    ∃ c ⊆ s, 2 * finrank K ↥(A ⊓ Z.comap (∑ i ∈ c, G i)) ≤
      finrank K ↥A + finrank K ↥(A ⊓ ⨅ i ∈ s, Z.comap (G i)) := by
  have h := pencil_average G Z Z' T A hT s hGA hZ hcomm hidem A le_rfl
  have hne : s.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset s⟩
  have hle : ∑ c ∈ s.powerset, 2 * finrank K ↥(A ⊓ Z.comap (∑ i ∈ c, G i)) ≤
      ∑ c ∈ s.powerset, (finrank K ↥A + finrank K ↥(A ⊓ ⨅ i ∈ s, Z.comap (G i))) := by
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_powerset, smul_eq_mul]
    exact h
  obtain ⟨c, hc, hc'⟩ := Finset.exists_le_of_sum_le hne hle
  exact ⟨c, Finset.mem_powerset.mp hc, hc'⟩

end Pencil

end ResXor
