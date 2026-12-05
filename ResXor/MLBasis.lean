/-
Copyright (c) 2026 Attia Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Attia Ahmed
-/

module

public import ResXor.Basic
public import ResXor.LeadingTerms
public import ResXor.DownsetLYM

/-!
# The multilinear monomial basis and Pang's Lemma 4.1

* `monoBasis n` — the monomials `mono S`, `S ⊆ [n]`, form a basis of the functions on `𝔽₂ⁿ`.
* `lowDeg_iff` — `f` has degree `≤ k` iff its coefficients on sets of size `> k` vanish.
* `lowDeg_top`, `finrank_lowDeg` — `LowDeg n` is everything; `dim LowDeg k = ∑_{j ≤ k} C(n, j)`.
* `repr_varMul` — coefficients of `x_j · f`.
* `hilbert_ratio` — **Lemma 4.1** (Pang, v2): for a subspace `Z ≤ LowDeg K` whose degree-`≤ K-1` part is closed
  under multiplication by variables, `codim(Z ∩ LowDeg (K-1)) / N(K-1) ≥ codim(Z) / N(K)`, in cross-multiplied
  form. Proof: leading terms for a card-graded key (`LeadingTerms.lean`), the standard sets form a down-closed
  family, and the prefix ratio inequality (`DownsetLYM.lean`).
-/

@[expose] public section

namespace ResXor

open Module Finset

variable {n : ℕ}

/-! ### The monomial basis -/

/-- Indicator vector of a set of coordinates. -/
def indVec (T : Finset (Fin n)) : Fin n → ZMod 2 := fun i => if i ∈ T then 1 else 0

theorem mono_indVec (S T : Finset (Fin n)) : mono S (indVec T) = if S ⊆ T then 1 else 0 := by
  unfold mono indVec
  split_ifs with h
  · exact Finset.prod_eq_one fun i hi => by simp [h hi]
  · obtain ⟨i, hiS, hiT⟩ := Finset.not_subset.mp h
    exact Finset.prod_eq_zero hiS (by simp [hiT])

theorem mono_linearIndependent :
    LinearIndependent (ZMod 2) (fun S : Finset (Fin n) => (mono S : Fn n)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg T
  induction T using Finset.strongInduction with
  | H T ih =>
    have h := congrFun hg (indVec T)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mono_indVec, Pi.zero_apply] at h
    rw [Finset.sum_eq_single T] at h
    · simpa only [Finset.Subset.refl T, ↓reduceIte, mul_one] using h
    · intro S _ hST
      split_ifs with hsub
      · rw [ih S (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hST⟩), zero_mul]
      · rw [mul_zero]
    · intro h; exact absurd (Finset.mem_univ T) h

theorem card_finset_eq_finrank : Fintype.card (Finset (Fin n)) = finrank (ZMod 2) (Fn n) := by
  show Fintype.card (Finset (Fin n)) = finrank (ZMod 2) ((Fin n → ZMod 2) → ZMod 2)
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_finset, Fintype.card_fun, ZMod.card]

/-- The multilinear monomials form a basis of the functions on the cube. -/
noncomputable def monoBasis (n : ℕ) : Basis (Finset (Fin n)) (ZMod 2) (Fn n) :=
  basisOfLinearIndependentOfCardEqFinrank mono_linearIndependent card_finset_eq_finrank

@[simp] theorem monoBasis_apply (S : Finset (Fin n)) : monoBasis n S = mono S := by
  simp [monoBasis]

/-- Degree `≤ k` means: no coefficient on a set of size `> k`. -/
theorem lowDeg_iff {k : ℕ} {f : Fn n} :
    f ∈ LowDeg (Fin n) k ↔ ∀ S : Finset (Fin n), k < S.card → (monoBasis n).repr f S = 0 := by
  constructor
  · intro hf
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨T, hT, rfl⟩ := hg
      intro S hS
      rw [← monoBasis_apply, Basis.repr_self, Finsupp.single_apply]
      split_ifs with hTS
      · subst hTS; exact absurd hT (not_le.mpr hS)
      · rfl
    | zero => intro S _; simp
    | add f g _ _ hf hg => intro S hS; simp [hf S hS, hg S hS]
    | smul c f _ hf => intro S hS; simp [hf S hS]
  · intro h
    rw [← (monoBasis n).sum_repr f]
    refine Submodule.sum_mem _ fun S _ => ?_
    by_cases hS : k < S.card
    · rw [h S hS, zero_smul]; exact zero_mem _
    · rw [monoBasis_apply]
      exact Submodule.smul_mem _ _ (mono_mem_lowDeg S (by omega))

/-- Every function on `𝔽₂ⁿ` has degree `≤ n`. -/
theorem lowDeg_top : LowDeg (Fin n) n = ⊤ := by
  rw [eq_top_iff]
  intro f _
  rw [lowDeg_iff]
  intro S hS
  have := Finset.card_le_univ S
  rw [Fintype.card_fin] at this
  omega

theorem lowDeg_eq_span (k : ℕ) : LowDeg (Fin n) k =
    Submodule.span (ZMod 2) (Set.range fun S : {S : Finset (Fin n) // S.card ≤ k} => (mono S.1 : Fn n)) := by
  unfold LowDeg
  congr 1
  ext f
  constructor
  · rintro ⟨S, hS, rfl⟩; exact ⟨⟨S, hS⟩, rfl⟩
  · rintro ⟨⟨S, hS⟩, rfl⟩; exact ⟨S, hS, rfl⟩

theorem finrank_lowDeg_eq_card (k : ℕ) :
    finrank (ZMod 2) (LowDeg (Fin n) k) = (univ.filter fun S : Finset (Fin n) => S.card ≤ k).card := by
  have h := finrank_span_eq_card
    (b := fun S : {S : Finset (Fin n) // S.card ≤ k} => (mono S.1 : Fn n))
    (mono_linearIndependent.comp Subtype.val Subtype.val_injective)
  rw [lowDeg_eq_span, h, Fintype.card_subtype]

/-- `dim LowDeg k = ∑_{j ≤ k} C(n, j)`. -/
theorem finrank_lowDeg (k : ℕ) :
    finrank (ZMod 2) (LowDeg (Fin n) k) = ∑ j ∈ Finset.range (k + 1), n.choose j := by
  rw [finrank_lowDeg_eq_card, card_filter_card_le_eq_sum, Fintype.card_fin]

/-! ### Multiplication by a variable -/

/-- Coefficients of `x_j · f`: the coefficient on `U` collects the coefficients on every `T` with
`insert j T = U`. -/
theorem repr_varMul (j : Fin n) (f : Fn n) (U : Finset (Fin n)) :
    (monoBasis n).repr (fun x => x j * f x) U =
      ∑ T, if insert j T = U then (monoBasis n).repr f T else 0 := by
  have hf : (fun x => x j * f x) = ∑ T, (monoBasis n).repr f T • (mono (insert j T) : Fn n) := by
    conv_lhs => rw [← (monoBasis n).sum_repr f]
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, monoBasis_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← mono_insert j T x]; ring
  rw [hf, map_sum]
  simp only [map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [← monoBasis_apply, Basis.repr_self, Finsupp.single_apply]
  split_ifs <;> simp

/-! ### A card-graded key -/

/-- Card-graded binary key on subsets of `Fin n`. -/
def mkey (n : ℕ) (S : Finset (Fin n)) : ℕ := S.card * 2 ^ n + ∑ i ∈ S, 2 ^ (i : ℕ)

theorem sum_two_pow_lt (S : Finset (Fin n)) : ∑ i ∈ S, 2 ^ (i : ℕ) < 2 ^ n := by
  have h := Nat.geomSum_lt (m := 2) (s := S.map Fin.valEmbedding) (n := n) le_rfl (by
    intro k hk
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hk
    exact i.2)
  simpa using h

theorem eq_of_mul_add {a b x y N : ℕ} (hx : x < N) (hy : y < N) (h : a * N + x = b * N + y) :
    a = b ∧ x = y := by
  have hN : 0 < N := by omega
  have h1 : (a * N + x) / N = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hx, zero_add]
  have h2 : (b * N + y) / N = b := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hy, zero_add]
  have hab : a = b := by rw [← h1, ← h2, h]
  subst hab
  exact ⟨rfl, by omega⟩

theorem mkey_injective : Function.Injective (mkey n) := by
  intro S T h
  unfold mkey at h
  obtain ⟨-, hsum⟩ := eq_of_mul_add (sum_two_pow_lt S) (sum_two_pow_lt T) h
  have hmap : S.map Fin.valEmbedding = T.map Fin.valEmbedding :=
    Finset.geomSum_injective (n := 2) le_rfl (by simpa using hsum)
  exact Finset.map_injective _ hmap

theorem mkey_insert {j : Fin n} {S : Finset (Fin n)} (hj : j ∉ S) :
    mkey n (insert j S) = mkey n S + 2 ^ n + 2 ^ (j : ℕ) := by
  unfold mkey
  rw [Finset.card_insert_of_notMem hj, Finset.sum_insert hj]
  ring

theorem card_le_of_mkey_le {S T : Finset (Fin n)} (h : mkey n T ≤ mkey n S) : T.card ≤ S.card := by
  by_contra hc
  have hc' : S.card + 1 ≤ T.card := by omega
  have hS := sum_two_pow_lt S
  have hm := Nat.mul_le_mul_right (2 ^ n) hc'
  unfold mkey at h
  rw [Nat.add_mul, one_mul] at hm
  have hT : 0 ≤ ∑ i ∈ T, 2 ^ (i : ℕ) := Nat.zero_le _
  linarith

/-- Multiplying a lead witness by a variable outside its lead moves the lead to `insert j S`. -/
theorem isLead_varMul {Z : Submodule (ZMod 2) (Fn n)} {S : Finset (Fin n)} {j : Fin n} (hj : j ∉ S)
    {f : Fn n} (hf0 : (monoBasis n).repr f S ≠ 0)
    (hft : ∀ γ, mkey n S < mkey n γ → (monoBasis n).repr f γ = 0)
    (hg : (fun x => x j * f x) ∈ Z) : IsLead (monoBasis n) (mkey n) Z (insert j S) := by
  have h2n : 0 < 2 ^ n := by positivity
  have h2j : 0 < 2 ^ (j : ℕ) := by positivity
  refine ⟨_, hg, ?_, ?_⟩
  · rw [repr_varMul, Finset.sum_eq_single S]
    · simpa using hf0
    · intro T _ hTS
      split_ifs with hT
      · by_cases hjT : j ∈ T
        · have hTe : T = insert j S := by rw [← hT, Finset.insert_eq_of_mem hjT]
          exact hft T (by rw [hTe, mkey_insert hj]; omega)
        · exfalso
          apply hTS
          have := congrArg (fun A => A.erase j) hT
          simpa [Finset.erase_insert hjT, Finset.erase_insert hj] using this
      · rfl
    · intro h; exact absurd (Finset.mem_univ S) h
  · intro U hU
    rw [repr_varMul]
    refine Finset.sum_eq_zero fun T _ => ?_
    split_ifs with hT
    · by_contra hc
      have hle : mkey n T ≤ mkey n S := by
        by_contra hlt
        exact hc (hft T (by omega))
      have hins : mkey n (insert j T) ≤ mkey n (insert j S) := by
        by_cases hjT : j ∈ T
        · rw [Finset.insert_eq_of_mem hjT, mkey_insert hj]; omega
        · rw [mkey_insert hjT, mkey_insert hj]; omega
      rw [hT] at hins
      omega
    · rfl

/-! ### Lemma 4.1 -/

open scoped Classical in
/-- **Pang's Lemma 4.1** (Hilbert ratio), cross-multiplied: for `Z ≤ LowDeg K` whose degree-`≤ K-1` members stay
in `Z` after multiplication by any variable,
`codim_K(Z) · N(K-1) ≤ codim_{K-1}(Z ∩ LowDeg (K-1)) · N(K)`, with `N(k) = dim LowDeg k`. -/
theorem hilbert_ratio {n : ℕ} (Z : Submodule (ZMod 2) (Fn n)) (K : ℕ) (hZ : Z ≤ LowDeg (Fin n) K)
    (hmul : ∀ f ∈ Z, f ∈ LowDeg (Fin n) (K - 1) → ∀ j : Fin n, (fun x => x j * f x) ∈ Z) :
    (finrank (ZMod 2) (LowDeg (Fin n) K) - finrank (ZMod 2) Z) *
        finrank (ZMod 2) (LowDeg (Fin n) (K - 1)) ≤
      (finrank (ZMod 2) (LowDeg (Fin n) (K - 1)) - finrank (ZMod 2) ↥(Z ⊓ LowDeg (Fin n) (K - 1))) *
        finrank (ZMod 2) (LowDeg (Fin n) K) := by
  -- a lead witness of size `≤ k` has degree `≤ k`
  have hwit : ∀ {f : Fn n} {S : Finset (Fin n)} {k : ℕ}, (monoBasis n).repr f S ≠ 0 →
      (∀ γ, mkey n S < mkey n γ → (monoBasis n).repr f γ = 0) → S.card ≤ k →
        f ∈ LowDeg (Fin n) k := by
    intro f S k _ htop hk
    rw [lowDeg_iff]
    intro T hT
    apply htop
    by_contra hle
    have := card_le_of_mkey_le (not_lt.mp hle)
    omega
  have hleadK : ∀ S, IsLead (monoBasis n) (mkey n) Z S → S.card ≤ K := by
    intro S hS
    obtain ⟨f, hf, h0, -⟩ := hS
    by_contra hc
    exact h0 ((lowDeg_iff.mp (hZ hf)) S (not_le.mp hc))
  have hleadZ' : ∀ S, IsLead (monoBasis n) (mkey n) (Z ⊓ LowDeg (Fin n) (K - 1)) S ↔
      IsLead (monoBasis n) (mkey n) Z S ∧ S.card ≤ K - 1 := by
    intro S
    constructor
    · intro hS
      obtain ⟨f, hf, h0, htop⟩ := hS
      have hf' := Submodule.mem_inf.mp hf
      refine ⟨⟨f, hf'.1, h0, htop⟩, ?_⟩
      by_contra hc
      exact h0 ((lowDeg_iff.mp hf'.2) S (not_le.mp hc))
    · rintro ⟨hS, hc⟩
      obtain ⟨f, hf, h0, htop⟩ := hS
      exact ⟨f, Submodule.mem_inf.mpr ⟨hf, hwit h0 htop hc⟩, h0, htop⟩
  have hdimZ := finrank_eq_card_isLead (monoBasis n) (mkey n) mkey_injective Z
  have hdimZ' := finrank_eq_card_isLead (monoBasis n) (mkey n) mkey_injective
    (Z ⊓ LowDeg (Fin n) (K - 1))
  rw [finrank_lowDeg_eq_card, finrank_lowDeg_eq_card, hdimZ, hdimZ']
  set A := univ.filter (IsLead (monoBasis n) (mkey n) Z) with hAdef
  set A' := univ.filter (IsLead (monoBasis n) (mkey n) (Z ⊓ LowDeg (Fin n) (K - 1))) with hA'def
  set 𝒩 := (univ.filter fun S : Finset (Fin n) => S.card ≤ K) \ A with h𝒩def
  have hAsub : A ⊆ univ.filter fun S : Finset (Fin n) => S.card ≤ K := by
    intro S hS
    rw [hAdef, mem_filter] at hS
    rw [mem_filter]
    exact ⟨mem_univ _, hleadK S hS.2⟩
  have hA'sub : A' ⊆ univ.filter fun S : Finset (Fin n) => S.card ≤ K - 1 := by
    intro S hS
    rw [hA'def, mem_filter] at hS
    rw [mem_filter]
    exact ⟨mem_univ _, ((hleadZ' S).mp hS.2).2⟩
  have hcard𝒩 : 𝒩.card = (univ.filter fun S : Finset (Fin n) => S.card ≤ K).card - A.card :=
    card_sdiff_of_subset hAsub
  have h𝒩filt : 𝒩.filter (fun S => S.card ≤ K - 1) =
      (univ.filter fun S : Finset (Fin n) => S.card ≤ K - 1) \ A' := by
    ext S
    simp only [h𝒩def, hAdef, hA'def, mem_filter, mem_sdiff, mem_univ, true_and, hleadZ']
    constructor
    · rintro ⟨⟨_, hnl⟩, hk⟩
      exact ⟨hk, fun h => hnl h.1⟩
    · rintro ⟨hk, hnl⟩
      exact ⟨⟨by omega, fun h => hnl ⟨h, hk⟩⟩, hk⟩
  have hcard𝒩' : (𝒩.filter fun S => S.card ≤ K - 1).card =
      (univ.filter fun S : Finset (Fin n) => S.card ≤ K - 1).card - A'.card := by
    rw [h𝒩filt, card_sdiff_of_subset hA'sub]
  rw [← hcard𝒩, ← hcard𝒩']
  apply downset_ratio 𝒩 K
  · intro T hT j hjT
    simp only [h𝒩def, hAdef, mem_sdiff, mem_filter, mem_univ, true_and] at hT ⊢
    refine ⟨card_erase_le.trans hT.1, fun hlead => hT.2 ?_⟩
    obtain ⟨f, hf, h0, htop⟩ := hlead
    have hcardE : (T.erase j).card ≤ K - 1 := by
      rw [card_erase_of_mem hjT]; have := hT.1; omega
    have hfK1 := hwit h0 htop hcardE
    have hl := isLead_varMul (Finset.notMem_erase j T) h0 htop (hmul f hf hfK1 j)
    rwa [Finset.insert_erase hjT] at hl
  · intro S hS
    simp only [h𝒩def, mem_sdiff, mem_filter] at hS
    exact hS.1.2

end ResXor
