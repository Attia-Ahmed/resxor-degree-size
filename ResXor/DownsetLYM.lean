/-
Copyright (c) 2026 Attia Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Attia Ahmed
-/

module

public import Mathlib

/-!
# Down-closed set families: the prefix ratio inequality

Combinatorial core of Pang's Lemma 4.1. For a down-closed family `𝒩` of subsets of a finite type `α` with all
members of size `≤ K`, the fraction of `{S : |S| ≤ k}` covered by `𝒩` does not increase from `k = K - 1` to
`k = K`:
`|𝒩| · N(K-1) ≤ |𝒩 ∩ {|S| ≤ K-1}| · N(K)`, where `N(k) = #{S : |S| ≤ k} = ∑_{j ≤ k} C(|α|, j)`.

Route: local LYM (`Finset.local_lubell_yamamoto_meshalkin_inequality_mul`) on each slice, the shadow of a slice
lies in the next slice down, and a mediant argument.

* `card_filter_card_le_eq_sum` — `N(k) = ∑_{j ≤ k} C(|α|, j)`.
* `downset_ratio` — the prefix ratio inequality.
-/

@[expose] public section

namespace ResXor

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
/-- The number of `j`-subsets of `α` is `C(|α|, j)`. -/
theorem card_filter_card_eq (j : ℕ) :
    (univ.filter fun S : Finset α => S.card = j).card = (Fintype.card α).choose j := by
  rw [← Finset.powerset_univ, ← Finset.powersetCard_eq_filter, Finset.card_powersetCard,
    Finset.card_univ]

omit [DecidableEq α] in
/-- `N(k) = ∑_{j ≤ k} C(|α|, j)`. -/
theorem card_filter_card_le_eq_sum (k : ℕ) :
    (univ.filter fun S : Finset α => S.card ≤ k).card = ∑ j ∈ range (k + 1), (Fintype.card α).choose j := by
  rw [card_eq_sum_card_fiberwise (f := Finset.card) (t := range (k + 1))
    (fun S hS => by simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hS
                    simp only [coe_range, Set.mem_Iio]; omega)]
  refine sum_congr rfl fun j hj => ?_
  rw [filter_filter, ← card_filter_card_eq j]
  congr 1
  apply filter_congr
  intro S _
  have := mem_range.mp hj
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨by omega, h⟩

/-- One slice step: `s_{j+1} · C(n, j) ≤ s_j · C(n, j+1)` for a down-closed family. -/
theorem slice_step (𝒩 : Finset (Finset α)) (hdown : ∀ T ∈ 𝒩, ∀ j ∈ T, T.erase j ∈ 𝒩) (j : ℕ) :
    (𝒩.filter fun S => S.card = j + 1).card * (Fintype.card α).choose j ≤
      (𝒩.filter fun S => S.card = j).card * (Fintype.card α).choose (j + 1) := by
  set n := Fintype.card α
  by_cases hj : n < j + 1
  · have h0 : 𝒩.filter (fun S => S.card = j + 1) = ∅ :=
      filter_eq_empty_iff.mpr fun S _ h => by have := card_le_univ S; omega
    rw [h0, card_empty, zero_mul]; exact Nat.zero_le _
  · replace hj := not_lt.mp hj
    have hlym := local_lubell_yamamoto_meshalkin_inequality_mul
      (sized_slice (𝒜 := 𝒩) (r := j + 1))
    have hsub : shadow (slice 𝒩 (j + 1)) ⊆ 𝒩.filter (fun S => S.card = j) := by
      intro t ht
      obtain ⟨s, hs, a, ha, rfl⟩ := mem_shadow_iff.mp ht
      rw [mem_slice] at hs
      rw [mem_filter]
      refine ⟨hdown s hs.1 a ha, ?_⟩
      rw [card_erase_of_mem ha, hs.2]; rfl
    have hsl : slice 𝒩 (j + 1) = 𝒩.filter (fun S => S.card = j + 1) := rfl
    rw [hsl] at hlym
    have h1 : (𝒩.filter fun S => S.card = j + 1).card * (j + 1) ≤
        (𝒩.filter fun S => S.card = j).card * (n - j) := by
      calc _ ≤ (shadow (slice 𝒩 (j + 1))).card * (n - (j + 1) + 1) := by rw [hsl]; exact hlym
        _ ≤ (𝒩.filter fun S => S.card = j).card * (n - j) := by
          apply Nat.mul_le_mul (card_le_card hsub); omega
    have hid := Nat.choose_succ_right_eq n j
    apply Nat.le_of_mul_le_mul_right (c := j + 1) _ (Nat.succ_pos j)
    calc (𝒩.filter fun S => S.card = j + 1).card * n.choose j * (j + 1)
        = n.choose j * ((𝒩.filter fun S => S.card = j + 1).card * (j + 1)) := by ring
      _ ≤ n.choose j * ((𝒩.filter fun S => S.card = j).card * (n - j)) := Nat.mul_le_mul_left _ h1
      _ = (𝒩.filter fun S => S.card = j).card * (n.choose j * (n - j)) := by ring
      _ = (𝒩.filter fun S => S.card = j).card * n.choose (j + 1) * (j + 1) := by rw [← hid]; ring

/-- Chained slice ratios: `s_{i+d} · C(n, i) ≤ s_i · C(n, i+d)`. -/
theorem slice_chain (𝒩 : Finset (Finset α)) (hdown : ∀ T ∈ 𝒩, ∀ j ∈ T, T.erase j ∈ 𝒩) (i : ℕ) :
    ∀ d : ℕ, (𝒩.filter fun S => S.card = i + d).card * (Fintype.card α).choose i ≤
      (𝒩.filter fun S => S.card = i).card * (Fintype.card α).choose (i + d) := by
  set n := Fintype.card α
  intro d
  induction d with
  | zero => exact le_refl _
  | succ d ih =>
    set j := i + d with hj
    rw [show i + (d + 1) = j + 1 by omega]
    by_cases hn : n < j + 1
    · have h0 : 𝒩.filter (fun S => S.card = j + 1) = ∅ :=
        filter_eq_empty_iff.mpr fun S _ h => by have := card_le_univ S; omega
      rw [h0, card_empty, zero_mul]; exact Nat.zero_le _
    · replace hn := not_lt.mp hn
      have hpos : 0 < n.choose j := Nat.choose_pos (by omega)
      have hstep := slice_step 𝒩 hdown j
      apply Nat.le_of_mul_le_mul_right (c := n.choose j) _ hpos
      calc (𝒩.filter fun S => S.card = j + 1).card * n.choose i * n.choose j
          = ((𝒩.filter fun S => S.card = j + 1).card * n.choose j) * n.choose i := by ring
        _ ≤ ((𝒩.filter fun S => S.card = j).card * n.choose (j + 1)) * n.choose i :=
          Nat.mul_le_mul_right _ hstep
        _ = ((𝒩.filter fun S => S.card = j).card * n.choose i) * n.choose (j + 1) := by ring
        _ ≤ ((𝒩.filter fun S => S.card = i).card * n.choose j) * n.choose (j + 1) :=
          Nat.mul_le_mul_right _ ih
        _ = (𝒩.filter fun S => S.card = i).card * n.choose (j + 1) * n.choose j := by ring

/-- **Prefix ratio inequality** (combinatorial Lemma 4.1). -/
theorem downset_ratio (𝒩 : Finset (Finset α)) (K : ℕ)
    (hdown : ∀ T ∈ 𝒩, ∀ j ∈ T, T.erase j ∈ 𝒩) (hK : ∀ S ∈ 𝒩, S.card ≤ K) :
    𝒩.card * (univ.filter fun S : Finset α => S.card ≤ K - 1).card ≤
      (𝒩.filter fun S => S.card ≤ K - 1).card * (univ.filter fun S : Finset α => S.card ≤ K).card := by
  rcases Nat.eq_zero_or_pos K with rfl | hKpos
  · rw [filter_true_of_mem (fun S hS => hK S hS)]
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  rw [Nat.add_sub_cancel, card_filter_card_le_eq_sum, card_filter_card_le_eq_sum]
  set n := Fintype.card α
  set s : ℕ → ℕ := fun j => (𝒩.filter fun S => S.card = j).card with hs
  have h𝒩 : 𝒩.card = ∑ j ∈ range (k + 2), s j :=
    card_eq_sum_card_fiberwise (f := Finset.card) (t := range (k + 2))
      (fun S hS => by have := hK S hS; simp only [coe_range, Set.mem_Iio]; omega)
  have hP : (𝒩.filter fun S => S.card ≤ k).card = ∑ j ∈ range (k + 1), s j := by
    rw [card_eq_sum_card_fiberwise (f := Finset.card) (t := range (k + 1))
      (fun S hS => by
        simp only [coe_filter, Set.mem_ofPred_eq] at hS
        simp only [coe_range, Set.mem_Iio]; omega)]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    simp only [hs, filter_filter]
    congr 1
    apply filter_congr
    intro S _
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by omega, h⟩
  rw [h𝒩, hP, sum_range_succ s (k + 1), sum_range_succ (fun j => n.choose j) (k + 1)]
  set P := ∑ j ∈ range (k + 1), s j
  set Q := ∑ j ∈ range (k + 1), n.choose j
  have hmain : s (k + 1) * Q ≤ P * n.choose (k + 1) := by
    rw [mul_sum, sum_mul]
    apply sum_le_sum
    intro j hj
    have hjk := mem_range.mp hj
    have := slice_chain 𝒩 hdown j (k + 1 - j)
    rw [show j + (k + 1 - j) = k + 1 by omega] at this
    exact this
  calc (P + s (k + 1)) * Q = P * Q + s (k + 1) * Q := by ring
    _ ≤ P * Q + P * n.choose (k + 1) := Nat.add_le_add_left hmain _
    _ = P * (Q + n.choose (k + 1)) := by ring

end ResXor
