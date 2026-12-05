/-
Copyright (c) 2026 Attia Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Attia Ahmed
-/

module

public import ResXor.Basic
public import ResXor.PencilRank

/-!
# One approximator step (Pang's Lemma 4.2 at `p = 2`, `d = 1`)

For a degree-`D` pseudo-ideal `I`, a linear clause `L` and a multiplier `P`, Pang's annihilator space is
`Z_P(k) = {f ∈ LowDeg k : f · gEq e · P ∈ I for all e ∈ L}` (`annZ`) and `c_P(k)` its codimension in `LowDeg k`
(`codim`).

`approx_step`: if `deg P ≤ a` and `K + a + 2 ≤ D`, some `q ∈ gSpan L` satisfies
`2 c_{P(1+q)}(K) + c_P(K-1) ≤ 2 c_P(K)`.

Proof: `Z_{P(1+q)}(K) ⊇ Z_P(K) + q · LowDeg(K-1)` (since `q (1 + q) = 0` on the cube), and the rank of
`u ↦ [q u]` modulo `Z_P(K)` is at least half the rank of the stacked map `u ↦ ([gEq e · u])_e` for a good choice
of `q` (`exists_pencil_good`, the Boolean pencil averaging lemma; its extra level is `Z_P(K+1)`). The kernel of
the stacked map lies in `Z_P(K-1)` because `gEq e · gEq e = gEq e`. This replaces Pang's Lemmas 3.1–3.3 and
Corollary 3.5 (multiplicity Schwartz–Zippel and Frobenius descent) at `p = 2`.

`annZ_mul_var`: `Z_P(K)` is closed under multiplication by a variable on its degree-`(K-1)` part (input to the
Hilbert-function ratio, Pang's Lemma 4.1).
-/

@[expose] public section

namespace ResXor

open Module

variable {n D : ℕ}

/-- Pang's annihilator space `Z_P(k)`. -/
def annZ (I : PseudoIdeal n D) (L : LinClause n) (P : Fn n) (k : ℕ) : Submodule (ZMod 2) (Fn n) where
  carrier := {f | f ∈ LowDeg (Fin n) k ∧ ∀ e ∈ L, f * gEq e * P ∈ I.carrier}
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    exact ⟨add_mem hf hg, fun e he => by
      rw [add_mul, add_mul]; exact add_mem (hf' e he) (hg' e he)⟩
  zero_mem' := ⟨zero_mem _, fun e _ => by rw [zero_mul, zero_mul]; exact zero_mem _⟩
  smul_mem' := by
    rintro c f ⟨hf, hf'⟩
    exact ⟨Submodule.smul_mem _ c hf, fun e he => by
      rw [smul_mul_assoc, smul_mul_assoc]; exact Submodule.smul_mem _ c (hf' e he)⟩

theorem mem_annZ {I : PseudoIdeal n D} {L : LinClause n} {P : Fn n} {k : ℕ} {f : Fn n} :
    f ∈ annZ I L P k ↔ f ∈ LowDeg (Fin n) k ∧ ∀ e ∈ L, f * gEq e * P ∈ I.carrier := Iff.rfl

theorem annZ_le (I : PseudoIdeal n D) (L : LinClause n) (P : Fn n) (k : ℕ) :
    annZ I L P k ≤ LowDeg (Fin n) k := fun _ hf => hf.1

/-- Pang's `c_P(k)`: the codimension of `Z_P(k)` in `LowDeg k`. -/
noncomputable def codim (I : PseudoIdeal n D) (L : LinClause n) (P : Fn n) (k : ℕ) : ℕ :=
  finrank (ZMod 2) (LowDeg (Fin n) k) - finrank (ZMod 2) (annZ I L P k)

theorem finrank_annZ_le (I : PseudoIdeal n D) (L : LinClause n) (P : Fn n) (k : ℕ) :
    finrank (ZMod 2) (annZ I L P k) ≤ finrank (ZMod 2) (LowDeg (Fin n) k) :=
  Submodule.finrank_mono (annZ_le I L P k)

/-- `Z_P(K) ∩ LowDeg(K-1) = Z_P(K-1)`. -/
theorem annZ_inf_lowDeg (I : PseudoIdeal n D) (L : LinClause n) (P : Fn n) {K k : ℕ} (hk : k ≤ K) :
    annZ I L P K ⊓ LowDeg (Fin n) k = annZ I L P k := by
  ext f
  simp only [Submodule.mem_inf, mem_annZ]
  constructor
  · rintro ⟨⟨_, h⟩, hk'⟩; exact ⟨hk', h⟩
  · rintro ⟨hk', h⟩; exact ⟨⟨lowDeg_mono hk hk', h⟩, hk'⟩

/-- Closure under multiplication by a variable on the degree-`(K-1)` part. -/
theorem annZ_mul_var (I : PseudoIdeal n D) (L : LinClause n) {P : Fn n} {a K : ℕ}
    (hP : P ∈ LowDeg (Fin n) a) (hK : 1 ≤ K) (hbud : K + a + 1 ≤ D) :
    ∀ f ∈ annZ I L P K, f ∈ LowDeg (Fin n) (K - 1) → ∀ j : Fin n, (fun x => x j * f x) ∈ annZ I L P K := by
  intro f hf hfK j
  have hx : (fun x : Fin n → ZMod 2 => x j * f x) = (fun x => x j) * f := rfl
  rw [hx]
  refine ⟨lowDeg_mono (by omega) (lowDeg_mul (var_mem_lowDeg j) hfK), fun e he => ?_⟩
  rw [show (fun x : Fin n → ZMod 2 => x j) * f * gEq e * P = (f * gEq e * P) * (fun x => x j) by ring]
  exact I.absorb (hf.2 e he) (lowDeg_mul (lowDeg_mul hfK (gEq_mem_lowDeg e)) hP) (var_mem_lowDeg j)
    (by omega)

/-- With `deg P ≤ a` and `K + 1 + a ≤ D`, `Z_P(K)` contains `I ∩ LowDeg K`. -/
theorem inf_le_annZ (I : PseudoIdeal n D) (L : LinClause n) {P : Fn n} {a K : ℕ}
    (hP : P ∈ LowDeg (Fin n) a) (hbud : K + 1 + a ≤ D) :
    I.carrier ⊓ LowDeg (Fin n) K ≤ annZ I L P K := by
  rintro f ⟨hfI, hfK⟩
  refine ⟨hfK, fun e _ => ?_⟩
  rw [mul_assoc]
  exact I.absorb hfI hfK (lowDeg_mul (gEq_mem_lowDeg e) hP) (by omega)

theorem approx_mul_one_add_self (f : Fn n) : f * (1 + f) = 0 := by
  rw [mul_add, mul_one, fun_mul_self]
  funext x
  have h : ∀ c : ZMod 2, c + c = 0 := by decide
  exact h (f x)

/-- **Pang's Lemma 4.2 (p = 2, d = 1).** One approximator factor `1 + q` removes at least half of
`c_P(K-1)` from `c_P(K)`. -/
theorem approx_step (I : PseudoIdeal n D) (L : LinClause n) {P : Fn n} {a K : ℕ}
    (hP : P ∈ LowDeg (Fin n) a) (hK : 1 ≤ K) (hbud : K + a + 2 ≤ D) :
    ∃ q ∈ gSpan L, 2 * codim I L (P * (1 + q)) K + codim I L P (K - 1) ≤ 2 * codim I L P K := by
  classical
  let g : Fin L.length → Fn n := fun i => gEq (L.get i)
  let G : Fin L.length → Fn n →ₗ[ZMod 2] Fn n := fun i => LinearMap.mulLeft (ZMod 2) (g i)
  have hG : ∀ i u, G i u = g i * u := fun _ _ => rfl
  have hg1 : ∀ i, g i ∈ LowDeg (Fin n) 1 := fun i => gEq_mem_lowDeg _
  have hT : ∀ w ∈ LowDeg (Fin n) K, w ∈ annZ I L P (K + 1) → w ∈ annZ I L P K :=
    fun w hw hw' => ⟨hw, hw'.2⟩
  have hGA : ∀ i ∈ (Finset.univ : Finset (Fin L.length)), ∀ u ∈ LowDeg (Fin n) (K - 1),
      G i u ∈ LowDeg (Fin n) K := by
    intro i _ u hu
    rw [hG]; exact lowDeg_mono (by omega) (lowDeg_mul (hg1 i) hu)
  have hZ : ∀ i ∈ (Finset.univ : Finset (Fin L.length)), ∀ z ∈ annZ I L P K,
      G i z ∈ annZ I L P (K + 1) := by
    intro i _ z hz
    rw [hG]
    refine ⟨lowDeg_mono (by omega) (lowDeg_mul (hg1 i) hz.1), fun e he => ?_⟩
    rw [show g i * z * gEq e * P = (z * gEq e * P) * g i by ring]
    exact I.absorb (hz.2 e he) (lowDeg_mul (lowDeg_mul hz.1 (gEq_mem_lowDeg e)) hP) (hg1 i) (by omega)
  have hcomm : ∀ i ∈ (Finset.univ : Finset (Fin L.length)), ∀ j ∈ (Finset.univ : Finset (Fin L.length)),
      ∀ u ∈ LowDeg (Fin n) (K - 1), G i (G j u) - G j (G i u) ∈ annZ I L P (K + 1) := by
    intro i _ j _ u _
    simp only [hG]
    rw [show g i * (g j * u) - g j * (g i * u) = 0 by ring]
    exact zero_mem _
  have hidem : ∀ i ∈ (Finset.univ : Finset (Fin L.length)), ∀ u ∈ LowDeg (Fin n) (K - 1),
      G i (G i u) - G i u ∈ annZ I L P (K + 1) := by
    intro i _ u _
    simp only [hG]
    rw [← mul_assoc, fun_mul_self, sub_self]
    exact zero_mem _
  obtain ⟨c, -, hc⟩ := exists_pencil_good G (annZ I L P K) (annZ I L P (K + 1)) (LowDeg (Fin n) K)
    (LowDeg (Fin n) (K - 1)) Finset.univ hT hGA hZ hcomm hidem
  let q : Fn n := ∑ i ∈ c, g i
  have hGc : ∀ u, (∑ i ∈ c, G i) u = q * u := by
    intro u
    rw [LinearMap.sum_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => hG i u
  have hq : q ∈ gSpan L :=
    Submodule.sum_mem _ fun i _ => gEq_mem_gSpan (List.mem_iff_get.mpr ⟨i, rfl⟩)
  have hq1 : q ∈ LowDeg (Fin n) 1 := gSpan_le_lowDeg L hq
  refine ⟨q, hq, ?_⟩
  -- the new annihilator contains `Z_P(K) + q · LowDeg(K-1)`
  have hsup : annZ I L P K ⊔ (LowDeg (Fin n) (K - 1)).map (∑ i ∈ c, G i) ≤
      annZ I L (P * (1 + q)) K := by
    refine sup_le ?_ ?_
    · intro f hf
      refine ⟨hf.1, fun e he => ?_⟩
      rw [show f * gEq e * (P * (1 + q)) = f * gEq e * P + (f * gEq e * P) * q by ring]
      exact add_mem (hf.2 e he)
        (I.absorb (hf.2 e he) (lowDeg_mul (lowDeg_mul hf.1 (gEq_mem_lowDeg e)) hP) hq1 (by omega))
    · rintro _ ⟨u, hu, rfl⟩
      rw [hGc]
      refine ⟨lowDeg_mono (by omega) (lowDeg_mul hq1 hu), fun e _ => ?_⟩
      rw [show q * u * gEq e * (P * (1 + q)) = u * gEq e * P * (q * (1 + q)) by ring,
        approx_mul_one_add_self, mul_zero]
      exact zero_mem _
  -- the kernel of the stacked map lies in `Z_P(K-1)`
  have hker : LowDeg (Fin n) (K - 1) ⊓ ⨅ i ∈ (Finset.univ : Finset (Fin L.length)),
      (annZ I L P K).comap (G i) ≤ annZ I L P (K - 1) := by
    intro u hu
    rw [Submodule.mem_inf] at hu
    obtain ⟨huA, huI⟩ := hu
    refine ⟨huA, fun e he => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he
    have h1 := Submodule.mem_iInf _ |>.mp huI i
    have h2 := (Submodule.mem_iInf _ |>.mp h1 (Finset.mem_univ i))
    rw [Submodule.mem_comap, hG] at h2
    have h3 := h2.2 (L.get i) he
    rwa [show g i * u * gEq (L.get i) * P = u * gEq (L.get i) * P by
      rw [show g i * u * gEq (L.get i) * P = u * (g i * gEq (L.get i)) * P by ring]
      rw [show g i * gEq (L.get i) = gEq (L.get i) * gEq (L.get i) from rfl, fun_mul_self]] at h3
  set Sm := annZ I L P K ⊔ (LowDeg (Fin n) (K - 1)).map (∑ i ∈ c, G i) with hSm
  set Xc := LowDeg (Fin n) (K - 1) ⊓ (annZ I L P K).comap (∑ i ∈ c, G i) with hXc
  set Yc := LowDeg (Fin n) (K - 1) ⊓ ⨅ i ∈ (Finset.univ : Finset (Fin L.length)),
      (annZ I L P K).comap (G i) with hYc
  have e1 : finrank (ZMod 2) Sm + finrank (ZMod 2) Xc =
      finrank (ZMod 2) (annZ I L P K) + finrank (ZMod 2) (LowDeg (Fin n) (K - 1)) :=
    finrank_sup_map_add_finrank_inf_comap (∑ i ∈ c, G i) (annZ I L P K) (LowDeg (Fin n) (K - 1))
  have e2 : finrank (ZMod 2) Sm ≤ finrank (ZMod 2) (annZ I L (P * (1 + q)) K) :=
    Submodule.finrank_mono hsup
  have e3 : finrank (ZMod 2) Yc ≤ finrank (ZMod 2) (annZ I L P (K - 1)) := Submodule.finrank_mono hker
  have e0 : 2 * finrank (ZMod 2) Xc ≤ finrank (ZMod 2) (LowDeg (Fin n) (K - 1)) + finrank (ZMod 2) Yc := hc
  have e4 := finrank_annZ_le I L (P * (1 + q)) K
  have e5 := finrank_annZ_le I L P K
  have e6 := finrank_annZ_le I L P (K - 1)
  unfold codim
  omega

end ResXor
