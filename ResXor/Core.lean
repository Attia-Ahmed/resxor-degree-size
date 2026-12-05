/-
Copyright (c) 2026 Attia Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Attia Ahmed
-/

module

public import Mathlib

/-!
# Functions on the Boolean cube and linear clauses over `𝔽₂`

* `mono S` — the monomial function `x ↦ ∏_{i ∈ S} x i` on the cube; `LowDeg ι d` — the span of the monomials
  of size `≤ d` (functions of multilinear degree `≤ d`).
* `LinEq n` — a linear equation `coef · x = rhs` over `𝔽₂`; `LinClause n` — a disjunction of linear equations
  (a list; its width is its length), the lines of resolution over parities `Res(⊕)`.
* `LinClause.falsePoly C` — the function that is `1` exactly where `C` is false, `∏_e (e.eval x + e.rhs)`;
  it has degree at most the width of `C` (`falsePoly_lowDeg`).
-/

@[expose] public section

namespace ResXor

/-! ## Functions on the Boolean cube -/

section PC

variable {ι : Type*}

/-- The monomial function `x ↦ ∏_{i ∈ S} x i` on the Boolean cube. -/
def mono (S : Finset ι) (x : ι → ZMod 2) : ZMod 2 := ∏ i ∈ S, x i

/-- Functions on the cube of degree at most `d` (span of monomials of size `≤ d`). -/
def LowDeg (ι : Type*) (d : ℕ) : Submodule (ZMod 2) ((ι → ZMod 2) → ZMod 2) :=
  Submodule.span (ZMod 2) {f | ∃ S : Finset ι, S.card ≤ d ∧ f = mono S}

theorem mono_mem_lowDeg {d : ℕ} (S : Finset ι) (hS : S.card ≤ d) : mono S ∈ LowDeg ι d :=
  Submodule.subset_span ⟨S, hS, rfl⟩

end PC

/-! ## Linear equations and linear clauses over `𝔽₂` -/

/-- A linear equation `coef · x = rhs` over `GF(2)`. -/
structure LinEq (n : ℕ) where
  coef : Fin n → ZMod 2
  rhs : ZMod 2

/-- Left-hand side of a linear equation at `x`. -/
def LinEq.eval {n : ℕ} (e : LinEq n) (x : Fin n → ZMod 2) : ZMod 2 := ∑ i, e.coef i * x i

/-- A linear clause: a disjunction of linear equations. Its width is its length. -/
abbrev LinClause (n : ℕ) := List (LinEq n)

/-- The function that is `1` exactly where the clause is false: `∏_e (e.eval x + e.rhs)`. -/
def LinClause.falsePoly {n : ℕ} (C : LinClause n) (x : Fin n → ZMod 2) : ZMod 2 :=
  (C.map fun e => e.eval x + e.rhs).prod

/-! ## Degree bounds -/

section Degree

theorem zmod2_mul_self (a : ZMod 2) : a * a = a := by revert a; decide

theorem lowDeg_mono {ι : Type*} {d d' : ℕ} (h : d ≤ d') : LowDeg ι d ≤ LowDeg ι d' := by
  apply Submodule.span_mono
  rintro f ⟨S, hS, rfl⟩
  exact ⟨S, hS.trans h, rfl⟩

theorem mono_insert {ι : Type*} [DecidableEq ι] (i : ι) (S : Finset ι) (x : ι → ZMod 2) :
    x i * mono S x = mono (insert i S) x := by
  by_cases hi : i ∈ S
  · rw [Finset.insert_eq_of_mem hi]
    unfold mono
    rw [← Finset.mul_prod_erase S x hi, ← mul_assoc, zmod2_mul_self]
  · unfold mono
    rw [Finset.prod_insert hi]

/-- Multiplying a degree-`≤ d` function by a variable gives degree `≤ d + 1`. -/
theorem var_mul_mem {ι : Type*} {d : ℕ} (i : ι) {f : (ι → ZMod 2) → ZMod 2} (hf : f ∈ LowDeg ι d) :
    (fun x => x i * f x) ∈ LowDeg ι (d + 1) := by
  classical
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨S, hS, rfl⟩ := hg
    have h : (fun x => x i * mono S x) = mono (insert i S) := by
      funext x; exact mono_insert i S x
    rw [h]
    exact mono_mem_lowDeg _ ((Finset.card_insert_le i S).trans (by omega))
  | zero =>
    have h : (fun x : ι → ZMod 2 => x i * (0 : (ι → ZMod 2) → ZMod 2) x) = 0 := by
      funext x; simp
    rw [h]; exact zero_mem _
  | add f g _ _ hf hg =>
    have h : (fun x => x i * (f + g) x) = (fun x => x i * f x) + (fun x => x i * g x) := by
      funext x; simp [mul_add]
    rw [h]; exact add_mem hf hg
  | smul a f _ hf =>
    have h : (fun x => x i * (a • f) x) = a • (fun x => x i * f x) := by
      funext x; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [h]; exact Submodule.smul_mem _ a hf

theorem affine_expand {n : ℕ} (e : LinEq n) (f : (Fin n → ZMod 2) → ZMod 2) :
    (fun x => (e.eval x + e.rhs) * f x) = (∑ i, e.coef i • (fun x => x i * f x)) + e.rhs • f := by
  funext x
  simp only [LinEq.eval, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_mul, mul_assoc]

theorem affine_mul_lowDeg {n k : ℕ} (e : LinEq n) {f : (Fin n → ZMod 2) → ZMod 2}
    (hfk : f ∈ LowDeg (Fin n) k) : (fun x => (e.eval x + e.rhs) * f x) ∈ LowDeg (Fin n) (k + 1) := by
  rw [affine_expand]
  exact add_mem (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (var_mul_mem i hfk))
    (Submodule.smul_mem _ _ (lowDeg_mono (Nat.le_succ k) hfk))

theorem falsePoly_cons {n : ℕ} (e : LinEq n) (C : LinClause n) :
    LinClause.falsePoly (e :: C) = fun x => (e.eval x + e.rhs) * C.falsePoly x := by
  funext x; simp [LinClause.falsePoly]

theorem falsePoly_nil {n : ℕ} : LinClause.falsePoly ([] : LinClause n) = fun _ => 1 := by
  funext x; simp [LinClause.falsePoly]

theorem falsePoly_lowDeg {n : ℕ} (C : LinClause n) : C.falsePoly ∈ LowDeg (Fin n) C.length := by
  induction C with
  | nil =>
    rw [falsePoly_nil]
    have h : (fun _ : Fin n → ZMod 2 => (1 : ZMod 2)) = mono ∅ := by funext x; simp [mono]
    rw [h]; exact mono_mem_lowDeg _ (by simp)
  | cons e C ih =>
    rw [falsePoly_cons]
    exact affine_mul_lowDeg e ih

theorem mono_single {ι : Type*} (i : ι) : (mono ({i} : Finset ι)) = fun x => x i := by
  funext x; simp [mono]

end Degree

end ResXor
