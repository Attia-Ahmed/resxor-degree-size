/-
Copyright (c) 2026 Attia Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Attia Ahmed
-/

module

public import ResXor.Main

/-!
# Pang's size measure: refutation DAGs with multiset clauses

Pang (arXiv 2610.00837v2, §1) measures a `Res(PC₁/𝔽₂)` refutation by the number of nodes of its DAG; a line is a
disjunction of affine equations, with syntactic weakening, contraction, deletion of false constants, linear
combination and multiplication, and the default axioms `(0 = 0)` and `(x_i = 0) ∨ (x_i - 1 = 0)`.

* `PangDag F D`: the nodes of such a DAG in topological order. A clause is a `Multiset` of equations, so the
  active equation of a rule may sit anywhere in the clause and no permutation rule is needed; premises may be reused.
  The size is `D.length`.
* `seq_of_dag`: every `PangDag` with `S` nodes is simulated by a `PangSeq` (list clauses, active equation in front)
  with at most `3 S` lines: each step needs at most one `perm` line per premise.
* `pangRefutes_of_dag`, `pang_lower_bound_sharp_dag`, `pangCor13_sharp_dag`: the sharp bound
  `ln S ≥ D² / (64 n) - ln 3` for Pang's own size measure `S` = number of DAG nodes.
-/

@[expose] public section

namespace ResXor

variable {n : ℕ}

/-- Pang's `Res(PC₁/𝔽₂)` refutation DAGs in topological order, with clauses as multisets of affine equations. -/
inductive PangDag (F : List (LinClause n)) : List (Multiset (LinEq n)) → Prop
  | nil : PangDag F []
  | ax {L : List (Multiset (LinEq n))} {C : LinClause n} : PangDag F L → C ∈ F →
      PangDag F (L ++ [(C : Multiset (LinEq n))])
  | boolAx {L : List (Multiset (LinEq n))} (i : Fin n) : PangDag F L →
      PangDag F (L ++ [(([⟨Pi.single i 1, 0⟩, ⟨Pi.single i 1, 1⟩] : LinClause n) : Multiset (LinEq n))])
  | zeroAx {L : List (Multiset (LinEq n))} : PangDag F L →
      PangDag F (L ++ [(([⟨0, 0⟩] : LinClause n) : Multiset (LinEq n))])
  | weaken {L : List (Multiset (LinEq n))} {M : Multiset (LinEq n)} (B : Multiset (LinEq n)) : PangDag F L →
      M ∈ L → PangDag F (L ++ [B + M])
  | contract {L : List (Multiset (LinEq n))} {M : Multiset (LinEq n)} (e : LinEq n) : PangDag F L →
      (e ::ₘ e ::ₘ M) ∈ L → PangDag F (L ++ [e ::ₘ M])
  | dropFalse {L : List (Multiset (LinEq n))} {M : Multiset (LinEq n)} (c : LinEq n) : PangDag F L →
      (c ::ₘ M) ∈ L → c.coef = 0 → c.rhs ≠ 0 → PangDag F (L ++ [M])
  | lincomb {L : List (Multiset (LinEq n))} {M M' : Multiset (LinEq n)} (a b : ZMod 2) (e f : LinEq n) :
      PangDag F L → (e ::ₘ M) ∈ L → (f ::ₘ M') ∈ L → PangDag F (L ++ [eqLC a b e f ::ₘ (M + M')])
  | mulConst {L : List (Multiset (LinEq n))} {M : Multiset (LinEq n)} (c : ZMod 2) (e : LinEq n) :
      PangDag F L → (e ::ₘ M) ∈ L → PangDag F (L ++ [eqSmul c e ::ₘ M])
  | mulOfConst {L : List (Multiset (LinEq n))} {M : Multiset (LinEq n)} (e g : LinEq n) : PangDag F L →
      (e ::ₘ M) ∈ L → e.coef = 0 → PangDag F (L ++ [eqSmul e.rhs g ::ₘ M])

/-- A refutation DAG: it contains the empty clause. Pang's size is the number of nodes, `D.length`. -/
def PangDagRefutes (F : List (LinClause n)) (D : List (Multiset (LinEq n))) : Prop :=
  PangDag F D ∧ (0 : Multiset (LinEq n)) ∈ D

/-- Every node of `D` is represented by a line of `P`. -/
def Reps (D : List (Multiset (LinEq n))) (P : List (LinClause n)) : Prop :=
  ∀ M ∈ D, ∃ C ∈ P, (C : Multiset (LinEq n)) = M

theorem Reps.mono {D : List (Multiset (LinEq n))} {P Q : List (LinClause n)} (h : Reps D P)
    (hPQ : ∀ C ∈ P, C ∈ Q) : Reps D Q := fun M hM =>
  let ⟨C, hC, e⟩ := h M hM
  ⟨C, hPQ C hC, e⟩

theorem Reps.snoc {D : List (Multiset (LinEq n))} {Q : List (LinClause n)} (h : Reps D Q) {C : LinClause n}
    (hC : C ∈ Q) {M : Multiset (LinEq n)} (hCM : (C : Multiset (LinEq n)) = M) : Reps (D ++ [M]) Q := by
  intro M' hM'
  rcases List.mem_append.mp hM' with h1 | h1
  · exact h M' h1
  · rw [List.mem_singleton] at h1
    subst h1
    exact ⟨C, hC, hCM⟩

theorem coe_cons_toList (e : LinEq n) (M : Multiset (LinEq n)) :
    ((e :: M.toList : LinClause n) : Multiset (LinEq n)) = e ::ₘ M := by
  rw [← Multiset.cons_coe, Multiset.coe_toList]

/-- **Sequence simulation.** A DAG with `S` nodes gives a `PangSeq` with at most `3 S` lines representing every
node. -/
theorem seq_of_dag {F : List (LinClause n)} {D : List (Multiset (LinEq n))} (h : PangDag F D) :
    ∃ P : List (LinClause n), PangSeq F P ∧ P.length ≤ 3 * D.length ∧ Reps D P := by
  induction h with
  | nil => exact ⟨[], PangSeq.nil, by simp, fun M hM => by simp at hM⟩
  | @ax L C _ hC ih =>
    obtain ⟨P, hP, hlen, hrep⟩ := ih
    refine ⟨P ++ [C], PangSeq.ax hP hC, by simp; omega, ?_⟩
    exact (hrep.mono fun C' hC' => by simp [hC']).snoc (by simp) rfl
  | @boolAx L i _ ih =>
    obtain ⟨P, hP, hlen, hrep⟩ := ih
    refine ⟨_, PangSeq.boolAx i hP, by simp; omega, ?_⟩
    exact (hrep.mono fun C' hC' => by simp [hC']).snoc (List.mem_append_right _ (List.mem_singleton_self _)) rfl
  | @zeroAx L _ ih =>
    obtain ⟨P, hP, hlen, hrep⟩ := ih
    refine ⟨_, PangSeq.zeroAx hP, by simp; omega, ?_⟩
    exact (hrep.mono fun C' hC' => by simp [hC']).snoc (List.mem_append_right _ (List.mem_singleton_self _)) rfl
  | @weaken L M B _ hM ih =>
    obtain ⟨P, hP, hlen, hrep⟩ := ih
    obtain ⟨C, hC, hCM⟩ := hrep M hM
    refine ⟨P ++ [B.toList ++ C], PangSeq.weaken B.toList hP hC, by simp; omega, ?_⟩
    refine (hrep.mono fun C' hC' => by simp [hC']).snoc (C := B.toList ++ C) (by simp) ?_
    rw [← Multiset.coe_add, Multiset.coe_toList, hCM]
  | @contract L M e _ hM ih =>
    obtain ⟨P, hP, hlen, hrep⟩ := ih
    obtain ⟨C, hC, hCM⟩ := hrep _ hM
    have h1 : PangSeq F (P ++ [e :: e :: M.toList]) := by
      refine PangSeq.perm hP hC (Multiset.coe_eq_coe.mp ?_)
      rw [hCM, ← Multiset.cons_coe, ← Multiset.cons_coe, Multiset.coe_toList]
    have h2 := PangSeq.contract e h1 (List.mem_append_right _ (List.mem_singleton_self _))
    refine ⟨_, h2, by simp; omega, ?_⟩
    exact (hrep.mono fun C' hC' => by simp [hC']).snoc (List.mem_append_right _ (List.mem_singleton_self _))
      (coe_cons_toList e M)
  | @dropFalse L M c _ hM h0 h1 ih =>
    obtain ⟨P, hP, hlen, hrep⟩ := ih
    obtain ⟨C, hC, hCM⟩ := hrep _ hM
    have h1' : PangSeq F (P ++ [c :: M.toList]) :=
      PangSeq.perm hP hC (Multiset.coe_eq_coe.mp (hCM.trans (coe_cons_toList c M).symm))
    have h2 := PangSeq.dropFalse c h1' (List.mem_append_right _ (List.mem_singleton_self _)) h0 h1
    refine ⟨_, h2, by simp; omega, ?_⟩
    exact (hrep.mono fun C' hC' => by simp [hC']).snoc (List.mem_append_right _ (List.mem_singleton_self _))
      (Multiset.coe_toList M)
  | @lincomb L M M' a b e f _ hM hM' ih =>
    obtain ⟨P, hP, hlen, hrep⟩ := ih
    obtain ⟨C, hC, hCM⟩ := hrep _ hM
    obtain ⟨C', hC', hCM'⟩ := hrep _ hM'
    have h1 : PangSeq F (P ++ [e :: M.toList]) :=
      PangSeq.perm hP hC (Multiset.coe_eq_coe.mp (hCM.trans (coe_cons_toList e M).symm))
    have h2 : PangSeq F (P ++ [e :: M.toList] ++ [f :: M'.toList]) :=
      PangSeq.perm h1 (List.mem_append_left _ hC')
        (Multiset.coe_eq_coe.mp (hCM'.trans (coe_cons_toList f M').symm))
    have h3 := PangSeq.lincomb (C := M.toList) (C' := M'.toList) a b e f h2 (by simp) (by simp)
    refine ⟨_, h3, by simp; omega, ?_⟩
    refine (hrep.mono fun C' hC' => by simp [hC']).snoc (List.mem_append_right _ (List.mem_singleton_self _)) ?_
    rw [← Multiset.cons_coe, ← Multiset.coe_add, Multiset.coe_toList, Multiset.coe_toList]
  | @mulConst L M c e _ hM ih =>
    obtain ⟨P, hP, hlen, hrep⟩ := ih
    obtain ⟨C, hC, hCM⟩ := hrep _ hM
    have h1 : PangSeq F (P ++ [e :: M.toList]) :=
      PangSeq.perm hP hC (Multiset.coe_eq_coe.mp (hCM.trans (coe_cons_toList e M).symm))
    have h2 := PangSeq.mulConst c e h1 (List.mem_append_right _ (List.mem_singleton_self _))
    refine ⟨_, h2, by simp; omega, ?_⟩
    exact (hrep.mono fun C' hC' => by simp [hC']).snoc (List.mem_append_right _ (List.mem_singleton_self _))
      (coe_cons_toList _ M)
  | @mulOfConst L M e g _ hM h0 ih =>
    obtain ⟨P, hP, hlen, hrep⟩ := ih
    obtain ⟨C, hC, hCM⟩ := hrep _ hM
    have h1 : PangSeq F (P ++ [e :: M.toList]) :=
      PangSeq.perm hP hC (Multiset.coe_eq_coe.mp (hCM.trans (coe_cons_toList e M).symm))
    have h2 := PangSeq.mulOfConst e g h1 (List.mem_append_right _ (List.mem_singleton_self _)) h0
    refine ⟨_, h2, by simp; omega, ?_⟩
    exact (hrep.mono fun C' hC' => by simp [hC']).snoc (List.mem_append_right _ (List.mem_singleton_self _))
      (coe_cons_toList _ M)

/-- A refutation DAG with `S` nodes gives a `PangRefutes` line list with at most `3 S` lines. -/
theorem pangRefutes_of_dag {F : List (LinClause n)} {D : List (Multiset (LinEq n))} (h : PangDagRefutes F D) :
    ∃ P : List (LinClause n), PangRefutes F P ∧ P.length ≤ 3 * D.length := by
  obtain ⟨P, hP, hlen, hrep⟩ := seq_of_dag h.1
  obtain ⟨C, hC, hC0⟩ := hrep 0 h.2
  have hCnil : C = [] := (Multiset.coe_eq_zero C).mp hC0
  exact ⟨P, ⟨hP, hCnil ▸ hC⟩, hlen⟩

/-- **Sharp degree–size bound in Pang's size measure (pseudo-ideal form).** Every refutation DAG has
`S ≥ exp(D²/(64 n)) / 3` nodes. -/
theorem pang_lower_bound_sharp_dag {D w : ℕ} (I : PseudoIdeal n D) {F : List (LinClause n)}
    (hI1 : (1 : Fn n) ∉ I.carrier) (hax : ∀ C ∈ F, LinClause.falsePoly C ∈ I.carrier)
    (hw : ∀ C ∈ F, C.length ≤ w) (hD : 21 ≤ D) (hwD : 4 * w ≤ D) (G : List (Multiset (LinEq n)))
    (hG : PangDagRefutes F G) : Real.exp ((D : ℝ) ^ 2 / (64 * n)) ≤ 3 * G.length := by
  obtain ⟨P, hP, hlen⟩ := pangRefutes_of_dag hG
  calc Real.exp ((D : ℝ) ^ 2 / (64 * n)) ≤ P.length := pang_lower_bound_sharp I hI1 hax hw hD hwD P hP
    _ ≤ 3 * G.length := by exact_mod_cast hlen

/-- **Pang Cor 1.3 (sharp constant) in Pang's size measure.** If `Q(F)` has no degree-`D` standard PC refutation,
`D ≥ max(21, 4w)`, then every `Res(⊕₂)` refutation DAG of `F` has `S ≥ exp(D²/(64 n)) / 3` nodes. -/
theorem pangCor13_sharp_dag : ∀ (n : ℕ) (F : List (LinClause n)) (w D : ℕ), (∀ C ∈ F, C.length ≤ w) →
    4 * w ≤ D → 21 ≤ D → ¬ StdPCDerivable D (QF F) 1 → ∀ G : List (Multiset (LinEq n)), PangDagRefutes F G →
      Real.exp ((D : ℝ) ^ 2 / (64 * n)) ≤ 3 * G.length := by
  intro n F w D hw hwD hD hstd G hG
  obtain ⟨P, hP, hlen⟩ := pangRefutes_of_dag hG
  calc Real.exp ((D : ℝ) ^ 2 / (64 * n)) ≤ P.length := pangCor13_sharp n F w D hw hwD hD hstd P hP
    _ ≤ 3 * G.length := by exact_mod_cast hlen

end ResXor
