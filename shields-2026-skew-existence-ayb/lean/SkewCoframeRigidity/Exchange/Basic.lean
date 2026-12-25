/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/Exchange/Basic.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.Exchange.Cofactor

/-!
# Basic facts about the setting and its points

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «Periodic refinements of coframe exchange»
(`sec:periodic-exchange`), the preliminaries to `eq:exchange-cofactor`: both diagrams have the
span `M`, the coherent determinants and signed proper corners agree, and at a point of the graph
the proper matrices of `A`, `B` and their half-turns are invertible and `s_B = 0`.  Sorry-free.
-/

namespace SkewCoframeRigidity.Exchange

open SkewCofactorIndependence SkewCoframeRigidity.Coframe Polynomial
open scoped Polynomial Matrix

variable {n : ℕ}

namespace Setting

variable (S : Setting n)

theorem coequal :
    cohSchur S.A = cohSchur S.B ∧ cohCorner S.A = cohCorner S.B ∧ span S.A = span S.B :=
  let h := coequal_data S.connected_A S.schur_eq
  ⟨h.1, h.2.1, h.2.2.1⟩

theorem cohSchur_eq : cohSchur S.A = cohSchur S.B := S.coequal.1

theorem cohCorner_eq : cohCorner S.A = cohCorner S.B := S.coequal.2.1

theorem span_B : span S.B = S.M := S.coequal.2.2.symm

variable {S}

theorem IsMember.span_eq {D : BetaDiagram (n + 1)} (hD : S.IsMember D) : span D = S.M := by
  rcases hD with rfl | rfl
  · rfl
  · exact S.span_B

theorem IsMember.connected {D : BetaDiagram (n + 1)} (hD : S.IsMember D) : D.Connected := by
  rcases hD with rfl | rfl
  · exact S.connected_A
  · exact S.connected_B

theorem IsMember.normalized {D : BetaDiagram (n + 1)} (hD : S.IsMember D) :
    D.col (Fin.last n) = 0 := by
  rcases hD with rfl | rfl
  · exact S.normalized_A
  · exact S.normalized_B

theorem IsMember.rotation {D : BetaDiagram (n + 1)} (hD : S.IsMember D) :
    D.rotation.col (Fin.last n) = 0 :=
  BetaDiagram.rotation_col_last D hD.normalized

end Setting

section Evaluation

variable {E : Type*} [Field E] [CharZero E]

/-- Evaluating the coherent letters `X_k ↦ h k`. -/
noncomputable def evalLetters (h : ℕ → E) : CohRing →ₐ[ℚ] E := MvPolynomial.aeval h

theorem schurOf_eq_eval (h : ℕ → E) (D : BetaDiagram n) :
    schurOf h D = evalLetters h (cohSchur D) := by
  have h1 := RingHom.map_det (evalLetters h : CohRing →+* E) (fullMatrixOf MvPolynomial.X D)
  unfold cohSchur schurOf
  change _ = (evalLetters h : CohRing →+* E) _
  rw [h1]
  congr 1
  ext i j
  simp only [fullMatrixOf, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  have := letterOf_map (evalLetters h : CohRing →+* E) (map_zero _) (MvPolynomial.X : ℕ → CohRing)
    (D.row i - D.col j)
  rw [← this]
  congr 1
  funext k
  simp [evalLetters]

theorem cornerOf_eq_eval (h : ℕ → E) (D : BetaDiagram (n + 1)) :
    cornerOf h D = evalLetters h (cohCorner D) := by
  have h1 := RingHom.map_det (evalLetters h : CohRing →+* E)
    (properMatrixOf MvPolynomial.X D)
  unfold cohCorner cornerOf
  have e : properMatrixOf h D =
      (evalLetters h : CohRing →+* E).mapMatrix (properMatrixOf MvPolynomial.X D) := by
    have := properMatrixOf_map (evalLetters h : CohRing →+* E) (MvPolynomial.X : ℕ → CohRing) D
    rw [← this]
    congr 1
    funext k
    simp [evalLetters]
  rw [e, ← h1]
  simp

end Evaluation

theorem cornerPolynomial_vars_lt (D : BetaDiagram (n + 1)) (j : ℕ+)
    (hj : j ∈ D.cornerPolynomial.vars) : (j.val : ℤ) < D.largestLabel := by
  by_contra hcon
  apply (not_mem_vars_det D.cornerBoard j ?_) hj
  intro i k
  change j ∉ (complete (D.row i.succ - D.col k.castSucc)).vars
  rw [mem_vars_complete_iff]
  have := D.index_lt_largestLabel i.succ k.castSucc (Or.inl (Fin.succ_ne_zero i))
  omega

/-- Letters with `h₀ = 1` and `h₁, …, h_{M-1}` algebraically independent: the hypotheses of a point
that concern the lower letters. -/
structure LowerGeneric (S : Setting n) {E : Type*} [Field E] [CharZero E] (h : ℕ → E) : Prop where
  h_zero : h 0 = 1
  indep : AlgebraicIndependent ℚ (fun k : Set.Ioo 0 S.M => h k)

namespace LowerGeneric

variable {S : Setting n} {E : Type*} [Field E] [CharZero E] {h : ℕ → E}

/-- A nonzero polynomial in the letters `X_k`, `0 < k < M`, does not vanish at generic letters. -/
theorem eval_ne_zero (hg : LowerGeneric S h) {q : CohRing} (hq : q ≠ 0)
    (hv : ∀ k ∈ q.vars, 0 < k ∧ k < S.M) : evalLetters h q ≠ 0 := by
  obtain ⟨q', hq'⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range q
    (Subtype.val : Set.Ioo 0 S.M → ℕ) Subtype.val_injective
    (fun k hk => ⟨⟨k, hv k hk⟩, rfl⟩)
  have hinj := algebraicIndependent_iff_injective_aeval.mp hg.indep
  unfold evalLetters
  rw [← hq', MvPolynomial.aeval_rename]
  intro h0
  have := hinj (h0.trans (map_zero _).symm)
  apply hq
  rw [← hq', this, map_zero]

theorem evalLetters_physSpec (hg : LowerGeneric S h) (q : CohRing) :
    evalLetters h (physSpec q) = evalLetters h q := by
  have : (evalLetters h).comp physSpec = evalLetters h := by
    apply MvPolynomial.algHom_ext
    intro k
    by_cases hk : k = 0
    · subst hk; simp [physSpec, evalLetters, hg.h_zero]
    · simp [physSpec, evalLetters, hk]
  exact congrArg (fun f => f q) this

theorem properDet_ne_zero (hg : LowerGeneric S h) {D : BetaDiagram (n + 1)} (hD : S.IsMember D) :
    (properMatrixOf h D).det ≠ 0 := by
  have hc := hD.connected
  have e : properMatrixOf h D =
      (evalLetters h : CohRing →+* E).mapMatrix (properMatrixOf MvPolynomial.X D) := by
    have := properMatrixOf_map (evalLetters h : CohRing →+* E) (MvPolynomial.X : ℕ → CohRing) D
    rw [← this]
    congr 1
    funext k
    simp [evalLetters]
  rw [e, ← RingHom.map_det]
  change evalLetters h _ ≠ 0
  rw [← hg.evalLetters_physSpec, physSpec_properDet]
  apply hg.eval_ne_zero
  · intro h0
    exact D.cornerPolynomial_ne_zero hc (physInclude_injective (by simpa using h0))
  · intro k hk
    unfold physInclude at hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hk)
    refine ⟨j.pos, ?_⟩
    have := cornerPolynomial_vars_lt D j hj
    have h2 := Coframe.span_cast D
    have := hD.span_eq
    omega

theorem corner_ne_zero (hg : LowerGeneric S h) {D : BetaDiagram (n + 1)} (hD : S.IsMember D) :
    cornerOf h D ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (hg.properDet_ne_zero hD)

end LowerGeneric

namespace Point

variable {S : Setting n} {E : Type*} [Field E] [CharZero E] (p : Point S E)

theorem lowerGeneric : LowerGeneric S p.h := ⟨p.h_zero, p.indep⟩

theorem graph_member {D : BetaDiagram (n + 1)} (hD : S.IsMember D) : schurOf p.h D = 0 := by
  rcases hD with rfl | rfl
  · exact p.graph
  · rw [schurOf_eq_eval, ← S.cohSchur_eq, ← schurOf_eq_eval]; exact p.graph

theorem corner_B : cornerOf p.h S.B = cornerOf p.h S.A := by
  rw [cornerOf_eq_eval, cornerOf_eq_eval, S.cohCorner_eq]

theorem properDet_ne_zero {D : BetaDiagram (n + 1)} (hD : S.IsMember D) :
    (properMatrixOf p.h D).det ≠ 0 := p.lowerGeneric.properDet_ne_zero hD

theorem corner_ne_zero {D : BetaDiagram (n + 1)} (hD : S.IsMember D) : cornerOf p.h D ≠ 0 :=
  p.lowerGeneric.corner_ne_zero hD

theorem cofactor_eq {D : BetaDiagram (n + 1)} (hD : S.IsMember D) {x y : ℕ} (hx : x ≤ S.M) :
    cofactorAt p.h D x y =
      cornerOf p.h D * (p.U D).coeff y * (p.U D.rotation).coeff (S.M - x) := by
  have := cofactorAt_eq p.h D (p.properDet_ne_zero hD) (p.graph_member hD) hD.normalized
    (x := x) (by rw [hD.span_eq]; exact hx) y
  rw [hD.span_eq] at this
  exact this

end Point

end SkewCoframeRigidity.Exchange
