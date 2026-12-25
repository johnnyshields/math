/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/Exchange/Minors/Spec.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.Exchange.Natural
import SkewCoframeRigidity.RowDegreeCoherent

/-!
# The generic causal minor and its specialization to the Toeplitz graph

Formalizes `shields-2026-skew-coframe-rigidity.tex`, `thm:finite-exchange`, the first step of the
proof of `eq:exchange-minors`: identifying the variables of the generic causal matrix at each
gap `k` with one letter `h_k` sends `det L_{X_D,Y_D}` to the coherent Jacobi–Trudi determinant of
`D`.  The minor is homogeneous of degree `r` in the component variables.  Sorry-free.
-/

namespace SkewCoframeRigidity.Exchange

open SkewCofactorIndependence SkewCoframeRigidity.Coframe Polynomial
open scoped Polynomial Matrix

variable {n : ℕ}

section Spec

variable (Sg : Finset ℕ) (M : ℕ)

/-- The ring of the generic causal matrix. -/
abbrev CausalRing : Type := MvPolynomial (CompVar Sg M) ℚ

/-- The Toeplitz specialization: the variable of gap `k` is the coherent letter `H_k`. -/
noncomputable def toeplitzHom : CausalRing Sg M →ₐ[ℚ] CohRing :=
  MvPolynomial.aeval fun v => MvPolynomial.X v.1

/-- The matrix of the generic causal matrix on the flags of `D`. -/
noncomputable def causalMat (D : BetaDiagram (n + 1)) : Matrix (Fin (n + 1)) (Fin (n + 1))
    (CausalRing Sg M) :=
  Matrix.of fun i j => genericL Sg M (D.row i).toNat (D.col j).toNat

theorem minorOf_eq_det (D : BetaDiagram (n + 1)) :
    minorOf (genericL Sg M) D = (causalMat Sg M D).det := rfl

theorem toeplitzHom_genericL (x y : ℕ) :
    toeplitzHom Sg M (genericL Sg M x y) = if y ≤ x ∧ x ≤ M then MvPolynomial.X (x - y) else 0 := by
  unfold genericL
  split_ifs with h
  · exact MvPolynomial.aeval_X _ _
  · simp

theorem toeplitzHom_causalMat (D : BetaDiagram (n + 1)) (hDn : D.col (Fin.last n) = 0)
    (hD : span D ≤ M) :
    (toeplitzHom Sg M : CausalRing Sg M →+* CohRing).mapMatrix (causalMat Sg M D) =
      fullMatrixOf (MvPolynomial.X : ℕ → CohRing) D := by
  refine Matrix.ext fun i j => ?_
  simp only [causalMat, fullMatrixOf, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  have h1 : 0 ≤ D.col j := hDn ▸ D.col_strictAnti.antitone (Fin.le_last j)
  have h2 : D.row i ≤ (span D : ℤ) := by
    have := D.row_strictAnti.antitone (Fin.zero_le i)
    have := Coframe.row_zero_eq D hDn
    omega
  have h3 := D.row_nonempty i
  have h4 : 0 ≤ D.col i := hDn ▸ D.col_strictAnti.antitone (Fin.le_last i)
  change toeplitzHom Sg M _ = _
  rw [toeplitzHom_genericL]
  unfold letterOf
  by_cases hc : D.col j ≤ D.row i
  · rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_right (by omega)]
    congr 1
    omega
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]

theorem toeplitzHom_minor (D : BetaDiagram (n + 1)) (hDn : D.col (Fin.last n) = 0)
    (hD : span D ≤ M) : toeplitzHom Sg M (minorOf (genericL Sg M) D) = cohSchur D := by
  rw [minorOf_eq_det]
  have := RingHom.map_det (toeplitzHom Sg M : CausalRing Sg M →+* CohRing) (causalMat Sg M D)
  change (toeplitzHom Sg M : CausalRing Sg M →+* CohRing) _ = _
  rw [this, toeplitzHom_causalMat Sg M D hDn hD]
  rfl

end Spec

end SkewCoframeRigidity.Exchange
