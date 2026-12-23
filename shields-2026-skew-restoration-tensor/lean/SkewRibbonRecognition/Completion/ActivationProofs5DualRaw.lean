-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActivationProofs5DualRaw.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActivationProofs5DualRaw.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActivationProofs5DualRaw.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.TransposeProfile
import SkewRibbonRecognition.Comparison.CurrentDegree

/-!
# The adjugate vectors of a profile and its coframes

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:structured-dual` (`app:endpoints`).

For the Jacobi-Trudi matrix `A` of a profile, the column `y ↦ adj(A)_{y,0}` (the cofactors along the
top row) and the row `x ↦ adj(A)_{last,x}` (the cofactors along the last column) are the raw right
and left coframes: with `κ = adj(A)_{last,0} ≠ 0`, `κ G = ∑_y adj(A)_{y,0} z^y` and
`κ C = ∑_x adj(A)_{last,x} z^{S - x}`, where `G`, `C` are the right and left coframes of the profile
(`C_mul_rightCoframe`, `C_mul_leftCoframe`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewRibbonRecognition.Endpoints Matrix

/-- The fraction field of `Λ`. -/
abbrev FL : Type := FractionRing Lambda

/-- The embedding of `Λ` into its fraction field. -/
noncomputable abbrev phi : Lambda →+* FL := algebraMap Lambda FL

theorem letterOf_frac (k : ℤ) : letterOf fracLetters k = phi (hh k) := by
  simp only [SkewCoframeRigidity.Coframe.letterOf, Endpoints.fracLetters,
    Comparison.lambdaLetters, SkewGluing.hh, phi]
  split_ifs <;> simp

section Raw

variable {n : ℕ} (P : Profile n)

/-- The column `y ↦ adj(A)_{y,0}` of the adjugate of the Jacobi-Trudi matrix. -/
noncomputable def rawR (l : Fin (n + 1)) : Lambda := adjugate (jtMatrix P 0) l 0

/-- The row `x ↦ adj(A)_{last,x}` of the adjugate of the Jacobi-Trudi matrix. -/
noncomputable def rawC (k : Fin (n + 1)) : Lambda := adjugate (jtMatrix P 0) (Fin.last n) k

theorem sum_jt_rawR (i : Fin (n + 1)) :
    ∑ l, jtMatrix P 0 i l * rawR P l = if i = 0 then P.schur else 0 := by
  have h := congrFun (congrFun (Matrix.mul_adjugate (jtMatrix P 0)) i) 0
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, det_jtMatrix_zero] at h
  simpa [rawR] using h

theorem sum_rawC_jt (j : Fin (n + 1)) :
    ∑ k, rawC P k * jtMatrix P 0 k j = if j = Fin.last n then P.schur else 0 := by
  have h := congrFun (congrFun (Matrix.adjugate_mul (jtMatrix P 0)) (Fin.last n)) j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, det_jtMatrix_zero] at h
  simpa [rawC, eq_comm] using h

theorem rawC_zero : rawC P 0 = rawR P (Fin.last n) := rfl

/-- The right adjugate vector in the coframe polynomial. -/
noncomputable def RR : Polynomial FL :=
  ∑ l, Polynomial.C (phi (rawR P l)) * Polynomial.X ^ (P.zeta l).toNat

/-- The left adjugate vector in the coframe polynomial. -/
noncomputable def CC : Polynomial FL :=
  ∑ k, Polynomial.C (phi (rawC P k)) * Polynomial.X ^ (P.xi 0 - P.xi k).toNat

theorem rawR_castSucc (hT : IsUnit (properMatrixOf fracLetters (betaDiagramOf P)).det)
    (j : Fin n) :
    phi (rawR P j.castSucc) =
      phi (rawR P (Fin.last n)) * coframeVecOf fracLetters (betaDiagramOf P) j := by
  set T := properMatrixOf fracLetters (betaDiagramOf P) with hTdef
  set tv := topVecOf fracLetters (betaDiagramOf P) with htv
  set v : Fin n → FL := fun j => phi (rawR P j.castSucc) with hv
  have hTv : T *ᵥ v = -(phi (rawR P (Fin.last n)) • tv) := by
    ext k
    have h := sum_jt_rawR P k.succ
    rw [if_neg (Fin.succ_ne_zero k), Fin.sum_univ_castSucc] at h
    have h2 := congrArg phi h
    rw [map_add, map_sum, map_zero] at h2
    simp only [Matrix.mulVec, dotProduct, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    simp only [map_mul] at h2
    have e1 : ∀ j : Fin n, T k j = phi (jtMatrix P 0 k.succ j.castSucc) := fun j => by
      simp [hTdef, properMatrixOf, Comparison.jtMatrix, letterOf_frac, betaDiagramOf]
    have e2 : tv k = phi (jtMatrix P 0 k.succ (Fin.last n)) := by
      simp [htv, topVecOf, Comparison.jtMatrix, letterOf_frac, betaDiagramOf]
    rw [e2]
    simp only [e1, hv]
    linear_combination h2
  have hvv : v = phi (rawR P (Fin.last n)) • coframeVecOf fracLetters (betaDiagramOf P) := by
    have h1 : v = T⁻¹ *ᵥ (T *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul T hT, Matrix.one_mulVec]
    rw [h1, hTv, Matrix.mulVec_neg, Matrix.mulVec_smul]
    simp [coframeVecOf, hTdef, htv]
  exact congrFun hvv j

theorem RR_eq : RR P = (∑ j : Fin n, Polynomial.C (phi (rawR P j.castSucc)) *
      Polynomial.X ^ (P.zeta j.castSucc).toNat) + Polynomial.C (phi (rawR P (Fin.last n))) := by
  unfold RR
  rw [Fin.sum_univ_castSucc]
  have hz : (P.zeta (Fin.last n)).toNat = 0 := by rw [P.zeta_last]; rfl
  rw [hz, pow_zero, mul_one]

theorem C_mul_rightCoframe (hT : IsUnit (properMatrixOf fracLetters (betaDiagramOf P)).det) :
    Polynomial.C (phi (rawR P (Fin.last n))) * rightCoframe fracLetters P = RR P := by
  rw [RR_eq]
  have hG : rightCoframe fracLetters P = 1 + ∑ j : Fin n,
      Polynomial.C (coframeVecOf fracLetters (betaDiagramOf P) j) *
        Polynomial.X ^ (P.zeta j.castSucc).toNat := by
    unfold rightCoframe coframeOf
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have : colPos (betaDiagramOf P) j = (P.zeta j.castSucc).toNat := by
      simp [colPos, betaDiagramOf, P.zeta_last]
    rw [this]
  rw [hG, mul_add, mul_one, Finset.mul_sum, add_comm]
  refine congrArg₂ _ (Finset.sum_congr rfl fun j _ => ?_) rfl
  rw [rawR_castSucc P hT j, ← mul_assoc, Polynomial.C_mul]

theorem jtMatrix_rotate : jtMatrix P.rotate 0 =
    ((jtMatrix P 0).transpose).submatrix Fin.rev Fin.rev := by
  ext i j
  simp only [Comparison.jtMatrix, Matrix.of_apply, Matrix.submatrix_apply, Matrix.transpose_apply,
    P.xi_rotate, P.zeta_rotate]
  congr 1
  ring

theorem rawR_rotate (l : Fin (n + 1)) : rawR P.rotate l = rawC P l.rev := by
  unfold rawR rawC
  have h := congrFun (congrFun (Matrix.adjugate_submatrix_equiv_self (Fin.revPerm (n := n + 1))
    ((jtMatrix P 0).transpose)) l) 0
  rw [jtMatrix_rotate]
  refine Eq.trans h ?_
  simp [Fin.rev_zero]
  exact (congrFun (congrFun (Matrix.adjugate_transpose (jtMatrix P 0)) l.rev) (Fin.last n)).symm

theorem RR_rotate : RR P.rotate = CC P := by
  unfold RR CC
  rw [← Equiv.sum_comp (Fin.revPerm (n := n + 1))]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Fin.revPerm_apply, Fin.rev_rev, rawR_rotate, P.zeta_rotate]

theorem C_mul_leftCoframe (hT : IsUnit (properMatrixOf fracLetters (betaDiagramOf P.rotate)).det) :
    Polynomial.C (phi (rawR P (Fin.last n))) * leftCoframe fracLetters P = CC P := by
  rw [← RR_rotate, ← C_mul_rightCoframe P.rotate hT]
  have : rawR P.rotate (Fin.last n) = rawR P (Fin.last n) := by
    rw [rawR_rotate]
    simp [← rawC_zero]
  rw [this]
  rfl

end Raw

end SkewRibbonRecognition
