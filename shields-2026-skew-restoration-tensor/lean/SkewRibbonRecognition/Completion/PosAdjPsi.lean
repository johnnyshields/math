-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosAdjPsi.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosAdjPsi.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosAdjPsi.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.PosRotDet
import SkewRibbonRecognition.Completion.SelfEmptySum

/-!
# The adjugate of the coarse Schur matrix at the two endpoint ports

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The positive finer,
intermediate width": for `Z = Φ_0 ψ(JT(X_V, Y_V))` reindexed by the ports, the first row and last
column of the adjugate are `Φ_0^{m-1}` times the images of the keyed adjugate of `V`
(`adj_left_psi`, `adj_right_psi`), and `det Z = Φ_0^m ψ(s_V)` (`det_psi`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Matrix

section adjPsi

theorem jtMatrix_zero_eq {n : ℕ} (P : Profile n) :
    Comparison.jtMatrix P 0 = SkewGluing.jtMatrix P.xi P.zeta := by
  ext i j
  simp [Comparison.jtMatrix, SkewGluing.jtMatrix]

variable {F : Type} [Field F] [Algebra ℚ F] {V : Diagram} (hV : IsConnectedSkew V)

include hV in
theorem adj_left_psi (Φ : ℕ → F) (hΦ : Φ 0 = 1) (Φ0 : F) (y0 x : Fin (betaX V).card)
    (hy0 : portYs V y0 = 0) :
    adjugate ((posZmat Φ Φ0 (cellProfile V).2).submatrix (portEquiv V) (portEquiv V)) y0 x =
      Φ0 ^ (cellProfile V).1 * psiOf Φ (diagramAdj V (portXs V x) 0) := by
  have hs : portEquiv V y0 = Fin.last _ := by
    apply (cellProfile V).2.zeta_strictAnti.injective
    have := portYs_eq_zeta hV y0
    rw [(cellProfile V).2.zeta_last]
    show (cellProfile V).2.zeta (portPerm V y0) = 0
    rw [← this, hy0]; rfl
  have hx : diagramAdj V (portXs V x) 0 = adjugate (SkewGluing.jtMatrix (cellProfile V).2.xi
      (cellProfile V).2.zeta) (Fin.last _) (portEquiv V x) := by
    rw [← (cellProfile V).2.zeta_last]
    unfold diagramAdj
    have : ((portXs V x : ℕ) : ℤ) = (cellProfile V).2.xi (portEquiv V x) := portXs_eq_xi hV x
    rw [this]
    exact EndpointRec.keyedAdj_eq _ _ _
  rw [Matrix.adjugate_submatrix_equiv_self, Matrix.submatrix_apply, hs, posZmat_adjugate,
    jtMatrix_zero_eq, hx]

include hV in
theorem adj_right_psi (Φ : ℕ → F) (hΦ : Φ 0 = 1) (Φ0 : F) (x0 y : Fin (betaX V).card)
    (hx0 : portXs V x0 = span V) :
    adjugate ((posZmat Φ Φ0 (cellProfile V).2).submatrix (portEquiv V) (portEquiv V)) y x0 =
      Φ0 ^ (cellProfile V).1 * psiOf Φ (diagramAdj V (span V) (portYs V y)) := by
  have hspan : (span V : ℤ) = (cellProfile V).2.xi 0 := EndpointRec.span_eq hV
  have hs : portEquiv V x0 = 0 := by
    apply (cellProfile V).2.xi_strictAnti.injective
    have := portXs_eq_xi hV x0
    show (cellProfile V).2.xi (portPerm V x0) = _
    rw [← this, hx0, hspan]
  have hy : diagramAdj V (span V) (portYs V y) = adjugate (SkewGluing.jtMatrix
      (cellProfile V).2.xi (cellProfile V).2.zeta) (portEquiv V y) 0 := by
    unfold diagramAdj
    have h1 : ((portYs V y : ℕ) : ℤ) = (cellProfile V).2.zeta (portEquiv V y) := portYs_eq_zeta hV y
    rw [hspan, h1]
    exact EndpointRec.keyedAdj_eq _ _ _
  rw [Matrix.adjugate_submatrix_equiv_self, Matrix.submatrix_apply, hs, posZmat_adjugate,
    jtMatrix_zero_eq, hy]

include hV in
theorem det_psi (Φ : ℕ → F) (Φ0 : F) :
    ((posZmat Φ Φ0 (cellProfile V).2).submatrix (portEquiv V) (portEquiv V)).det =
      Φ0 ^ ((cellProfile V).1 + 1) * psiOf Φ (cellSchur V) := by
  rw [Matrix.det_submatrix_equiv_self, posZmat_det, cellSchur_of_isConnectedSkew hV]

end adjPsi

end SkewRibbonRecognition
