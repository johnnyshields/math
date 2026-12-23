-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActivationProofs9Source.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActivationProofs9Source.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActivationProofs9Source.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ActivationProofs9Flags
import SkewRibbonRecognition.Completion.ActivationProofs4Source

/-!
# The block matrix of the mixed source is its Jacobi--Trudi matrix

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-compound` (`app:physical`).  Over the
fraction field `F` of `Λ`, the block matrix `mxValMat` and its raised matrix `mxValRaised` of the
actual mixed source `J = μ.E` are the Jacobi--Trudi matrix of `J` and its raised matrix, with rows
and columns reindexed by equivalences `er`, `ec` of the block index set with the beta indices of `J`
(`mxSource_reindex`).  Consequently the block matrix is invertible (`mxDetM_ne_zero`) and
`(det M)² = φ(s_J)²`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open SkewGluing Matrix SkewCoframeRigidity.Coframe Endpoints

variable {μ : MarkedInner} {s t : ℤ}

theorem letterOf_frac (k : ℤ) :
    letterOf fracLetters k = algebraMap Lambda (FractionRing Lambda) (hh k) := by
  simp only [letterOf, fracLetters, lambdaLetters, SkewGluing.hh]
  split_ifs <;> simp

section Source

variable (hl : μ.IsLegal) (hc : μ.case = .d) (hph : μ.HasPhases s t)
include hl hc hph

/-- **The reindexing of the block set to the beta indices of `J`.** -/
theorem mxSource_reindex :
    ∃ (er ec : MxI (mxG μ) (mxK μ) (mxB μ) ≃ Fin ((cellProfile μ.E).1 + 1)),
      (∀ x, (cellProfile μ.E).2.xi (er x) = mxRho μ x) ∧
        ∀ y, (cellProfile μ.E).2.zeta (ec y) = mxColV μ s t y := by
  obtain ⟨er, her⟩ := exists_equiv_of_values (mxRho μ) (cellProfile μ.E).2.xi
    (mxRho_inj hl hc hph) (cellProfile μ.E).2.xi_strictAnti.injective
    fun v => by rw [mxRho_range hl hc hph, Endpoints.mem_betaX_iff]
  obtain ⟨ec, hec⟩ := exists_equiv_of_values (mxColV μ s t) (cellProfile μ.E).2.zeta
    (mxColV_inj hl hc hph) (cellProfile μ.E).2.zeta_strictAnti.injective
    fun v => by rw [mxColV_range hl hc hph, Endpoints.mem_betaY_iff]
  exact ⟨er, ec, her, hec⟩

/-- The block matrix is the Jacobi--Trudi matrix of `J`, reindexed. -/
theorem mxValMat_eq {er ec : MxI (mxG μ) (mxK μ) (mxB μ) ≃ Fin ((cellProfile μ.E).1 + 1)}
    (her : ∀ x, (cellProfile μ.E).2.xi (er x) = mxRho μ x)
    (hec : ∀ y, (cellProfile μ.E).2.zeta (ec y) = mxColV μ s t y) :
    mxValMat (letterOf fracLetters) (mxRho μ) (mxColV μ s t) =
      (algebraMap Lambda (FractionRing Lambda)).mapMatrix
        ((jtMatrix (cellProfile μ.E).2 0).submatrix er ec) := by
  ext x y
  simp only [mxValMat, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.submatrix_apply, jtMatrix, zero_add, her, hec]
  exact letterOf_frac _

/-- The raised block matrix is the raised Jacobi--Trudi matrix of `J`, reindexed. -/
theorem mxValRaised_eq {er ec : MxI (mxG μ) (mxK μ) (mxB μ) ≃ Fin ((cellProfile μ.E).1 + 1)}
    (her : ∀ x, (cellProfile μ.E).2.xi (er x) = mxRho μ x)
    (hec : ∀ y, (cellProfile μ.E).2.zeta (ec y) = mxColV μ s t y) :
    mxValRaised (letterOf fracLetters) μ.period (mxRho μ) (mxColV μ s t) =
      (algebraMap Lambda (FractionRing Lambda)).mapMatrix
        ((jtMatrix (cellProfile μ.E).2 μ.period).submatrix er ec) := by
  ext x y
  simp only [mxValRaised, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.submatrix_apply, jtMatrix, her, hec]
  exact letterOf_frac _

/-- **The block matrix of the actual source is invertible.** -/
theorem mxDetM_ne_zero :
    (mxValMat (letterOf fracLetters) (mxRho μ) (mxColV μ s t)).det ≠ 0 := by
  obtain ⟨er, ec, her, hec⟩ := mxSource_reindex hl hc hph
  have hE : IsConnectedSkew μ.E := hl.1.1
  have hM := mxValMat_eq hl hc hph her hec
  have hdet := det_submatrix_sq (jtMatrix (cellProfile μ.E).2 0) er ec
  rw [Comparison.det_jtMatrix_zero, ← cellSchur_of_isConnectedSkew hE] at hdet
  rw [hM, ← RingHom.map_det]
  intro h0
  have h1 : (algebraMap Lambda (FractionRing Lambda)) (((jtMatrix (cellProfile μ.E).2 0).submatrix er ec).det) = 0 := h0
  have h2 := (IsFractionRing.injective Lambda (FractionRing Lambda)) (h1.trans (map_zero _).symm)
  rw [h2] at hdet
  have := Plan.cellSchur_ne_zero_of_connected hE
  rw [zero_pow (by norm_num)] at hdet
  exact this (pow_eq_zero_iff (by norm_num) |>.mp hdet.symm)

end Source

end SkewRibbonRecognition.Comparison
