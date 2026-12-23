-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActivationProofs9Trace.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActivationProofs9Trace.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActivationProofs9Trace.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ActivationProofs9Source
import SkewRibbonRecognition.Completion.ActivationProofs6Vals

/-!
# The sorting sign of the block matrix, common to its determinant and its raised trace

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-compound` (`app:physical`).
Reindexing the rows and columns of `A` and `K` by two equivalences `er`, `ec` multiplies both
`det A` and `tr (adj A · K)` by the same sign `ε = det (1.submatrix id (ec ∘ er⁻¹))`, `ε² = 1`
(`det_trace_submatrix`).  On the actual mixed source this expresses the determinant `det M` and the
raised trace `tr (adj M · K)` of the block matrix through `s_J` and `T_Q(J)` with one common sign
(`mxSource_det_trace`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix

section Generic

variable {R : Type*} [CommRing R] {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n]

/-- **One sorting sign for the determinant and the raised trace.** -/
theorem det_trace_submatrix (A K : Matrix n n R) (er ec : m ≃ n) :
    ∃ ε : R, ε ^ 2 = 1 ∧ (A.submatrix er ec).det = ε * A.det ∧
      trace (adjugate (A.submatrix er ec) * K.submatrix er ec) =
        ε * trace (adjugate A * K) := by
  refine ⟨((1 : Matrix m m R).submatrix id (ec.trans er.symm)).det, det_permMat_sq _, ?_,
    trace_adjugate_submatrix A K er ec⟩
  set σ : m ≃ m := ec.trans er.symm with hσ
  have hM : A.submatrix er ec = (A.submatrix er er) * (1 : Matrix m m R).submatrix id σ := by
    ext x y
    simp [Matrix.mul_apply, Matrix.one_apply, hσ]
  rw [hM, det_mul, det_submatrix_equiv_self, mul_comm]

end Generic

namespace Comparison

open SkewGluing SkewCoframeRigidity.Coframe Endpoints

variable {μ : MarkedInner} {s t : ℤ}

/-- **The determinant and the raised trace of the block matrix of the actual source.**  Over the
fraction field of `Λ`, with `ε² = 1`: `det M = ε s_J` and `tr (adj M · K) = ε T_Q(J)`, `Q` the
period. -/
theorem mxSource_det_trace (hl : μ.IsLegal) (hc : μ.case = .d) (hph : μ.HasPhases s t) :
    ∃ ε : FractionRing Lambda, ε ^ 2 = 1 ∧
      (mxValMat (letterOf fracLetters) (mxRho μ) (mxColV μ s t)).det =
        ε * algebraMap Lambda (FractionRing Lambda) (cellSchur μ.E) ∧
      trace (adjugate (mxValMat (letterOf fracLetters) (mxRho μ) (mxColV μ s t)) *
          mxValRaised (letterOf fracLetters) μ.period (mxRho μ) (mxColV μ s t)) =
        ε * algebraMap Lambda (FractionRing Lambda) (diagramRaisedTrace μ.E μ.period) := by
  obtain ⟨er, ec, her, hec⟩ := mxSource_reindex hl hc hph
  have hE : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨ε, hε, hd, ht⟩ := det_trace_submatrix (jtMatrix (cellProfile μ.E).2 0)
    (jtMatrix (cellProfile μ.E).2 μ.period) er ec
  refine ⟨algebraMap Lambda (FractionRing Lambda) ε, ?_, ?_, ?_⟩
  · rw [← map_pow, hε, map_one]
  · rw [mxValMat_eq hl hc hph her hec, ← RingHom.map_det, hd, Comparison.det_jtMatrix_zero,
      ← cellSchur_of_isConnectedSkew hE, map_mul]
  · set φ := algebraMap Lambda (FractionRing Lambda) with hφ
    rw [mxValMat_eq hl hc hph her hec, mxValRaised_eq hl hc hph her hec,
      ← RingHom.map_adjugate, ← map_mul, show (φ.mapMatrix (adjugate
        ((jtMatrix (cellProfile μ.E).2 0).submatrix er ec) *
        (jtMatrix (cellProfile μ.E).2 μ.period).submatrix er ec)) =
        (adjugate ((jtMatrix (cellProfile μ.E).2 0).submatrix er ec) *
        (jtMatrix (cellProfile μ.E).2 μ.period).submatrix er ec).map φ from rfl,
      ← AddMonoidHom.map_trace, ht, map_mul]
    rfl

end Comparison

end SkewRibbonRecognition
