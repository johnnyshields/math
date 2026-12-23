-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedKeyedBridge.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedKeyedBridge.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedKeyedBridge.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedLetterEval
import SkewRibbonRecognition.Comparison.SplAdjDiff

/-!
# The keyed array entries at the boundary flags are `rowEntry` and `colEntry`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers`: `L_D = ΔA(D, 0)` and
`R_D^{bd} = ΔA(M, M - D)` are the boundary adjugate entries of the evaluated coherent matrix.

* `evalOne_absAdj_row`, `evalOne_absAdj_col`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe SkewCoframeRigidity.FixedCap Matrix

variable {L : LandingData}

theorem evalOne_absAdj_row (s : ℕ) {n : ℕ} (P : Profile n) (D : ℤ) (hD : D < P.xi 0) :
    evalOne (landingEvMix L s) (absAdj P D (P.zeta (Fin.last n)))
      = rowEntry P (hMix L s) D := by
  classical
  unfold absAdj rowEntry
  by_cases hx : ∃ i, P.xi i = D
  · have hi0 : hx.choose ≠ 0 := fun h0 => by
      have := hx.choose_spec; rw [h0] at this; omega
    obtain ⟨i', hi'⟩ := Fin.exists_succ_eq.mpr hi0
    have hx' : ∃ i : Fin n, P.xi i.succ = D := ⟨i', by rw [hi']; exact hx.choose_spec⟩
    have hy : ∃ l, P.zeta l = P.zeta (Fin.last n) := ⟨_, rfl⟩
    rw [dif_pos hx, dif_pos hy, dif_pos hx']
    have e1 : hy.choose = Fin.last n := P.zeta_strictAnti.injective hy.choose_spec
    have e2 : hx'.choose.succ = hx.choose := by
      apply P.xi_strictAnti.injective
      rw [hx'.choose_spec]; exact hx.choose_spec.symm
    rw [e1, e2, evalOne_adjugate_coherent]
  · have hx' : ¬ ∃ i : Fin n, P.xi i.succ = D := fun ⟨i, hi⟩ => hx ⟨_, hi⟩
    rw [dif_neg hx, dif_neg hx']
    simp

theorem evalOne_absAdj_col (s : ℕ) {n : ℕ} (P : Profile n) (E : ℤ) (hE : E ≠ P.zeta (Fin.last n)) :
    evalOne (landingEvMix L s) (absAdj P (P.xi 0) E) = colEntry P (hMix L s) E := by
  classical
  unfold absAdj colEntry
  have hx : ∃ i, P.xi i = P.xi 0 := ⟨0, rfl⟩
  by_cases hy : ∃ j : Fin n, P.zeta j.castSucc = E
  · have hy' : ∃ l, P.zeta l = E := ⟨_, hy.choose_spec⟩
    rw [dif_pos hx, dif_pos hy', dif_pos hy]
    have e1 : hx.choose = 0 := P.xi_strictAnti.injective hx.choose_spec
    have e2 : hy'.choose = hy.choose.castSucc := by
      apply P.zeta_strictAnti.injective
      rw [hy'.choose_spec]; exact hy.choose_spec.symm
    rw [e1, e2, evalOne_adjugate_coherent]
  · have hy' : ¬ ∃ l, P.zeta l = E := by
      rintro ⟨l, hl⟩
      by_cases hll : l = Fin.last n
      · exact hE (by rw [← hl, hll])
      · obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hll
        exact hy ⟨j, by rw [hj]; exact hl⟩
    rw [dif_pos hx, dif_neg hy', dif_neg hy]
    simp


theorem evalOne_absAdj_zero_row (s : ℕ) {n : ℕ} (P : Profile n) (D : ℤ) (hD : D < P.xi 0) :
    evalOne (landingEvMix L s) (absAdj P D 0) = rowEntry P (hMix L s) D := by
  have := evalOne_absAdj_row (L := L) s P D hD
  rwa [P.zeta_last] at this

theorem evalOne_absAdj_col_pos (s : ℕ) {n : ℕ} (P : Profile n) (E : ℤ) (hE : 0 < E) :
    evalOne (landingEvMix L s) (absAdj P (P.xi 0) E) = colEntry P (hMix L s) E :=
  evalOne_absAdj_col s P E (by rw [P.zeta_last]; omega)

/-- **The boundary entries of the keyed array are `κ` times the coframe differences.** -/
theorem keyedBoundary_diff (s : ℕ) {n : ℕ} {P P' : Profile n} (hs : P.schur = P'.schur)
    (hT : IsUnit (properMatrixOf (hMix L s) (betaDiagramOf P)).det)
    (hT' : IsUnit (properMatrixOf (hMix L s) (betaDiagramOf P')).det)
    (hdet : (fullMatrixOf (hMix L s) (betaDiagramOf P)).det = 0) (hM : P.xi 0 = P'.xi 0)
    {D : ℤ} (hD0 : 0 < D) (hDM : D < P.xi 0) :
    (evalOne (landingEvMix L s) (absAdj P D 0) - evalOne (landingEvMix L s) (absAdj P' D 0)
      = cornerOf (hMix L s) (betaDiagramOf P) *
        ((leftCoframeOf (hMix L s) (betaDiagramOf P)).coeff (P.xi 0 - D).toNat -
          (leftCoframeOf (hMix L s) (betaDiagramOf P')).coeff (P.xi 0 - D).toNat)) ∧
    (evalOne (landingEvMix L s) (absAdj P (P.xi 0) D)
        - evalOne (landingEvMix L s) (absAdj P' (P'.xi 0) D)
      = cornerOf (hMix L s) (betaDiagramOf P) *
        ((coframeOf (hMix L s) (betaDiagramOf P)).coeff D.toNat -
          (coframeOf (hMix L s) (betaDiagramOf P')).coeff D.toNat)) := by
  refine ⟨?_, ?_⟩
  · rw [evalOne_absAdj_zero_row s P D hDM, evalOne_absAdj_zero_row s P' D (hM ▸ hDM)]
    exact rowEntry_diff hs _ hT hT' hdet hM hD0 hDM
  · rw [evalOne_absAdj_col_pos s P D hD0, evalOne_absAdj_col_pos s P' D hD0]
    exact colEntry_diff hs _ hT hT' hdet hD0

end SkewRibbonRecognition.Comparison
