-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/TopQuotientEq.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/TopQuotientEq.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/TopQuotientEq.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.CoframeCofactors
import SkewRibbonRecognition.Comparison.LandingStageC5Complete

/-!
# The two top quotients of a profile agree

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Endpoint scalars and ordinary
reflection" (`app:endpoints`, `ph:endpoint-splice`): "the genuine source top coefficients
`[H G_J]_N = [H C_J]_N` agree" (both equal `s_J / κ_J`).

The half-turn preserves the Jacobi--Trudi determinant and the proper corner, and
`s = κ · [H G]_N` for each of a diagram and its half-turn, so with `κ ≠ 0` the two top quotients
agree.

* `top_right_eq_left`: `[z^N] H G = [z^N] H C` for every profile, `N = ξ₀`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open PowerSeries SkewGluing SkewRibbonRecognition.Comparison SkewRibbonRecognition.Endpoints
  SkewCoframeRigidity SkewCoframeRigidity.Coframe

set_option maxHeartbeats 800000 in
theorem top_right_eq_left {n : ℕ} (P : Profile n) :
    coeff (P.xi 0).toNat (seriesOf fracLetters *
        (rightCoframe fracLetters P : PowerSeries (FractionRing Lambda))) =
      coeff (P.xi 0).toNat (seriesOf fracLetters *
        (leftCoframe fracLetters P : PowerSeries (FractionRing Lambda))) := by
  set D := betaDiagramOf P with hD
  have hdet : (properMatrixOf fracLetters D).det ≠ 0 := by
    rw [hD, properMatrix_frac_eq]
    have h1 := SkewGluing.det_jtMatrix_ne_zero (properRows_strictAnti P)
      (properCols_strictAnti P) (fun i => P.zeta_le_xi_succ i)
    have h2 : (jtF (properRows P) (properCols P)).det = algebraMap Lambda (FractionRing Lambda)
        (SkewGluing.jtMatrix (properRows P) (properCols P)).det := (RingHom.map_det _ _).symm
    rw [h2]
    exact (map_ne_zero_iff _ (IsFractionRing.injective Lambda _)).mpr h1
  have hrot : betaDiagramOf P.rotate = D.rotation := betaDiagramOf_rotate P
  have hdet' : (properMatrixOf fracLetters D.rotation).det ≠ 0 := by
    rw [← hrot, properDet_rotate]; exact hdet
  have s1 := schurOf_eq_cornerOf_mul_topQuotientOf fracLetters D hdet
  have s2 := schurOf_eq_cornerOf_mul_topQuotientOf fracLetters D.rotation hdet'
  rw [schurOf_rotation, cornerOf_rotation] at s2
  have hc : cornerOf fracLetters D ≠ 0 := by
    unfold cornerOf
    exact mul_ne_zero (pow_ne_zero _ (by simp)) hdet
  have heq : topQuotientOf fracLetters D = topQuotientOf fracLetters D.rotation :=
    mul_left_cancel₀ hc (s1.symm.trans s2)
  have hsp : Coframe.span D = (P.xi 0).toNat := by
    have h1 := span_betaDiagramOf P
    rw [← hD] at h1
    have := P.xi_pos 0
    omega
  have hsp' : Coframe.span D.rotation = (P.xi 0).toNat := by
    rw [← hrot]
    have h1 := span_betaDiagramOf P.rotate
    have := P.xi_pos 0
    have h0 : P.rotate.xi 0 = P.xi 0 := by rw [Profile.xi_rotate]; simp [Profile.zeta_last]
    omega
  unfold topQuotientOf at heq
  rw [hsp, hsp'] at heq
  have e1 : rightCoframe fracLetters P = coframeOf fracLetters D := rfl
  have e2 : leftCoframe fracLetters P = coframeOf fracLetters D.rotation := by
    unfold Comparison.leftCoframe; rw [hrot]
  rw [e1, e2]
  exact heq

end SkewRibbonRecognition
