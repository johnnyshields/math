/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Cofaces.MixedKeyedBridge
import SkewRibbonRecognition.Cofaces.AdjugateCoeffs
import SkewRibbonRecognition.Children.SplGCEval

/-!
# The top-row corner of the array vanishes

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers`: `ΔA(M, 0) = 0`.  Both
adjugate entries at the top row and last column equal `κ · G₀ · C₀ = κ`, and `κ` agrees on
Schur-equal profiles.

* `hLM_of_coframes`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap Matrix

variable {L : LandingData}

theorem hLM_of_coframes (s : ℕ) {n : ℕ} {P P' : Profile n} (hs : P.schur = P'.schur)
    (hT : IsUnit (properMatrixOf (hMix L s) (betaDiagramOf P)).det)
    (hT' : IsUnit (properMatrixOf (hMix L s) (betaDiagramOf P')).det)
    (hdet : (fullMatrixOf (hMix L s) (betaDiagramOf P)).det = 0)
    (hdet' : (fullMatrixOf (hMix L s) (betaDiagramOf P')).det = 0) (hM : P.xi 0 = P'.xi 0) :
    evalOne (landingEvMix L s) (absAdj P (P.xi 0) 0)
      - evalOne (landingEvMix L s) (absAdj P' (P'.xi 0) 0) = 0 := by
  rw [evalOne_absAdj_hMix, evalOne_absAdj_hMix]
  have e := fun (Q : Profile n) (hQ : IsUnit (properMatrixOf (hMix L s) (betaDiagramOf Q)).det)
      (hd : (fullMatrixOf (hMix L s) (betaDiagramOf Q)).det = 0) =>
    absAdjSpec_eq_coframes Q (hMix L s) hQ hd (Q.xi 0) 0 (by
      have := Q.xi_pos 0; omega) le_rfl le_rfl
  rw [e P hT hdet, e P' hT' hdet']
  simp only [sub_self, Int.toNat_zero, coeff_zero_coframeOf, coeff_zero_leftCoframeOf, mul_one]
  rw [adjugate_last_zero_eq_corner, adjugate_last_zero_eq_corner, corner_eq_of_schur_eq hs]
  ring

/-- **`ΔA(M, 0) = 0` with no neutrality hypothesis.**  The adjugate at the top row and last column
deletes the corner `H_M`, so it is the corner `κ` at every letter assignment, and `κ` agrees on
Schur-equal profiles. -/
theorem hLM_of_corner (s : ℕ) {n : ℕ} {P P' : Profile n} (hs : P.schur = P'.schur) :
    evalOne (landingEvMix L s) (absAdj P (P.xi 0) 0)
      - evalOne (landingEvMix L s) (absAdj P' (P'.xi 0) 0) = 0 := by
  classical
  have e : ∀ Q : Profile n, evalOne (landingEvMix L s) (absAdj Q (Q.xi 0) 0)
      = cornerOf (hMix L s) (betaDiagramOf Q) := by
    intro Q
    rw [evalOne_absAdj_hMix, ← adjugate_last_zero_eq_corner]
    unfold absAdjSpec
    have hx : ∃ i, Q.xi i = Q.xi 0 := ⟨0, rfl⟩
    have hy : ∃ l, Q.zeta l = 0 := ⟨Fin.last n, Q.zeta_last⟩
    rw [dif_pos hx, dif_pos hy]
    have e1 : hx.choose = 0 := Q.xi_strictAnti.injective hx.choose_spec
    have e2 : hy.choose = Fin.last n := Q.zeta_strictAnti.injective (hy.choose_spec.trans
      Q.zeta_last.symm)
    rw [e1, e2]
  rw [e, e, corner_eq_of_schur_eq hs, sub_self]

end SkewRibbonRecognition.Comparison
