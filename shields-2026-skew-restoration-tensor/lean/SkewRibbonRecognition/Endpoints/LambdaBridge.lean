-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/LambdaBridge.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/LambdaBridge.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/LambdaBridge.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.ProfileBridge

/-!
# The letters of `Λ` and the complete generators

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Endpoint scalars and ordinary
reflection" (`app:endpoints`, `ph:endpoint-splice`).

The Jacobi-Trudi letters `h_k` of `Λ = ℚ[h_1, h_2, …]` used for the comparison, and the complete
generators of the beta-diagram library, are the same elements.  Consequently the Schur function and
the signed proper corner of a beta diagram in the letters of `Λ` are its `schur` and
`cornerCoefficient`, so a connected diagram has nonzero corner and nonzero proper determinant.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewGluing SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewRibbonRecognition.Comparison

theorem complete_eq_hh (j : ℤ) : SkewCofactorIndependence.complete j = SkewGluing.hh j := by
  unfold SkewCofactorIndependence.complete SkewGluing.hh SkewGluing.hPos
  by_cases h0 : j = 0
  · subst h0; simp [Base.complete]
  by_cases hn : j < 0
  · simp [hn, Base.complete_of_neg hn]
  · have hp : 0 < j := by omega
    have hn' : 0 < j.toNat := by omega
    simp [hn, hn', h0, hp, Base.complete, integerLift]
    exact MvPolynomial.map_X _ _

theorem letterOf_lambda (j : ℤ) : letterOf lambdaLetters j = SkewCofactorIndependence.complete j := by
  rw [complete_eq_hh]
  unfold letterOf lambdaLetters SkewGluing.hh
  split_ifs <;> rfl

theorem schurOf_lambda {n : ℕ} (D : BetaDiagram n) : schurOf lambdaLetters D = D.schur := by
  unfold schurOf BetaDiagram.schur
  refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
  simp [fullMatrixOf, BetaDiagram.matrix, letterOf_lambda]

theorem cornerOf_lambda {n : ℕ} (D : BetaDiagram (n + 1)) :
    cornerOf lambdaLetters D = D.cornerCoefficient := by
  unfold cornerOf BetaDiagram.cornerCoefficient BetaDiagram.cornerPolynomial BetaDiagram.cornerBoard
  have : properMatrixOf lambdaLetters D = betaBoard (fun i : Fin n => D.row i.succ)
      (fun j : Fin n => D.col j.castSucc) := by
    ext i j
    simp [properMatrixOf, betaBoard, letterOf_lambda]
  rw [this]

theorem cornerOf_lambda_ne_zero {n : ℕ} {D : BetaDiagram (n + 1)} (hD : D.Connected) :
    cornerOf lambdaLetters D ≠ 0 := by
  rw [cornerOf_lambda]
  unfold BetaDiagram.cornerCoefficient
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (D.cornerPolynomial_ne_zero hD)

theorem schurOf_lambda_ne_zero {n : ℕ} (D : BetaDiagram n) : schurOf lambdaLetters D ≠ 0 := by
  rw [schurOf_lambda]; exact D.schur_ne_zero

end SkewRibbonRecognition.Endpoints
