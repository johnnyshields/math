-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/Normalization.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/Normalization.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/Normalization.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.SplicePrimality

/-!
# The normalization of a Schur function

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Endpoint scalars and ordinary
reflection" (`app:endpoints`, `ph:endpoint-splice`).

The lowest square-weight part of the Jacobi-Trudi determinant of a beta diagram is the diagonal
product `∏ h_{X_i - Y_i}`, with coefficient one.  Two associated Schur functions of beta diagrams
therefore differ by the constant `1`: evaluating the initial forms at `h_k = 1` fixes the constant.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewGluing SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewRibbonRecognition.Comparison

theorem schurOf_eq_det_betaBoard {n : ℕ} (D : BetaDiagram n) :
    schurOf lambdaLetters D = (betaBoard D.row D.col).det := by
  rw [schurOf]
  congr 1
  rw [fullMatrix_lambda]
  ext i j
  simp [betaBoard, complete_eq_hh]

/-- The lowest square-weight part of a Schur function is the diagonal product. -/
theorem initialForm_schurOf {n : ℕ} (D : BetaDiagram n) :
    Base.initialForm Base.squareWeight.generatorWeight (schurOf lambdaLetters D) =
      ∏ i, complete (D.row i - D.col i) := by
  rw [schurOf_eq_det_betaBoard]
  exact betaBoard_square_initialForm _ _ D.row_strictAnti D.col_strictAnti
    (fun i => by have := D.row_nonempty i; omega)

/-- Evaluating every letter at one sends the diagonal product to one. -/
theorem eval_diag_prod {n : ℕ} (D : BetaDiagram n) :
    MvPolynomial.aeval (fun _ : ℕ+ => (1 : ℚ)) (∏ i, complete (D.row i - D.col i) : Lambda) = 1 := by
  rw [map_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  have h := D.row_nonempty i
  rw [complete_eq_hh]
  unfold hh hPos
  split_ifs with h1 h2
  · omega
  · exact MvPolynomial.aeval_X _ _
  · simp

/-- **Associated Schur functions of beta diagrams are equal.** -/
theorem eq_of_associated_schurOf {m n : ℕ} (X : BetaDiagram m) (Y : BetaDiagram n)
    (h : Associated (schurOf lambdaLetters X) (schurOf lambdaLetters Y)) :
    schurOf lambdaLetters X = schurOf lambdaLetters Y := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨r, hr, hur⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  have hX := schurOf_lambda_ne_zero X
  have hY := schurOf_lambda_ne_zero Y
  have hr0 : r ≠ 0 := hr.ne_zero
  have hC : (MvPolynomial.C r : Lambda) ≠ 0 := by simpa using hr0
  have hCh : MvPolynomial.IsWeightedHomogeneous Base.squareWeight.generatorWeight
      (MvPolynomial.C r : Lambda) 0 := MvPolynomial.isWeightedHomogeneous_C _ _
  have hu' : schurOf lambdaLetters X * MvPolynomial.C r = schurOf lambdaLetters Y := by
    rw [← hu, hur]
  have hinit := congrArg (Base.initialForm Base.squareWeight.generatorWeight) hu'
  rw [Base.initialForm_mul hX hC, Base.initialForm_eq_of_homogeneous hC hCh,
    initialForm_schurOf, initialForm_schurOf] at hinit
  have := congrArg (MvPolynomial.aeval (fun _ : ℕ+ => (1 : ℚ))) hinit
  rw [map_mul, eval_diag_prod, eval_diag_prod] at this
  have hr1 : r = 1 := by simpa using this
  rw [← hu', hr1]
  simp

end SkewRibbonRecognition.Endpoints
