-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingBaselineEval.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingBaselineEval.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingBaselineEval.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.FirstGrade

/-!
# The whole evaluation of the coherent coarse array

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `app:first-responses`, `ph:gradient`:
the whole baseline `ph:ordinary-baseline` evaluates the coherent Jacobi--Trudi matrix of the first
factor at the returned coordinates with the grading variable at `ε = 1`, `R_0 = ρ`, `R_ℓ = x_ℓ`.

`evalOne ev` is that evaluation `ℚ[ρ, x_1, x_2, …][ε] → F`, a ring map determined by an evaluation
`ev` of the coordinate ring.  `evalOne_det_ne_zero` says the evaluated coherent determinant is
nonzero when `ev` is injective.  The coherent matrix is the image of its `ε = 1` specialization
under the scaling `x_ℓ ↦ ε x_ℓ`, which is injective on the image of the determinant, and the
`ε`-graded determinant has a nonzero coefficient (`coeff_det_coherent_q_ne_zero`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing SkewRibbonRecognition.Endpoints Polynomial

/-- The evaluation of the graded coherent ring at `ε = 1` and the coordinates through `ev`. -/
noncomputable def evalOne {F : Type*} [CommRing F] (ev : CoordRing →+* F) : GradedRing →+* F :=
  Polynomial.eval₂RingHom ev 1

@[simp] theorem evalOne_C {F : Type*} [CommRing F] (ev : CoordRing →+* F) (c : CoordRing) :
    evalOne ev (Polynomial.C c) = ev c := by
  simp [evalOne]

@[simp] theorem evalOne_X {F : Type*} [CommRing F] (ev : CoordRing →+* F) :
    evalOne ev (Polynomial.X : GradedRing) = 1 := by
  simp [evalOne]

/-- The coherent letters without the grading variable: `ρ`, and `x_ℓ`. -/
noncomputable def plainLetter (ℓ : ℤ) : CoordRing :=
  if hneg : ℓ < 0 then 0
  else if h : ℓ = 0 then MvPolynomial.X none
  else MvPolynomial.X (some ⟨ℓ.toNat, by omega⟩)

/-- The scaling `x_ℓ ↦ ε x_ℓ`, `ρ ↦ ρ`. -/
noncomputable def scaleEps : CoordRing →+* GradedRing :=
  (MvPolynomial.aeval (R := ℚ) (fun o : Option ℕ+ =>
    match o with
    | none => (Polynomial.C (MvPolynomial.X none) : GradedRing)
    | some ℓ => (Polynomial.X * Polynomial.C (MvPolynomial.X (some ℓ)) : GradedRing))).toRingHom

theorem scaleEps_letter (ℓ : ℤ) : scaleEps (plainLetter ℓ) = coherentLetter ℓ := by
  unfold plainLetter coherentLetter
  split_ifs with h1 h2
  · simp
  · simp [scaleEps]
  · simp [scaleEps]

theorem evalOne_scaleEps {F : Type*} [CommRing F] (ev : CoordRing →+* F) (q : CoordRing) :
    evalOne ev (scaleEps q) = ev q := by
  have : (evalOne ev).comp scaleEps = ev := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun o => ?_)
    · simp [evalOne, scaleEps]
    · rcases o with _ | ℓ <;> simp [evalOne, scaleEps]
  exact congrArg (fun f => f q) this

/-- **The evaluated coherent determinant is nonzero** at `ε = 1` when the coordinate evaluation is
injective. -/
theorem evalOne_det_ne_zero {F : Type*} [CommRing F] (ev : CoordRing →+* F)
    (hev : Function.Injective ev) {n : ℕ} (V : Profile n) :
    evalOne ev (coherentMatrix V).det ≠ 0 := by
  set M₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) CoordRing :=
    Matrix.of fun i j => plainLetter (V.xi i - V.zeta j) with hM₁
  have hmat : coherentMatrix V = M₁.map scaleEps := by
    ext i j
    simp [coherentMatrix, hM₁, scaleEps_letter]
  have hdet : (coherentMatrix V).det = scaleEps M₁.det := by
    rw [hmat, RingHom.map_det]
    rfl
  intro h
  rw [hdet, evalOne_scaleEps] at h
  have h0 : M₁.det = 0 := hev (by rw [h, map_zero])
  have := coeff_det_coherent_q_ne_zero V
  rw [hdet, h0, map_zero] at this
  exact this (by simp)

end SkewRibbonRecognition.Comparison
