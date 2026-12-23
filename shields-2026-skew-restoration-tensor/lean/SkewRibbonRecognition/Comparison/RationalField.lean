-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/RationalField.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/RationalField.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/RationalField.lean (dependency closure of the cell admission)
import Mathlib.Algebra.MvPolynomial.PDeriv
import SkewRibbonRecognition.Comparison.FractionDerivation

/-!
# The rational coordinate field of a chart

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:source-chart`, `ph:finite-block`): the full rational
coordinate field of a chart is the fraction field of the polynomial ring on its independent
coordinates (returned coefficients, outside coordinates, neutral fine coordinates), and the
derivative `∂_x` in an outside coordinate is the quotient-rule extension of the polynomial
partial derivative.

`CoordField ι` is the fraction field of `ℚ[x_i : i ∈ ι]`, `coordElt i` the coordinate `x_i`, and
`partialField i` the derivation `∂/∂x_i` of the field.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open MvPolynomial

variable (ι : Type*)

/-- The rational coordinate field on the independent coordinates `ι`. -/
abbrev CoordField : Type _ := FractionRing (MvPolynomial ι ℚ)

variable {ι}

/-- The coordinate `x_i` as an element of the rational coordinate field. -/
noncomputable def coordElt (i : ι) : CoordField ι :=
  algebraMap (MvPolynomial ι ℚ) (CoordField ι) (X i)

/-- The partial derivation `∂/∂x_i` of the rational coordinate field. -/
noncomputable def partialField (i : ι) : Derivation ℚ (CoordField ι) (CoordField ι) :=
  fracDer (MvPolynomial.pderiv i)

theorem partialField_algebraMap (i : ι) (p : MvPolynomial ι ℚ) :
    partialField i (algebraMap (MvPolynomial ι ℚ) (CoordField ι) p)
      = algebraMap (MvPolynomial ι ℚ) (CoordField ι) (MvPolynomial.pderiv i p) :=
  fracDer_algebraMap _ p

theorem partialField_coordElt [DecidableEq ι] (i j : ι) :
    partialField i (coordElt j) = if i = j then 1 else 0 := by
  unfold coordElt
  rw [partialField_algebraMap, MvPolynomial.pderiv_X, Pi.single_apply]
  by_cases h : j = i
  · subst h; simp
  · simp [h, Ne.symm h]

end SkewRibbonRecognition.Comparison
