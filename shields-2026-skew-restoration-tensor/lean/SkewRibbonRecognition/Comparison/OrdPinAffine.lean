-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/OrdPinAffine.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/OrdPinAffine.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/OrdPinAffine.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.OrdPinSchur

/-!
# The coefficient of a coordinate in an affine expression

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:finite-block`, `ph:first-response`: the
first response of an ordinary landing is `F_1 = A x + b` with the entries `A` and the intercept `b`
constant in the outside coordinates `x`.  The entry `A_{o k}` is therefore the value of the
derivation in `x_k` on `F_1`, and any two expressions for `F_1` give the same entries.

* `derivation_affine`: a derivation annihilating the coefficients and the intercept and sending
  `x_j` to `δ_{jk}` sends `∑ a_j x_j + b` to `a_k`.
* `fineA_eq_of_affine`: the entry `fineA o k` equals the coefficient `a k` in any affine expression
  of `F_1(o)` in the outside coordinates with outside-constant coefficients.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgOPA {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

/-- **A derivation reads off the coefficient of an affine expression.** -/
theorem derivation_affine {R : Type*} [CommRing R] [Algebra ℚ R] (D : Derivation ℚ R R)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (a x : ι → R) (b : R) (k : ι)
    (ha : ∀ j, D (a j) = 0) (hb : D b = 0) (hx : ∀ j, D (x j) = if j = k then 1 else 0) :
    D (∑ j, a j * x j + b) = a k := by
  rw [map_add, hb, add_zero, map_sum]
  simp only [Derivation.leibniz, smul_eq_mul, ha, hx, mul_zero, zero_add, mul_ite, mul_one]
  simp only [add_zero]
  rw [Finset.sum_ite_eq' Finset.univ k]
  simp

variable {L : LandingData}

/-- **The entry `fineA o k` is the coefficient of `x_k` in any outside-affine expression of
`F_1(o)`** whose coefficients and intercept are constant in the outside coordinates. -/
theorem fineA_eq_of_affine {k : ℕ} {s t : ℕ} {δ : ℤ} (B₀ C₀ : Fin k → ℤ) (o : OutIn L)
    (a : OutIn L → CoordField (FineCoords L)) (b : CoordField (FineCoords L))
    (hF : fineF L t L.μ.period.toNat s δ B₀ C₀ 1 o =
      ∑ j, a j * coordElt (inFine L j) + b)
    (ha : ∀ j j', partialField (inFine L j') (a j) = 0)
    (hb : ∀ j', partialField (inFine L j') b = 0) (j₀ : OutIn L) :
    fineA t L.μ.period.toNat s δ B₀ C₀ o j₀ = a j₀ := by
  unfold fineA
  rw [hF]
  refine derivation_affine (partialField (inFine L j₀)) a (fun j => coordElt (inFine L j)) b j₀
    (fun j => ha j j₀) (hb j₀) (fun j => ?_)
  rw [partialField_coordElt]
  by_cases h : j = j₀
  · subst h; simp
  · have : inFine L j₀ ≠ inFine L j := fun e => h (by
      rcases j with p | g <;> rcases j₀ with p' | g' <;> simp [inFine] at e <;> simp [e])
    simp [this, h]

end SkewRibbonRecognition.Comparison
