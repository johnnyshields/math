/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Comparison.RationalField

/-!
# A nonvanishing evaluation point shows an element of the coordinate field is nonzero

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:transpose`: an element
`p / q` of the coordinate field, `p, q` polynomials in the chart coordinates, is nonzero as soon as
`p` is nonzero at some point of a field `K` (the denominator need not be evaluated).

* `nonvanishing_of_evaluation`, `coordElt_div_ne_zero`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open MvPolynomial

variable {ι K : Type*} [Field K] [Algebra ℚ K]

theorem nonvanishing_of_evaluation (c : ι → K) (p : MvPolynomial ι ℚ)
    (hp : aeval c p ≠ 0) : algebraMap (MvPolynomial ι ℚ) (CoordField ι) p ≠ 0 := by
  intro h
  have h0 : p = 0 := (map_eq_zero_iff _ (IsFractionRing.injective _ _)).1 h
  exact hp (by rw [h0, map_zero])

theorem div_ne_zero_of_evaluation (c : ι → K) (p q : MvPolynomial ι ℚ) (hq : q ≠ 0)
    (hp : aeval c p ≠ 0) :
    algebraMap (MvPolynomial ι ℚ) (CoordField ι) p /
      algebraMap (MvPolynomial ι ℚ) (CoordField ι) q ≠ 0 := by
  refine div_ne_zero (nonvanishing_of_evaluation c p hp) ?_
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hq

end SkewRibbonRecognition.Comparison
