-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/ChainRule.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/ChainRule.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/ChainRule.lean (dependency closure of the cell admission)
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Derivation.Basic

/-!
# The chain rule for a substituted polynomial

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:finite-block`, `ph:stationary-packet`): the derivative
of a whole substituted solve is computed through the substituted coordinates, including the
clock, so that `D (p(f)) = ∑_i (∂_i p)(f) · D f_i`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open MvPolynomial

variable {ι A : Type*} [Fintype ι] [CommRing A] [Algebra ℚ A]

/-- **Chain rule.**  For a `ℚ`-derivation `D` of `A` and a substitution `x_i ↦ f_i`,
`D (p(f)) = ∑_i (∂_i p)(f) · D f_i`. -/
theorem derivation_aeval (D : Derivation ℚ A A) (f : ι → A) (p : MvPolynomial ι ℚ) :
    D (aeval f p) = ∑ i, aeval f (pderiv i p) * D (f i) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, Derivation.map_algebraMap]
    simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p j hp =>
    classical
    have h1 : ∀ i, aeval f (pderiv i (p * X j)) * D (f i)
        = aeval f p * (if i = j then D (f i) else 0)
          + f j * (aeval f (pderiv i p) * D (f i)) := by
      intro i
      rw [pderiv_mul, pderiv_X]
      simp only [map_add, map_mul, aeval_X, Pi.single_apply]
      by_cases h : j = i
      · subst h; simp; ring
      · simp [h, Ne.symm h]; ring
    rw [map_mul, aeval_X, Derivation.leibniz, hp]
    simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [smul_eq_mul, Finset.mul_sum]
    have h2 : (∑ i, aeval f p * (if i = j then D (f i) else 0)) = aeval f p * D (f j) := by
      rw [← Finset.mul_sum]; simp
    rw [h2]

end SkewRibbonRecognition.Comparison
