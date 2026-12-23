-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SubstitutionChain.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SubstitutionChain.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SubstitutionChain.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.ChainRule
import SkewRibbonRecognition.Comparison.WholeSubstitution

/-!
# The chain rule through the whole substitution

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:finite-block`, `ph:stationary-packet`).

For the substitution `x_i ↦ f_i` extended to the rational coordinate field by `wholeSubst`, and a
`ℚ`-derivation `D` of the target, `derivation_wholeSubst` says
`D (x(f)) = ∑_i (∂_i x)(f) · D f_i` for every rational function `x`: the derivative of the whole
substituted solve moves every dependent coordinate and every inverse entry.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open MvPolynomial

variable {ι T : Type*} [Fintype ι] [CommRing T] [Algebra ℚ T]

/-- **The chain rule through the whole substitution.** -/
theorem derivation_wholeSubst (f : ι → T)
    (hf : ∀ s ∈ nonZeroDivisors (MvPolynomial ι ℚ), IsUnit (aeval f s)) (D : Derivation ℚ T T)
    (x : CoordField ι) :
    D (wholeSubst (aeval f) hf x)
      = ∑ i, wholeSubst (aeval f) hf (partialField i x) * D (f i) := by
  classical
  set w := wholeSubst (aeval f) hf with hw
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial ι ℚ) x
  set ι' := algebraMap (MvPolynomial ι ℚ) (CoordField ι) with hι
  set x := ι' a / ι' b with hx
  have hbne : ι' b ≠ 0 := by
    have : b ≠ 0 := nonZeroDivisors.ne_zero hb
    exact (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial ι ℚ) (CoordField ι))).mpr this
  have hxb : x * ι' b = ι' a := by rw [hx]; field_simp
  have hpoly : ∀ p : MvPolynomial ι ℚ, D (w (ι' p)) = ∑ i, w (partialField i (ι' p)) * D (f i) := by
    intro p
    rw [hw, wholeSubst_algebraMap, derivation_aeval]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [partialField_algebraMap, wholeSubst_algebraMap]
  have hu : IsUnit (w (ι' b)) := by
    rw [hw, wholeSubst_algebraMap]; exact hf _ hb
  have h1 : D (w (ι' a)) = ∑ i, w (partialField i (ι' a)) * D (f i) := hpoly a
  have h2 : D (w (ι' b)) = ∑ i, w (partialField i (ι' b)) * D (f i) := hpoly b
  have h3 : ∀ i, partialField i (ι' a)
      = x * partialField i (ι' b) + ι' b * partialField i x := by
    intro i
    have := congrArg (partialField i) hxb
    rw [Derivation.leibniz] at this
    simp only [smul_eq_mul] at this
    linear_combination (-1 : CoordField ι) * this
  have key : w (ι' b) * (D (w x) - ∑ i, w (partialField i x) * D (f i)) = 0 := by
    have e1 : D (w (ι' a)) = D (w x * w (ι' b)) := by rw [← hxb, map_mul]
    rw [Derivation.leibniz] at e1
    simp only [smul_eq_mul] at e1
    have e2 : ∑ i, w (partialField i (ι' a)) * D (f i)
        = w x * D (w (ι' b)) + w (ι' b) * ∑ i, w (partialField i x) * D (f i) := by
      rw [h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h3, map_add, map_mul, map_mul]; ring
    rw [h1] at e1
    linear_combination (-1 : T) * e1 + e2
  obtain ⟨u, hu'⟩ := hu
  have := congrArg (fun y => (↑u⁻¹ : T) * y) key
  simp only [mul_zero] at this
  rw [← hu', ← mul_assoc] at this
  exact sub_eq_zero.mp (by simpa using this)

end SkewRibbonRecognition.Comparison
