-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ChartDenominatorCramer.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ChartDenominatorCramer.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ChartDenominatorCramer.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.LandingSupportGen

/-!
# The chart denominator as a ratio of minors

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:source-chart`, `ph:first-response`): the neutral
denominator `G'` of the ordinary chart, normalized at the returned column `t` (`G'_t = 1`), solves
the system `∑_{y ≠ t} G'_y h_{x - y} + h_{x - t} = 0` at every row `x` of `J` other than `r + s`,
because the numerator has no coordinate there.  When the square matrix `(h_{x - y})`, rows
`X \ {r + s}`, columns `Y \ {t}`, is invertible, Cramer's rule gives
`G'_y = - det(M with column y replaced by column t) / det M`.

* `chartDenominator_cramer`: that formula, for any listings `ξ`, `ζ` of the rows and columns.

This differs from the right coframe of `J` (rows `X \ {N}`, normalized at `0`): the two systems drop
different rows.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix

variable {K : Type*} [Field K] {k : ℕ}

/-- **Cramer's rule for the chart denominator.** -/
theorem chartDenominator_cramer (hk : ℤ → K) (ξ ζ : Fin k → ℤ) (t : ℤ) (g : ℤ → K)
    (hdet : (jtK hk ξ ζ).det ≠ 0)
    (hsys : ∀ i, ∑ j, g (ζ j) * hk (ξ i - ζ j) + hk (ξ i - t) = 0) (j : Fin k) :
    g (ζ j) = -(((jtK hk ξ ζ).updateCol j fun i => hk (ξ i - t)).det) / (jtK hk ξ ζ).det := by
  set M := jtK hk ξ ζ with hM
  set c : Fin k → K := fun i => hk (ξ i - t) with hc
  have hMg : M *ᵥ (fun j => g (ζ j)) = -c := by
    funext i
    have := hsys i
    simp only [Matrix.mulVec, dotProduct, hM, jtK, Matrix.of_apply, Pi.neg_apply, hc]
    rw [show ∑ j, hk (ξ i - ζ j) * g (ζ j) = ∑ j, g (ζ j) * hk (ξ i - ζ j) from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _]
    linear_combination this
  have hcr := Matrix.cramer_eq_adjugate_mulVec M (-c)
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  have hx : (fun j => g (ζ j)) = M.det⁻¹ • (M.adjugate *ᵥ (-c)) := by
    have : M.adjugate *ᵥ (M *ᵥ fun j => g (ζ j)) = M.det • fun j => g (ζ j) := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hMg] at this
    rw [this, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  have := congrFun hx j
  rw [← hcr] at this
  simp only [Pi.smul_apply, smul_eq_mul] at this
  rw [this]
  have hneg : Matrix.cramer M (-c) j = -(Matrix.cramer M c j) := by
    rw [map_neg]; rfl
  rw [hneg, Matrix.cramer_apply]
  field_simp

end SkewRibbonRecognition
