-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionJetTop.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionJetTop.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionJetTop.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionCoarseJet
import SkewRibbonRecognition.Completion.SourceReductionBudgetSubst

/-!
# The leading form of the derivative of a coarse-times-kernel product

`shields-2026-skew-ribbon-recognition.tex`, proof of `rt:principal-star` ("All four channels and
the tail observation"): "To reach total weight `D`, a pair needs positive kernel weight".  For a
coarse factor `c` that is a jet of weight `a` and loss `δ`, and a kernel entry `κ` of weight `b`
whose derivative has weight `b'` strictly above `b - δ`, the leading form at weight `a + b'` of
`∂(c κ)` is the product of the leading form of `c` at `a` and that of `∂κ` at `b'`
(`ztop_dh_mul_jet`).  A coarse factor of too small a weight contributes nothing
(`ztop_dh_mul_jet_zero`), and the whole sum over pairs is read off termwise
(`ztop_dh_sum_jet`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp Finset SkewGluing SkewRibbonRecognition.Comparison

section jetTop

variable {w : ℕ+ → ℕ} {D : Derivation ℚ Lambda Lambda} {a b b' δ : ℤ} {c κ : Lambda}

/-- **The product rule for leading forms.** -/
theorem ztop_dh_mul_jet (hc : Jet w D a δ c) (hκ : ZDeg w b κ) (hκ' : ZDeg w b' (D κ))
    (hlt : b - δ < b') :
    ztop w (a + b') (D (c * κ)) = ztop w a c * ztop w b' (D κ) := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, ztop_add, ztop_mul hc.1 hκ']
  have h2 : ZDeg w (b + (a - δ)) (κ * D c) := by
    have := hκ.mul hc.2
    rwa [show b + (a - δ) = b + (a - δ) from rfl] at this
  rw [ztop_eq_zero_of_zdeg_lt h2 (by omega), add_zero]

/-- The derivative of a coarse-times-kernel product has weight at most `a + b'`. -/
theorem zdeg_dh_mul_jet (hc : Jet w D a δ c) (hκ : ZDeg w b κ) (hκ' : ZDeg w b' (D κ))
    (hlt : b - δ ≤ b') : ZDeg w (a + b') (D (c * κ)) := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have h1 := hc.1.mul hκ'
  have h2 : ZDeg w (b + (a - δ)) (κ * D c) := hκ.mul hc.2
  exact h1.add (h2.mono (by omega))

/-- **A pair of too small a weight contributes nothing.** -/
theorem ztop_dh_mul_jet_zero (hc : Jet w D a δ c) (hκ : ZDeg w b κ) (hκ' : ZDeg w b' (D κ))
    (hlt : b - δ < b') {K : ℤ} (hK : a + b' < K) : ztop w K (D (c * κ)) = 0 := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, ztop_add]
  have h1 := hc.1.mul hκ'
  have h2 : ZDeg w (b + (a - δ)) (κ * D c) := hκ.mul hc.2
  rw [ztop_eq_zero_of_zdeg_lt h1 hK, ztop_eq_zero_of_zdeg_lt h2 (by omega), add_zero]

/-- **The sum over pairs, termwise.**  If every term obeys the product rule at the weight
`K = a i + b' i`, then the leading form of the derivative of the sum is the sum of the products. -/
theorem ztop_dh_sum_jet {ι : Type*} (s : Finset ι) (c κ : ι → Lambda) (a b b' : ι → ℤ) (δ K : ℤ)
    (hc : ∀ i ∈ s, Jet w D (a i) δ (c i)) (hκ : ∀ i ∈ s, ZDeg w (b i) (κ i))
    (hκ' : ∀ i ∈ s, ZDeg w (b' i) (D (κ i))) (hlt : ∀ i ∈ s, b i - δ < b' i)
    (hK : ∀ i ∈ s, a i + b' i ≤ K) :
    ztop w K (D (∑ i ∈ s, c i * κ i)) =
      ∑ i ∈ s, if a i + b' i = K then ztop w (a i) (c i) * ztop w (b' i) (D (κ i)) else 0 := by
  rw [map_sum, ztop_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  by_cases h : a i + b' i = K
  · rw [if_pos h, ← h]; exact ztop_dh_mul_jet (hc i hi) (hκ i hi) (hκ' i hi) (hlt i hi)
  · rw [if_neg h]
    exact ztop_dh_mul_jet_zero (hc i hi) (hκ i hi) (hκ' i hi) (hlt i hi)
      (lt_of_le_of_ne (hK i hi) h)

end jetTop

end SkewRibbonRecognition
