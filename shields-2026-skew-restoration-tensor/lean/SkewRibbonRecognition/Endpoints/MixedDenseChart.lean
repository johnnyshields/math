-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/MixedDenseChart.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/MixedDenseChart.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/MixedDenseChart.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.DenseChartZ

/-!
# The dense chart of the mixed two-copy comparison

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:two-copy-equation`: at a case-(d) finer
the returned terms sit in the denominator, and the actual dense chart is
`P_full = P' + ∑_i α_{P_i} z^{r+i}`, `G_full = G' - R₁ z^{r+s} - R₂ z^{2r+s} + ∑_ℓ α_{G_ℓ} z^{r+ℓ}`.
Its native substitution is `ϑ ↦ ϑ + R₁ u + R₂ u²`, `x ↦ x + u α`.

* `denseGd`: the dense denominator with the two returned terms; `denseGd_eq` reduces it to
  `denseG` with the returned terms absorbed in `G'`, so every generic lemma of `DenseChartZ`
  applies.
* `denseP_zero`: the dense numerator of the mixed chart is `denseP` with no returned terms.
* `coeff_denseGd`: the coefficients of `G_full`.
* `dense_row_equation_d`: the row equations of the mixed dense chart.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open Polynomial

section MixedDense

variable {K : Type*} [Field K] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The dense denominator of the mixed chart, with the returned terms
`-R₁ z^{r+s} - R₂ z^{2r+s}`. -/
noncomputable def denseGd (G' : K[X]) (r s : ℕ) (R₁ R₂ : K) (pG : κ → ℕ) (αG : κ → K) : K[X] :=
  G' - C R₁ * X ^ (r + s) - C R₂ * X ^ (2 * r + s) + ∑ j, C (αG j) * X ^ (r + pG j)

theorem denseGd_eq (G' : K[X]) (r s : ℕ) (R₁ R₂ : K) (pG : κ → ℕ) (αG : κ → K) :
    denseGd G' r s R₁ R₂ pG αG =
      denseG (G' - C R₁ * X ^ (r + s) - C R₂ * X ^ (2 * r + s)) r pG αG := by
  unfold denseGd denseG; ring

/-- The numerator of the mixed dense chart is the dense numerator without returned terms. -/
theorem denseP_zero (P' : K[X]) (r s : ℕ) (pP : ι → ℕ) (αP : ι → K) :
    denseP P' r s 0 0 pP αP = P' + ∑ i, C (αP i) * X ^ (r + pP i) := by
  unfold denseP; simp

theorem coeff_denseGd (G' : K[X]) (r s : ℕ) (R₁ R₂ : K) (pG : κ → ℕ) (αG : κ → K) (k : ℕ) :
    (denseGd G' r s R₁ R₂ pG αG).coeff k =
      G'.coeff k - (if k = r + s then R₁ else 0) - (if k = 2 * r + s then R₂ else 0) +
        ∑ j, if k = r + pG j then αG j else 0 := by
  unfold denseGd
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, finset_sum_coeff, mul_ite, mul_one, mul_zero]

/-- **The row equations of the mixed dense chart**: `∑_y [z^y] G_full · h_{k-y} = [z^k] P_full`. -/
theorem dense_row_equation_d (P G' : K[X]) (r s : ℕ) (R₁ R₂ : K) (pG : κ → ℕ) (αG : κ → K)
    (hG : (denseGd G' r s R₁ R₂ pG αG).coeff 0 ≠ 0) (k : ℕ) :
    ∑ y ∈ Finset.range (k + 1), (denseGd G' r s R₁ R₂ pG αG).coeff y *
        denseAlphabet P (denseGd G' r s R₁ R₂ pG αG) ((k : ℤ) - y) = P.coeff k :=
  dense_row_equation P _ hG k

end MixedDense

end SkewRibbonRecognition.Endpoints
