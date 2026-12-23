-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/DenseChartZ.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/DenseChartZ.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/DenseChartZ.lean (dependency closure of the cell admission)
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Polynomial.Eval.Defs
import SkewRibbonRecognition.Endpoints.CoframeOfNull

/-!
# The dense chart of the amplified comparison

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`: "The dense full
chart is `P_full = P' + R₁ z^{r+s} + R₂ z^{2r+s} + ∑_i α_{P_i} z^{r+i}`,
`G_full = G' + ∑_j α_{G_j} z^{r+j}`.  The actual `D₂` solve recovers every source coefficient."

* `denseP`, `denseG`: the two polynomials over any commutative ring, with the numerator waves
  `αP : ι → R` at the positions `r + pP i` and the denominator waves `αG : κ → R` at `r + pG j`.
* `denseAlphabet`: the letters `h_n = [z^n] P_full G_full⁻¹` (`0` for `n < 0`).
* `dense_coeff_mul`: `[z^k] G_full · H = [z^k] P_full`.
* `dense_row_equation`: for every `k ≥ 0`, `∑_{y} [z^y] G_full · h_{k-y} = [z^k] P_full`; at a
  degree outside the support of `P_full` these are the proper equations of the `D₂` solve.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open Polynomial

section Dense

variable {K : Type*} [Field K] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The dense numerator `P_full = P' + R₁ z^{r+s} + R₂ z^{2r+s} + ∑_i α_{P_i} z^{r+i}`. -/
noncomputable def denseP (P' : K[X]) (r s : ℕ) (R₁ R₂ : K) (pP : ι → ℕ) (αP : ι → K) : K[X] :=
  P' + C R₁ * X ^ (r + s) + C R₂ * X ^ (2 * r + s) + ∑ i, C (αP i) * X ^ (r + pP i)

/-- The dense denominator `G_full = G' + ∑_j α_{G_j} z^{r+j}`. -/
noncomputable def denseG (G' : K[X]) (r : ℕ) (pG : κ → ℕ) (αG : κ → K) : K[X] :=
  G' + ∑ j, C (αG j) * X ^ (r + pG j)

/-- The letters of the dense chart. -/
noncomputable def denseAlphabet (P G : K[X]) (n : ℤ) : K :=
  if n < 0 then 0 else
    PowerSeries.coeff n.toNat ((P : PowerSeries K) * ((G : PowerSeries K))⁻¹)

theorem dense_coeff_mul (P G : K[X]) (hG : G.coeff 0 ≠ 0) (k : ℕ) :
    PowerSeries.coeff k ((G : PowerSeries K) * ((P : PowerSeries K) * (G : PowerSeries K)⁻¹)) =
      P.coeff k := by
  have h0 : PowerSeries.constantCoeff (G : PowerSeries K) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]; exact hG
  rw [mul_left_comm, PowerSeries.mul_inv_cancel _ h0, mul_one, Polynomial.coeff_coe]

/-- **The row equations of the dense chart**: `∑_y [z^y] G · h_{k-y} = [z^k] P`. -/
theorem dense_row_equation (P G : K[X]) (hG : G.coeff 0 ≠ 0) (k : ℕ) :
    ∑ y ∈ Finset.range (k + 1), G.coeff y * denseAlphabet P G ((k : ℤ) - y) = P.coeff k := by
  rw [← dense_coeff_mul P G hG k, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hy' : y ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)
  unfold denseAlphabet
  rw [if_neg (by omega), show (((k : ℤ) - y).toNat) = k - y by omega, Polynomial.coeff_coe]

end Dense

end SkewRibbonRecognition.Endpoints
