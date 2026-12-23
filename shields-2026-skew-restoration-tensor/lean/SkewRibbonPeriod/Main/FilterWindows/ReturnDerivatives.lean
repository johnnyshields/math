-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/ReturnDerivatives.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/ReturnDerivatives.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/ReturnDerivatives.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.HighEquations

/-!
# The derivatives of the return corrections solve the differentiated return systems

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `eq:base-residuals`, `eq:cap-high`): "in `P_i` the high variables have
coefficients `r_{i-j}`; in `Q_j` they have coefficients `l_{c-j-i}`".

For `t ≥ a` and `m < 2a`, the return matrices `B_R`, `B_L` (labels `I_i - C_j ≤ m - a < a ≤ t`)
do not involve `h_t`, so `∂_{h_t}` of the return systems of `return_right_system` and
`return_left_system` are linear systems with the same matrices for `∂ρ`, `∂ζ`, and right-hand
sides the coefficients of `R⁰`, `L⁰` (`pderiv_return_right`, `pderiv_return_left`).

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing Finset

variable {n : ℕ} (I C : Fin n → ℤ) (N : ℤ)

/-- **`B_R ∂ρ = ∂P`.** -/
theorem pderiv_return_right (hκ : (jtMatrix I C).det ≠ 0) (hC : ∀ j, 0 ≤ C j) (a m : ℤ)
    (ha : 0 ≤ a) (hm2 : m < 2 * a)
    (hcard : Fintype.card {i // I i ≤ a - 1} = Fintype.card {j // C j ≤ a - 1})
    (t : ℕ+) (ht : a ≤ ((t : ℕ) : ℤ)) (i : Fin n) (h1 : a ≤ I i) (h2 : I i ≤ m) :
    ∑ j ∈ univ.filter (fun j => C j ≤ m ∧ ¬ C j < a), iota (hh (I i - C j)) *
        fracDer (MvPolynomial.pderiv t : Derivation ℚ Lambda Lambda) (srcU I C j) =
      (if I i = ((t : ℕ) : ℤ) then 1 else 0) -
        ∑ j ∈ univ.filter (fun j => C j < a ∧ C j = I i - ((t : ℕ) : ℤ)), srcU I C j := by
  set D := fracDer (MvPolynomial.pderiv t : Derivation ℚ Lambda Lambda) with hD
  have h := congrArg D (return_right_system I C hκ hC a m ha i h1 h2)
  rw [map_sum] at h
  rw [← pderiv_readH_rightBase I C hκ hC a hcard t ht (by omega : 0 ≤ I i), ← h]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := (Finset.mem_filter.mp hj).2
  have hz : D (iota (hh (I i - C j))) = 0 := by
    rw [hD, fracDer_algebraMap, pderiv_hh, if_neg (by omega)]; simp
  simp only [Derivation.leibniz, smul_eq_mul, hz, mul_zero, add_zero]

/-- **`B_L^t ∂ζ = ∂Q`.** -/
theorem pderiv_return_left (hκ : (jtMatrix I C).det ≠ 0) (hI : ∀ i, I i ≤ N) (a m : ℤ)
    (ha : 0 ≤ a) (hm2 : m < 2 * a)
    (hcard : Fintype.card {i // N - (a - 1) ≤ I i} = Fintype.card {j // N - (a - 1) ≤ C j})
    (t : ℕ+) (ht : a ≤ ((t : ℕ) : ℤ)) (j : Fin n) (h1 : N - m ≤ C j) (h2 : C j ≤ N - a) :
    ∑ i ∈ univ.filter (fun i => N - m ≤ I i ∧ ¬ N - a < I i), iota (hh (I i - C j)) *
        fracDer (MvPolynomial.pderiv t : Derivation ℚ Lambda Lambda) (srcV I C N i) =
      (if N - C j = ((t : ℕ) : ℤ) then 1 else 0) -
        ∑ i ∈ univ.filter (fun i => N - a < I i ∧ N - I i = N - C j - ((t : ℕ) : ℤ)),
          srcV I C N i := by
  set D := fracDer (MvPolynomial.pderiv t : Derivation ℚ Lambda Lambda) with hD
  have h := congrArg D (return_left_system I C N hκ hI a m ha j h1 h2)
  rw [map_sum] at h
  rw [← pderiv_readH_leftBase I C N hκ hI a hcard t ht (by omega : 0 ≤ N - C j), ← h]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := (Finset.mem_filter.mp hi).2
  have hz : D (iota (hh (I i - C j))) = 0 := by
    rw [hD, fracDer_algebraMap, pderiv_hh, if_neg (by omega)]; simp
  simp only [Derivation.leibniz, smul_eq_mul, hz, mul_zero, add_zero]

end SkewRibbonPeriod.Response
