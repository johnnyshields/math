-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/CapTruncation.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/CapTruncation.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/CapTruncation.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.ReturnEquations
import SkewRibbonPeriod.Main.WholeObservers

/-!
# The base solutions do not depend on the high variables

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `eq:base-residuals`, `eq:cap-high`): the base solutions `u⁰`, `v⁰` of the
first `a`-diagonal window involve only labels below `a`, so they are independent of the high
variables `h_a, h_{a+1}, ...`.

`srcU_base_pderiv` and `srcV_base_pderiv`: for every `k ≥ a`, the derivation `∂_{h_k}`, extended
to the fraction field, kills the base solutions.  The proof differentiates the base system, whose
entries carry labels below `a`, and uses the trivial kernel of the base block.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing Finset Matrix

variable {n : ℕ} (I C : Fin n → ℤ) (N : ℤ)

theorem fracDer_pderiv_iota_hh {k : ℕ+} {x : ℤ} (h : x ≠ ((k : ℕ) : ℤ)) :
    fracDer (MvPolynomial.pderiv k : Derivation ℚ Lambda Lambda) (iota (hh x)) = 0 := by
  rw [fracDer_algebraMap, pderiv_hh_of_ne h, map_zero]

/-- **The right base solution does not involve `h_k`, `k ≥ a`.** -/
theorem srcU_base_pderiv (hκ : (jtMatrix I C).det ≠ 0) (hC : ∀ j, 0 ≤ C j) (a : ℤ)
    (hcard : Fintype.card {i // I i ≤ a - 1} = Fintype.card {j // C j ≤ a - 1})
    (k : ℕ+) (hk : a ≤ ((k : ℕ) : ℤ)) (j : Fin n) (hj : C j < a) :
    fracDer (MvPolynomial.pderiv k : Derivation ℚ Lambda Lambda) (srcU I C j) = 0 := by
  set D := fracDer (MvPolynomial.pderiv k : Derivation ℚ Lambda Lambda)
  have hfil : ∀ x : Fin n, C x < a ↔ C x ≤ a - 1 := fun x => by omega
  refine hkerR_of_card I C hκ (a - 1) hcard (fun x => D (srcU I C x)) ?_ j (by omega)
  intro i hi
  have h := srcU_base I C hκ a i (by omega)
  have h2 := congrArg D h
  rw [map_sum] at h2
  have hb : D (iota (hh (I i))) = 0 := fracDer_pderiv_iota_hh (by omega)
  simp only [Derivation.leibniz, smul_eq_mul, srcMat_apply, srcB, hb] at h2
  have e : ∀ x ∈ univ.filter (fun x => C x < a), D (iota (hh (I i - C x))) = 0 := by
    intro x hx
    have := (mem_filter.mp hx).2
    exact fracDer_pderiv_iota_hh (by have := hC x; omega)
  rw [Finset.sum_congr rfl (fun x hx => by rw [e x hx])] at h2
  have hs : univ.filter (fun x => C x ≤ a - 1) = univ.filter (fun x => C x < a) :=
    Finset.filter_congr fun x _ => (hfil x).symm
  rw [hs]
  simp only [srcMat_apply]
  simpa [Derivation.leibniz, add_comm] using h2

/-- **The left base solution does not involve `h_k`, `k ≥ a`.** -/
theorem srcV_base_pderiv (hκ : (jtMatrix I C).det ≠ 0) (hI : ∀ i, I i ≤ N) (a : ℤ)
    (hcard : Fintype.card {i // N - (a - 1) ≤ I i} = Fintype.card {j // N - (a - 1) ≤ C j})
    (k : ℕ+) (hk : a ≤ ((k : ℕ) : ℤ)) (i : Fin n) (hi : N - a < I i) :
    fracDer (MvPolynomial.pderiv k : Derivation ℚ Lambda Lambda) (srcV I C N i) = 0 := by
  set D := fracDer (MvPolynomial.pderiv k : Derivation ℚ Lambda Lambda)
  refine hkerL_of_card I C N hκ (a - 1) hcard (fun x => D (srcV I C N x)) ?_ i (by omega)
  intro j hj
  have h := srcV_base I C N hκ a j (by omega)
  have h2 := congrArg D h
  rw [map_sum] at h2
  have e : ∀ x ∈ univ.filter (fun x => N - a < I x), D (iota (hh (I x - C j))) = 0 := by
    intro x hx
    have := (mem_filter.mp hx).2
    have := hI x
    exact fracDer_pderiv_iota_hh (by omega)
  simp only [Derivation.leibniz, smul_eq_mul, srcMat_apply, srcW] at h2
  rw [Finset.sum_congr rfl (fun x hx => by rw [e x hx])] at h2
  rw [fracDer_pderiv_iota_hh (k := k) (x := N - C j) (by omega)] at h2
  have hs : univ.filter (fun x => N - (a - 1) ≤ I x) = univ.filter (fun x => N - a < I x) :=
    Finset.filter_congr fun x _ => by omega
  rw [hs]
  simp only [srcMat_apply]
  simpa [add_comm] using h2

/-- **`P_i` is affine in the high variables.**  For `t ≥ a` and `0 ≤ k`, the derivative of the
reading `[z^k] 𝓗 R⁰` with respect to `h_t` is the coefficient of `z^{k-t}` of `R⁰`:
`[k = t] - ∑_{C j = k - t, C j < a} u_j` (`eq:cap-high`, the coefficient `r_{i-t}` of `h_t`). -/
theorem pderiv_readH_rightBase (hκ : (jtMatrix I C).det ≠ 0) (hC : ∀ j, 0 ≤ C j) (a : ℤ)
    (hcard : Fintype.card {i // I i ≤ a - 1} = Fintype.card {j // C j ≤ a - 1})
    (t : ℕ+) (ht : a ≤ ((t : ℕ) : ℤ)) {k : ℤ} (hk : 0 ≤ k) :
    fracDer (MvPolynomial.pderiv t : Derivation ℚ Lambda Lambda) (readH (rightBase I C a) k) =
      (if k = ((t : ℕ) : ℤ) then 1 else 0) -
        ∑ j ∈ univ.filter (fun j => C j < a ∧ C j = k - ((t : ℕ) : ℤ)), srcU I C j := by
  set D := fracDer (MvPolynomial.pderiv t : Derivation ℚ Lambda Lambda)
  rw [readH_rightBase I C hC a hk, map_sub, map_sum]
  have h1 : D (iota (hh k)) = if k = ((t : ℕ) : ℤ) then 1 else 0 := by
    rw [fracDer_algebraMap, pderiv_hh]; simp
  have h2 : ∀ j ∈ univ.filter (fun j => C j < a),
      D (iota (hh (k - C j)) * srcU I C j) =
        if C j = k - ((t : ℕ) : ℤ) then srcU I C j else 0 := by
    intro j hj
    have hj' := (mem_filter.mp hj).2
    have hu : D (srcU I C j) = 0 := srcU_base_pderiv I C hκ hC a hcard t ht j hj'
    have hh' : D (iota (hh (k - C j))) = if k - C j = ((t : ℕ) : ℤ) then 1 else 0 := by
      rw [fracDer_algebraMap, pderiv_hh]; simp
    simp only [Derivation.leibniz, smul_eq_mul, hu, hh', mul_zero, zero_add]
    by_cases h : C j = k - ((t : ℕ) : ℤ)
    · rw [if_pos (by omega), if_pos h, mul_one]
    · rw [if_neg (by omega), if_neg h, mul_zero]
  rw [h1, Finset.sum_congr rfl h2, Finset.sum_filter, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases a1 : C j < a <;> by_cases a2 : C j = k - ((t : ℕ) : ℤ) <;> simp [a1, a2]

/-- **`Q_j` is affine in the high variables.**  For `t ≥ a` and `0 ≤ k`, the derivative of the
reading `[z^k] 𝓗 L⁰` with respect to `h_t` is the coefficient of `z^{k-t}` of `L⁰`:
`[k = t] - ∑_{N - I i = k - t, N - a < I i} v_i` (`eq:cap-high`, the coefficient `l_{c-j-t}`). -/
theorem pderiv_readH_leftBase (hκ : (jtMatrix I C).det ≠ 0) (hI : ∀ i, I i ≤ N) (a : ℤ)
    (hcard : Fintype.card {i // N - (a - 1) ≤ I i} = Fintype.card {j // N - (a - 1) ≤ C j})
    (t : ℕ+) (ht : a ≤ ((t : ℕ) : ℤ)) {k : ℤ} (hk : 0 ≤ k) :
    fracDer (MvPolynomial.pderiv t : Derivation ℚ Lambda Lambda) (readH (leftBase I C N a) k) =
      (if k = ((t : ℕ) : ℤ) then 1 else 0) -
        ∑ i ∈ univ.filter (fun i => N - a < I i ∧ N - I i = k - ((t : ℕ) : ℤ)), srcV I C N i := by
  set D := fracDer (MvPolynomial.pderiv t : Derivation ℚ Lambda Lambda)
  rw [readH_leftBase I C N hI a hk, map_sub, map_sum]
  have h1 : D (iota (hh k)) = if k = ((t : ℕ) : ℤ) then 1 else 0 := by
    rw [fracDer_algebraMap, pderiv_hh]; simp
  have h2 : ∀ i ∈ univ.filter (fun i => N - a < I i),
      D (iota (hh (k - (N - I i))) * srcV I C N i) =
        if N - I i = k - ((t : ℕ) : ℤ) then srcV I C N i else 0 := by
    intro i hi
    have hi' := (mem_filter.mp hi).2
    have hu : D (srcV I C N i) = 0 := srcV_base_pderiv I C N hκ hI a hcard t ht i hi'
    have hh' : D (iota (hh (k - (N - I i)))) = if k - (N - I i) = ((t : ℕ) : ℤ) then 1 else 0 := by
      rw [fracDer_algebraMap, pderiv_hh]; simp
    simp only [Derivation.leibniz, smul_eq_mul, hu, hh', mul_zero, zero_add]
    by_cases h : N - I i = k - ((t : ℕ) : ℤ)
    · rw [if_pos (by omega), if_pos h, mul_one]
    · rw [if_neg (by omega), if_neg h, mul_zero]
  rw [h1, Finset.sum_congr rfl h2, Finset.sum_filter, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases a1 : N - a < I i <;> by_cases a2 : N - I i = k - ((t : ℕ) : ℤ) <;> simp [a1, a2]

end SkewRibbonPeriod.Response
