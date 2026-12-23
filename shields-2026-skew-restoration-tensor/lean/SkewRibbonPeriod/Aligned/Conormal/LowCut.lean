-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Conormal/LowCut.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Conormal/LowCut.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Conormal/LowCut.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Response.GradientProduct
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# A singleton cut makes the low coframe coefficients low

Supports `lem:conormal-caps` in `shields-2026-skew-ribbon-period.tex` (`app:aligned`): the
native window coframes, and the bounded source caps, are read below a cut of height one.

For full beta lists `X = (N, I)`, `Y = (C, 0)`, a cut `c` with `#{I ≤ c} = #{C ≤ c}` is a cut of
height one.  The rows of `A = JT(I, C)` with `I_i ≤ c` see only the columns with `C_j ≤ c`, so
`A u = b` restricts to a square system whose entries and right side use only the labels at most
`c`.  The coefficients of the lower coframe `R` up to `z^c` therefore do not move under `∂_{h_m}`
for `m > c` (`gradK_srcR_coeff_low`).  The upper cut `#{I ≥ N - c} = #{C ≥ N - c}` does the same
for the reflected coframe `L` (`gradK_srcL_coeff_low`), through the transposed system.

The algebraic core is `derivation_solve_block`: for an invertible `A` over a field with a
derivation `D`, and an index set `S` whose rows meet no column outside `S`, if `D` kills the rows
of `A` and the right side on `S`, then `D` kills the solution on `S`.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing MvPolynomial Matrix

/-- **A block of a linear system that a derivation does not see.** -/
theorem derivation_solve_block {K : Type*} [Field K] [Algebra ℚ K] {n : ℕ}
    (D : Derivation ℚ K K) (A : Matrix (Fin n) (Fin n) K) (hA : A.det ≠ 0) (b : Fin n → K)
    (p : Fin n → Prop) (hz : ∀ i, p i → ∀ j, ¬ p j → A i j = 0)
    (hDA : ∀ i, p i → ∀ j, D (A i j) = 0) (hDb : ∀ i, p i → D (b i) = 0) :
    ∀ j, p j → D ((A⁻¹ *ᵥ b) j) = 0 := by
  classical
  set u := A⁻¹ *ᵥ b with hu
  have hAu : A *ᵥ u = b := by
    rw [hu, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA), one_mulVec]
  set B := toSquareBlockProp A p with hB
  have hdet := twoBlockTriangular_det' A p hz
  have hB0 : B.det ≠ 0 := by
    intro h0; apply hA; rw [hdet, ← hB, h0, zero_mul]
  set x : {a // p a} → K := fun j => D (u j) with hx
  have hBx : B *ᵥ x = 0 := by
    funext i
    have hrow := congrFun hAu i.1
    have hd := congrArg D hrow
    simp only [mulVec, dotProduct] at hd
    rw [map_sum, hDb i.1 i.2] at hd
    simp only [Derivation.leibniz, smul_eq_mul, hDA i.1 i.2, mul_zero, add_zero] at hd
    have hsplit : ∑ j, A i.1 j * D (u j) = ∑ j : {a // p a}, A i.1 j.1 * D (u j.1) := by
      rw [← Finset.sum_subtype (Finset.univ.filter p) (fun j => by simp)
        (fun j => A i.1 j * D (u j)), Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hj
      · rfl
      · rw [hz i.1 i.2 j hj, zero_mul]
    simp only [Pi.zero_apply, mulVec, dotProduct, hB, toSquareBlockProp, toBlock_apply, hx]
    have : ∑ j, u j • A i.1 j = ∑ j, A i.1 j * u j := by simp [smul_eq_mul, mul_comm]
    rw [← hsplit]
    linear_combination hd
  have hx0 : x = 0 := Matrix.eq_zero_of_mulVec_eq_zero hB0 hBx
  intro j hj
  exact congrFun hx0 ⟨j, hj⟩

/-- `∂_{h_m}` kills `h_z` for `z < m`. -/
theorem gradK_iota_hh_lt {m : ℕ+} {z : ℤ} (hz : z < (m : ℕ)) : gradK m (iota (hh z)) = 0 := by
  rw [gradK_iota_hh, ite_eq_right_iff.mpr (fun h => by omega)]

section Cut

variable {n : ℕ} (I C : Fin n → ℤ) (N : ℤ)

/-- **The lower cut.**  If the rows `I_i ≤ c` are exactly the columns `C_i ≤ c`, the lower
coframe solution `u_j`, `C_j ≤ c`, is fixed by `∂_{h_m}` for every `m > c`. -/
theorem gradK_srcU_low (hκ : (jtMatrix I C).det ≠ 0) (hC : ∀ j, 0 ≤ C j) {c : ℤ}
    (hcut : ∀ i, I i ≤ c ↔ C i ≤ c) {m : ℕ+} (hm : c < (m : ℕ)) : ∀ j, C j ≤ c → gradK m (srcU I C j) = 0 := by
  have hA : (srcMat I C).det ≠ 0 := (srcMat_unit I C hκ).ne_zero
  refine derivation_solve_block (gradK m) (srcMat I C) hA (srcB I) (fun j => C j ≤ c) ?_ ?_ ?_
  · intro i hi j hj
    simp only [srcMat, Matrix.map_apply, jtMatrix, Matrix.of_apply]
    rw [hh_of_neg (by have := (hcut i).2 hi; omega), map_zero]
  · intro i hi j
    simp only [srcMat, Matrix.map_apply, jtMatrix, Matrix.of_apply]
    by_cases hneg : I i - C j < 0
    · rw [hh_of_neg hneg, map_zero, map_zero]
    · exact gradK_iota_hh_lt (by have := (hcut i).2 hi; have := hC j; omega)
  · intro i hi
    exact gradK_iota_hh_lt (by have := (hcut i).2 hi; omega)

/-- **The upper cut.**  If the rows `I_i ≥ N - c` are exactly the columns `C_i ≥ N - c`, and
every row label is at most `N`, the upper coframe solution `v_i`, `I_i ≥ N - c`, is fixed by
`∂_{h_m}` for every `m > c`. -/
theorem gradK_srcV_low (hκ : (jtMatrix I C).det ≠ 0) (hI : ∀ i, I i ≤ N) {c : ℤ}
    (hcut : ∀ i, N - c ≤ I i ↔ N - c ≤ C i) {m : ℕ+} (hm : c < (m : ℕ)) :
    ∀ i, N - c ≤ I i → gradK m (srcV I C N i) = 0 := by
  have hA : (srcMat I C).transpose.det ≠ 0 := by
    rw [Matrix.det_transpose]; exact (srcMat_unit I C hκ).ne_zero
  have hv : srcV I C N = (srcMat I C).transpose⁻¹ *ᵥ srcW C N := by
    unfold srcV
    rw [← Matrix.transpose_nonsing_inv, Matrix.mulVec_transpose]
  rw [hv]
  refine derivation_solve_block (gradK m) (srcMat I C).transpose hA (srcW C N)
    (fun i => N - c ≤ I i) ?_ ?_ ?_
  · intro j hj i hi
    simp only [Matrix.transpose_apply, srcMat, Matrix.map_apply, jtMatrix, Matrix.of_apply]
    rw [hh_of_neg (by have := (hcut j).1 hj; omega), map_zero]
  · intro j hj i
    simp only [Matrix.transpose_apply, srcMat, Matrix.map_apply, jtMatrix, Matrix.of_apply]
    by_cases hneg : I i - C j < 0
    · rw [hh_of_neg hneg, map_zero, map_zero]
    · exact gradK_iota_hh_lt (by have := (hcut j).1 hj; have := hI i; omega)
  · intro j hj
    exact gradK_iota_hh_lt (by have := (hcut j).1 hj; omega)

/-- The coefficients of the lower coframe `R` up to `z^c` are fixed by `∂_{h_m}`, `m > c`,
below a lower cut of height one. -/
theorem gradK_srcR_coeff_low (hκ : (jtMatrix I C).det ≠ 0) (hC : ∀ j, 0 ≤ C j) {c : ℤ}
    (hcut : ∀ i, I i ≤ c ↔ C i ≤ c) {m : ℕ+} (hm : c < (m : ℕ)) {t : ℕ} (ht : (t : ℤ) ≤ c) :
    gradK m ((srcR I C).coeff t) = 0 := by
  unfold srcR
  rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.finsetSum_coeff, map_sub, map_sum]
  rw [show gradK m (if t = 0 then (1 : LamK) else 0) = 0 by split_ifs <;> simp]
  rw [zero_sub, neg_eq_zero]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with h
  · rw [mul_one]
    exact gradK_srcU_low I C hκ hC hcut hm j (by have := hC j; omega)
  · simp

/-- The coefficients of the upper coframe `L` up to `z^c` are fixed by `∂_{h_m}`, `m > c`,
above an upper cut of height one. -/
theorem gradK_srcL_coeff_low (hκ : (jtMatrix I C).det ≠ 0) (hI : ∀ i, I i ≤ N) {c : ℤ}
    (hcut : ∀ i, N - c ≤ I i ↔ N - c ≤ C i) {m : ℕ+} (hm : c < (m : ℕ)) {t : ℕ}
    (ht : (t : ℤ) ≤ c) : gradK m ((srcL I C N).coeff t) = 0 := by
  unfold srcL
  rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.finsetSum_coeff, map_sub, map_sum]
  rw [show gradK m (if t = 0 then (1 : LamK) else 0) = 0 by split_ifs <;> simp]
  rw [zero_sub, neg_eq_zero]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with h
  · rw [mul_one]
    exact gradK_srcV_low I C N hκ hI hcut hm i (by have := hI i; omega)
  · simp

/-- **The low cap product.**  Below a lower and an upper cut of height one at `c`, every
coefficient of `R L` up to `z^c` is fixed by `∂_{h_m}`, `m > c`. -/
theorem gradK_cap_product_low (hκ : (jtMatrix I C).det ≠ 0) (hC : ∀ j, 0 ≤ C j)
    (hI : ∀ i, I i ≤ N) {c : ℤ} (hlo : ∀ i, I i ≤ c ↔ C i ≤ c)
    (hup : ∀ i, N - c ≤ I i ↔ N - c ≤ C i) {m : ℕ+} (hm : c < (m : ℕ)) {t : ℕ}
    (ht : (t : ℤ) ≤ c) : gradK m ((srcR I C * srcL I C N).coeff t) = 0 := by
  rw [Polynomial.coeff_mul, map_sum]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' := Finset.mem_antidiagonal.mp hx
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    gradK_srcR_coeff_low I C hκ hC hlo hm (t := x.1) (by omega),
    gradK_srcL_coeff_low I C N hκ hI hup hm (t := x.2) (by omega), mul_zero, mul_zero, add_zero]

end Cut

end SkewRibbonPeriod.Response
