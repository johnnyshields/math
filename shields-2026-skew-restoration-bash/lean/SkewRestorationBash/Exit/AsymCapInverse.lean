/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailLinkJacobi

/-!
# An inverse entry is nonzero when its minor is invertible

If `D` is a right inverse of `A` and the minor of `A` with row `top` and column `bot` deleted has
trivial right kernel, then the entry `D bot top` is nonzero.  This is the cofactor formula for an inverse
entry, in the form needed for the terminal column of a cap inverse.
-/

open scoped Matrix

namespace SkewRestorationBash

variable {s : Type*} [Fintype s] [DecidableEq s] {K : Type*} [Field K]

/-- A zero corner of a right inverse forces the minor to be singular. -/
theorem corner_ne_zero_of_minor_unit (A D : Matrix s s K) (hAD : A * D = 1) (top bot : s)
    (hM : ∀ u : {k // k ≠ bot} → K,
      (∀ i : {i // i ≠ top}, ∑ k : {k // k ≠ bot}, A i k * u k = 0) → u = 0) :
    D bot top ≠ 0 := by
  intro h0
  let u : {k // k ≠ bot} → K := fun k => D k top
  have hrow : ∀ i : {i // i ≠ top}, ∑ k : {k // k ≠ bot}, A i k * u k = 0 := by
    intro i
    have h := congrFun (congrFun hAD i) top
    rw [Matrix.mul_apply, Fintype.sum_eq_add_sum_subtype_ne _ bot] at h
    simpa [Matrix.one_apply, i.2, h0] using h
  have hu : u = 0 := hM u hrow
  have h := congrFun (congrFun hAD top) top
  rw [Matrix.mul_apply, Fintype.sum_eq_add_sum_subtype_ne _ bot] at h
  have hz : ∑ k : {k // k ≠ bot}, A top k * D k top = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    have := congrFun hu k
    simp only [u, Pi.zero_apply] at this
    rw [this, mul_zero]
  rw [h0, mul_zero, zero_add, hz] at h
  simp at h

/-- The same for a rectangular index pair: `A : r × c`, `D : c × r`. -/
theorem corner_ne_zero_of_minor_kernel {ρ γ : Type*} [Fintype ρ] [DecidableEq ρ] [Fintype γ]
    [DecidableEq γ] (A : Matrix ρ γ K) (D : Matrix γ ρ K) (hAD : A * D = 1) (top : ρ) (bot : γ)
    (hM : ∀ u : {k // k ≠ bot} → K,
      (∀ i : {i // i ≠ top}, ∑ k : {k // k ≠ bot}, A i k * u k = 0) → u = 0) :
    D bot top ≠ 0 := by
  intro h0
  let u : {k // k ≠ bot} → K := fun k => D k top
  have hrow : ∀ i : {i // i ≠ top}, ∑ k : {k // k ≠ bot}, A i k * u k = 0 := by
    intro i
    have h := congrFun (congrFun hAD i) top
    rw [Matrix.mul_apply, Fintype.sum_eq_add_sum_subtype_ne _ bot] at h
    simpa [Matrix.one_apply, i.2, h0] using h
  have hu : u = 0 := hM u hrow
  have h := congrFun (congrFun hAD top) top
  rw [Matrix.mul_apply, Fintype.sum_eq_add_sum_subtype_ne _ bot] at h
  have hz : ∑ k : {k // k ≠ bot}, A top k * D k top = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    have := congrFun hu k
    simp only [u, Pi.zero_apply] at this
    rw [this, mul_zero]
  rw [h0, mul_zero, zero_add, hz] at h
  simp at h

end SkewRestorationBash
