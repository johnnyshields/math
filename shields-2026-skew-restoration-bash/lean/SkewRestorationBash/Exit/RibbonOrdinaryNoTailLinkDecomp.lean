/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailLinkEmbed

/-!
# The inverse of a bordered matrix as minor inverse plus pole

For mutually inverse \(A, D\) with nonzero corner \(D_{bt}\), the inverse is the minor inverse
extended by zero plus \(D_{bt}\) times a rank-one tensor built from the minor inverse and the
border of \(A\) alone.
-/

open scoped Matrix

namespace SkewRestorationBash

section Decomp

variable {s : Type*} [Fintype s] [DecidableEq s] {K : Type*} [Field K]

/-- The pole column: minus the minor inverse applied to the border column, and one at the
deleted column. -/
def poleCol (top bot : s) (A : Matrix s s K) (N : Matrix {j // j ≠ bot} {i // i ≠ top} K) :
    s → K := fun j =>
  if h : j ≠ bot then -∑ i : {i // i ≠ top}, N ⟨j, h⟩ i * A i bot else 1

/-- The pole row: minus the border row applied to the minor inverse, and one at the deleted
row. -/
def poleRow (top bot : s) (A : Matrix s s K) (N : Matrix {j // j ≠ bot} {i // i ≠ top} K) :
    s → K := fun i =>
  if h : i ≠ top then -∑ j : {j // j ≠ bot}, A top j * N j ⟨i, h⟩ else 1

/-- The decomposition of the inverse. -/
theorem inverse_decomp (A D : Matrix s s K) (hAD : A * D = 1) (hDA : D * A = 1)
    (top bot : s) (hc : D bot top ≠ 0) (j i : s) :
    D j i = extendZero top bot (minorInverse D top bot) j i +
      D bot top * (poleCol top bot A (minorInverse D top bot) j *
        poleRow top bot A (minorInverse D top bot) i) := by
  obtain ⟨hMN, hNM⟩ := minorOf_mul_minorInverse A D hAD hDA top bot hc
  set N := minorInverse D top bot with hNdef
  have colrel : ∀ i : {i // i ≠ top},
      A i bot * D bot top + ∑ k : {k // k ≠ bot}, A i k * D k top = 0 := by
    intro i
    have h := congrFun (congrFun hAD i) top
    rw [Matrix.mul_apply, Fintype.sum_eq_add_sum_subtype_ne _ bot] at h
    simpa [Matrix.one_apply, i.2] using h
  have rowrel : ∀ j : {j // j ≠ bot},
      D bot top * A top j + ∑ i : {i // i ≠ top}, D bot i * A i j = 0 := by
    intro j
    have h := congrFun (congrFun hDA bot) j
    rw [Matrix.mul_apply, Fintype.sum_eq_add_sum_subtype_ne _ top] at h
    simpa [Matrix.one_apply, Ne.symm j.2] using h
  have dcol : ∀ k : {k // k ≠ bot},
      D k top = -(D bot top) * ∑ i : {i // i ≠ top}, N k i * A i bot := by
    intro k
    have e1 : ∑ k', (N * minorOf A top bot) k k' * D k' top = D k top := by
      rw [hNM]; simp [Matrix.one_apply]
    calc D k top = ∑ k', (N * minorOf A top bot) k k' * D k' top := e1.symm
      _ = ∑ i, N k i * ∑ k', minorOf A top bot i k' * D k' top := by
        simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [mul_assoc]
      _ = ∑ i, N k i * (-(A i bot * D bot top)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        exact eq_neg_of_add_eq_zero_right (colrel i)
      _ = -(D bot top) * ∑ i, N k i * A i bot := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
  have drow : ∀ i : {i // i ≠ top},
      D bot i = -(D bot top) * ∑ j : {j // j ≠ bot}, A top j * N j i := by
    intro i
    have e1 : ∑ i' : {i // i ≠ top}, D bot i'.1 * (minorOf A top bot * N) i' i = D bot i := by
      rw [hMN]; simp [Matrix.one_apply]
    calc D bot i = ∑ i' : {i // i ≠ top}, D bot i'.1 * (minorOf A top bot * N) i' i := e1.symm
      _ = ∑ j : {j // j ≠ bot}, (∑ i' : {i // i ≠ top}, D bot i'.1 * minorOf A top bot i' j) * N j i := by
        simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [mul_assoc]
      _ = ∑ j : {j // j ≠ bot}, (-(D bot top * A top j)) * N j i := by
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        exact eq_neg_of_add_eq_zero_right (rowrel j)
      _ = -(D bot top) * ∑ j : {j // j ≠ bot}, A top j * N j i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
  by_cases hj : j = bot
  · by_cases hi : i = top
    · rw [hj, hi]
      have e1 : poleCol top bot A N bot = 1 := by simp [poleCol]
      have e2 : poleRow top bot A N top = 1 := by simp [poleRow]
      have e3 : extendZero top bot N bot top = 0 := by simp [extendZero]
      rw [e1, e2, e3]; ring
    · rw [hj]
      have h := drow ⟨i, hi⟩
      have e1 : poleCol top bot A N bot = 1 := by simp [poleCol]
      have e2 : poleRow top bot A N i = -∑ j' : {j // j ≠ bot}, A top j' * N j' ⟨i, hi⟩ := by
        simp [poleRow, hi]
      have e3 : extendZero top bot N bot i = 0 := by simp [extendZero]
      rw [e1, e2, e3, h]; ring
  · by_cases hi : i = top
    · rw [hi]
      have h := dcol ⟨j, hj⟩
      have e1 : poleCol top bot A N j = -∑ i' : {i // i ≠ top}, N ⟨j, hj⟩ i' * A i' bot := by
        simp [poleCol, hj]
      have e2 : poleRow top bot A N top = 1 := by simp [poleRow]
      have e3 : extendZero top bot N j top = 0 := by simp [extendZero]
      rw [e1, e2, e3, h]; ring
    · have h1 := dcol ⟨j, hj⟩
      have h2 := drow ⟨i, hi⟩
      have hN : N ⟨j, hj⟩ ⟨i, hi⟩ = D j i - (D bot top)⁻¹ * (D j top * D bot i) := by
        simp [hNdef, minorInverse]
      have e1 : poleCol top bot A N j = -∑ i' : {i // i ≠ top}, N ⟨j, hj⟩ i' * A i' bot := by
        simp [poleCol, hj]
      have e2 : poleRow top bot A N i = -∑ j' : {j // j ≠ bot}, A top j' * N j' ⟨i, hi⟩ := by
        simp [poleRow, hi]
      have e3 : extendZero top bot N j i = N ⟨j, hj⟩ ⟨i, hi⟩ := by simp [extendZero, hj, hi]
      rw [e1, e2, e3, hN]
      rw [h1, h2]
      field_simp
      ring

end Decomp

end SkewRestorationBash
