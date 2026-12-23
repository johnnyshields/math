/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.GridCoarse
import SkewRestorationBash.ContactFunctional

/-!
# Matrices whose entries are constants of a derivation

If every entry of an invertible matrix is killed by a derivation, so is every entry of its inverse,
and so is every product of such matrices with such vectors.  This is the computation behind the
statement that a local block inverse of low raw letters is a constant of every spectator that fixes
those letters.

Sorry-free.
-/

open scoped Matrix
open Finset

namespace SkewRestorationBash

namespace Rational

variable {K : Type*} [Field K]

theorem IsDer.finset_sum {δ : K → K} (h : IsDer δ) {ι : Type*} (s : Finset ι) (f : ι → K) :
    δ (∑ i ∈ s, f i) = ∑ i ∈ s, δ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.zero
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, h.add, ih]

theorem IsDer.mul_fixed {δ : K → K} (h : IsDer δ) {a b : K} (ha : δ a = 0) (hb : δ b = 0) :
    δ (a * b) = 0 := by
  rw [h.leibniz, ha, hb]; ring

/-- Every entry of the matrix is a constant of `δ`. -/
def Fixed (δ : K → K) {m n : Type*} (M : Matrix m n K) : Prop := ∀ i j, δ (M i j) = 0

theorem Fixed.mul {δ : K → K} (h : IsDer δ) {l m n : Type*} [Fintype m] {A : Matrix l m K}
    {B : Matrix m n K} (hA : Fixed δ A) (hB : Fixed δ B) : Fixed δ (A * B) := by
  intro i j
  rw [Matrix.mul_apply, h.finset_sum]
  exact Finset.sum_eq_zero fun k _ => h.mul_fixed (hA i k) (hB k j)

theorem Fixed.neg {δ : K → K} (h : IsDer δ) {m n : Type*} {A : Matrix m n K} (hA : Fixed δ A) :
    Fixed δ (-A) := by
  intro i j
  rw [Matrix.neg_apply, h.neg, hA i j, neg_zero]

theorem Fixed.mulVec {δ : K → K} (h : IsDer δ) {m n : Type*} [Fintype n] {A : Matrix m n K}
    {v : n → K} (hA : Fixed δ A) (hv : ∀ j, δ (v j) = 0) (i : m) : δ ((A *ᵥ v) i) = 0 := by
  rw [Matrix.mulVec, dotProduct, h.finset_sum]
  exact Finset.sum_eq_zero fun k _ => h.mul_fixed (hA i k) (hv k)

theorem Fixed.one {δ : K → K} (h : IsDer δ) {m : Type*} [DecidableEq m] :
    Fixed δ (1 : Matrix m m K) := by
  intro i j
  by_cases hij : i = j
  · subst hij; simpa using h.one
  · simpa [Matrix.one_apply_ne hij] using h.zero

/-- The inverse of a matrix of constants consists of constants. -/
theorem Fixed.inverse {δ : K → K} (h : IsDer δ) {m : Type*} [Fintype m] [DecidableEq m]
    {A B : Matrix m m K} (hAB : A * B = 1) (hBA : B * A = 1) (hA : Fixed δ A) : Fixed δ B := by
  set D : Matrix m m K := fun i j => δ (B i j) with hD
  have h1 : A * D = 0 := by
    ext i j
    have h2 := congrArg (fun M : Matrix m m K => δ (M i j)) hAB
    simp only [Matrix.mul_apply, h.finset_sum, h.leibniz, Matrix.one_apply] at h2
    have h3 : δ (if i = j then (1 : K) else 0) = 0 := by
      by_cases hij : i = j
      · simpa [hij] using h.one
      · simpa [hij] using h.zero
    rw [h3] at h2
    rw [Matrix.mul_apply, Matrix.zero_apply]
    show ∑ k, A i k * δ (B k j) = 0
    have h4 : ∑ k, A i k * δ (B k j) = ∑ k, (A i k * δ (B k j) + B k j * δ (A i k)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hA i k]; ring
    rw [h4]; exact h2
  have h5 : D = 0 := by
    calc D = (B * A) * D := by rw [hBA, Matrix.one_mul]
      _ = B * (A * D) := Matrix.mul_assoc _ _ _
      _ = 0 := by rw [h1, Matrix.mul_zero]
  intro i j
  have := congrFun (congrFun h5 i) j
  simpa [hD] using this

end Rational

end SkewRestorationBash
