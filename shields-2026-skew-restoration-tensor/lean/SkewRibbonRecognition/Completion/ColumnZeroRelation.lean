-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ColumnZeroRelation.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ColumnZeroRelation.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ColumnZeroRelation.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.ReturnedChart

/-!
# The coframe relation at the last column from a right null vector

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:transpose`, `ph:P-borders`.  A left
vector `cf` that kills every column `y ≠ y₀` of the matrix `(h (x - y))_{x ∈ X, y ∈ Y}` also kills the
column `y₀`, provided the matrix has a right null vector `g` with `g y₀ ≠ 0`.  For a chart alphabet
`h = P / G` the coefficients of `G` form such a vector: `P` vanishes at the rows `x ∈ X`, so
`∑_y G_y h(x - y) = P_x = 0`.  This is the column-`0` relation that the dual finer needs, `y₀ = 0`.

* `column_relation_of_right_null`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

theorem column_relation_of_right_null {K : Type*} [Field K] (h : ℤ → K) (X Y : Finset ℤ)
    (cf g : ℤ → K) (y₀ : ℤ) (hy₀ : y₀ ∈ Y) (hg : g y₀ ≠ 0)
    (hrow : ∀ x ∈ X, ∑ y ∈ Y, g y * h (x - y) = 0)
    (hcol : ∀ y ∈ Y, y ≠ y₀ → ∑ x ∈ X, cf x * h (x - y) = 0) :
    ∑ x ∈ X, cf x * h (x - y₀) = 0 := by
  have h1 : ∑ x ∈ X, cf x * ∑ y ∈ Y, g y * h (x - y) = 0 :=
    Finset.sum_eq_zero fun x hx => by rw [hrow x hx, mul_zero]
  have h2 : ∑ x ∈ X, cf x * ∑ y ∈ Y, g y * h (x - y) =
      ∑ y ∈ Y, g y * ∑ x ∈ X, cf x * h (x - y) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  rw [h2, ← Finset.add_sum_erase Y _ hy₀] at h1
  have h3 : ∑ y ∈ Y.erase y₀, g y * ∑ x ∈ X, cf x * h (x - y) = 0 :=
    Finset.sum_eq_zero fun y hy => by
      rw [hcol y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy), mul_zero]
  rw [h3, add_zero] at h1
  exact (mul_eq_zero.mp h1).resolve_left hg

/-- **The column relation with a defect.**  If the right vector `g` only satisfies
`∑_y g_y h(x - y) = e x` at the rows `x ∈ X`, the column `y₀` carries the defect
`g y₀ * ∑_x cf_x h(x - y₀) = ∑_x cf_x e_x`.  For a chart with a returned shift, `e` is the
contribution of the coefficients of `G†` outside `Y†` and of the numerator at the rows. -/
theorem column_defect_of_right_vector {K : Type*} [Field K] (h : ℤ → K) (X Y : Finset ℤ)
    (cf g e : ℤ → K) (y₀ : ℤ) (hy₀ : y₀ ∈ Y)
    (hrow : ∀ x ∈ X, ∑ y ∈ Y, g y * h (x - y) = e x)
    (hcol : ∀ y ∈ Y, y ≠ y₀ → ∑ x ∈ X, cf x * h (x - y) = 0) :
    g y₀ * ∑ x ∈ X, cf x * h (x - y₀) = ∑ x ∈ X, cf x * e x := by
  have h1 : ∑ x ∈ X, cf x * ∑ y ∈ Y, g y * h (x - y) = ∑ x ∈ X, cf x * e x :=
    Finset.sum_congr rfl fun x hx => by rw [hrow x hx]
  have h2 : ∑ x ∈ X, cf x * ∑ y ∈ Y, g y * h (x - y) =
      ∑ y ∈ Y, g y * ∑ x ∈ X, cf x * h (x - y) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  rw [h2, ← Finset.add_sum_erase Y _ hy₀] at h1
  have h3 : ∑ y ∈ Y.erase y₀, g y * ∑ x ∈ X, cf x * h (x - y) = 0 :=
    Finset.sum_eq_zero fun y hy => by
      rw [hcol y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy), mul_zero]
  rw [h3, add_zero] at h1
  exact h1

end SkewRibbonRecognition.Comparison
