/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryStrideProjection

/-!
# The stride projection onto a narrower terminal window

`ordinary_stride_project` restricts a matrix identity to two windows of one common width.  The
terminal block of the grid has one index fewer than the first block, so the projection is
rectangular: an output window of width `db` and an input window of width `da ≥ db`.  The same
three zero requirements give the same decomposition into the two diagonal blocks and the
restricted shift and connection.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

section Rect

variable {R : Type*} [CommRing R] {N a da db ell : ℕ}
local notation "GMat" => Matrix (Fin N) (Fin N) R

/-- TODO-COPIED from the private `stride_window_sum` of `OrdinaryStrideProjection`. -/
theorem rect_window_sum {N a d : ℕ} (h : a + d ≤ N) (f : Fin N → R)
    (hz : ∀ i, i.val < a ∨ a + d ≤ i.val → f i = 0) :
    (∑ i, f i) = ∑ j : Fin d, f (strideWindow h j) := by
  have hinj : Function.Injective (strideWindow h) := by
    intro i j hij
    apply Fin.ext
    have he := congrArg Fin.val hij
    change a + i.val = a + j.val at he
    omega
  calc
    _ = ∑ i ∈ (Finset.univ : Finset (Fin d)).image (strideWindow h), f i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hz i ?_
      by_contra hn
      have hx : i.val - a < d := by omega
      apply hi
      refine Finset.mem_image.mpr ⟨⟨i.val - a, hx⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext
      change a + (i.val - a) = i.val
      omega
    _ = _ := Finset.sum_image hinj.injOn

/-- TODO-COPIED from `stride_project_quadratic`, with unequal widths `db ≤ da`. -/
theorem rect_project_quadratic (Q S : GMat) (ha : a + da ≤ N) (hb : a + ell + db ≤ N)
    (hdb : db ≤ da)
    (hLeft : ∀ (k : Fin N) (j : Fin da), k.val < a → Q k (strideWindow ha j) = 0)
    (hRight : ∀ (i : Fin db) (k : Fin N), a + ell + db ≤ k.val → Q (strideWindow hb i) k = 0)
    (hShift : ∀ i j : Fin N, i.val < j.val + ell → S i j = 0) :
    (Q * S * Q).submatrix (strideWindow hb) (strideWindow ha) =
      Q.submatrix (strideWindow hb) (strideWindow hb) *
        S.submatrix (strideWindow hb) (strideWindow ha) *
        Q.submatrix (strideWindow ha) (strideWindow ha) := by
  apply Matrix.ext
  intro i j
  calc
    _ = ∑ x : Fin N, ∑ y : Fin N,
        Q (strideWindow hb i) x * S x y * Q y (strideWindow ha j) := by
      simp only [Matrix.submatrix_apply, Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_comm
    _ = ∑ x : Fin db, ∑ y : Fin N,
        Q (strideWindow hb i) (strideWindow hb x) * S (strideWindow hb x) y *
          Q y (strideWindow ha j) := by
      apply rect_window_sum hb
      intro x hx
      refine Finset.sum_eq_zero fun y _ => ?_
      rcases hx with hx | hx
      · by_cases hy : y.val < a
        · rw [hLeft y j hy, mul_zero]
        · rw [hShift x y (by omega), mul_zero, zero_mul]
      · rw [hRight i x hx, zero_mul, zero_mul]
    _ = ∑ x : Fin db, ∑ y : Fin da,
        Q (strideWindow hb i) (strideWindow hb x) * S (strideWindow hb x) (strideWindow ha y) *
          Q (strideWindow ha y) (strideWindow ha j) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      apply rect_window_sum ha
      intro y hy
      rcases hy with hy | hy
      · rw [hLeft y j hy, mul_zero]
      · have hx : (strideWindow hb x).val < y.val + ell := by
          change a + ell + x.val < y.val + ell
          have := x.isLt
          omega
        rw [hShift _ _ hx, mul_zero, zero_mul]
    _ = _ := by
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, Finset.sum_mul]
      exact Finset.sum_comm

/-- TODO-COPIED from `stride_project_connections`, with unequal widths `db ≤ da`. -/
theorem rect_project_connections (Q W : GMat) (ha : a + da ≤ N) (hb : a + ell + db ≤ N)
    (hdb : db ≤ da)
    (hLeft : ∀ (k : Fin N) (j : Fin da), k.val < a → Q k (strideWindow ha j) = 0)
    (hRight : ∀ (i : Fin db) (k : Fin N), a + ell + db ≤ k.val → Q (strideWindow hb i) k = 0)
    (hShift : ∀ i j : Fin N, i.val < j.val + ell → W i j = 0) :
    (Q * W).submatrix (strideWindow hb) (strideWindow ha) =
        Q.submatrix (strideWindow hb) (strideWindow hb) *
          W.submatrix (strideWindow hb) (strideWindow ha) ∧
      (W * Q).submatrix (strideWindow hb) (strideWindow ha) =
        W.submatrix (strideWindow hb) (strideWindow ha) *
          Q.submatrix (strideWindow ha) (strideWindow ha) := by
  constructor
  · apply Matrix.ext
    intro i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    apply rect_window_sum hb
    intro k hk
    rcases hk with hk | hk
    · have he : k.val < (strideWindow ha j).val + ell := by
        change k.val < a + j.val + ell
        omega
      rw [hShift _ _ he, mul_zero]
    · rw [hRight i k hk, zero_mul]
  · apply Matrix.ext
    intro i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    apply rect_window_sum ha
    intro k hk
    rcases hk with hk | hk
    · rw [hLeft k j hk, mul_zero]
    · have he : (strideWindow hb i).val < k.val + ell := by
        change a + ell + i.val < k.val + ell
        have := i.isLt
        omega
      rw [hShift _ _ he, zero_mul]

end Rect

section RectProject

variable {R : Type*} [CommRing R] {N a da db ell : ℕ}
local notation "GMat" => Matrix (Fin N) (Fin N) R

/-- The `db × da` shift by `q`. -/
def rectShift (R : Type*) [Zero R] [One R] (db da q : ℕ) : Matrix (Fin db) (Fin da) R :=
  Matrix.of fun i j => if i.val = j.val + q then 1 else 0

/-- The `db × da` lower Toeplitz block with coefficients `coeff`. -/
def rectConn (coeff : ℕ → R) (db da : ℕ) : Matrix (Fin db) (Fin da) R :=
  Matrix.of fun i j => if j.val ≤ i.val then coeff (i.val - j.val) else 0

theorem rect_shift_project (ha : a + da ≤ N) (hb : a + ell + db ≤ N) (q : ℕ) :
    (ordinaryStrideShift R N (ell + q)).submatrix (strideWindow hb) (strideWindow ha) =
      rectShift R db da q := by
  apply Matrix.ext
  intro i j
  have he : (strideWindow hb i).val = (strideWindow ha j).val + (ell + q) ↔
      i.val = j.val + q := by
    change a + ell + i.val = a + j.val + (ell + q) ↔ _
    omega
  simp only [Matrix.submatrix_apply, ordinaryStrideShift, Matrix.of_apply, rectShift, he]

theorem rect_connection_project (coeff : ℕ → R) (ha : a + da ≤ N) (hb : a + ell + db ≤ N)
    (hcoeff : ∀ r < ell, coeff r = 0) :
    (Shields.toeplitzLower coeff N).submatrix (strideWindow hb) (strideWindow ha) =
      rectConn (fun r => coeff (ell + r)) db da := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.submatrix_apply, Shields.toeplitzLower_apply, rectConn, Matrix.of_apply]
  change (if a + j.val ≤ a + ell + i.val then
    coeff ((a + ell + i.val) - (a + j.val)) else 0) = _
  by_cases h : j.val ≤ i.val
  · have he : (a + ell + i.val) - (a + j.val) = ell + (i.val - j.val) := by omega
    rw [ite_eq_left h, ite_eq_left (by omega : a + j.val ≤ a + ell + i.val), he]
  · rw [ite_eq_right h]
    by_cases hs : a + j.val ≤ a + ell + i.val
    · rw [ite_eq_left hs, hcoeff _ (by omega)]
    · rw [ite_eq_right hs]

/-- **The rectangular exact projection.** -/
theorem rect_stride_project (Q : GMat) (coeff : ℕ → R) (q : ℕ)
    (ha : a + da ≤ N) (hb : a + ell + db ≤ N) (hdb : db ≤ da)
    (hLeft : ∀ (k : Fin N) (j : Fin da), k.val < a → Q k (strideWindow ha j) = 0)
    (hRight : ∀ (i : Fin db) (k : Fin N), a + ell + db ≤ k.val → Q (strideWindow hb i) k = 0)
    (hcoeff : ∀ r < ell, coeff r = 0) :
    (Q * ordinaryStrideShift R N (ell + q) * Q + Q * Shields.toeplitzLower coeff N -
        Shields.toeplitzLower coeff N * Q).submatrix (strideWindow hb) (strideWindow ha) =
      Q.submatrix (strideWindow hb) (strideWindow hb) * rectShift R db da q *
          Q.submatrix (strideWindow ha) (strideWindow ha) +
        Q.submatrix (strideWindow hb) (strideWindow hb) *
          rectConn (fun r => coeff (ell + r)) db da -
        rectConn (fun r => coeff (ell + r)) db da *
          Q.submatrix (strideWindow ha) (strideWindow ha) := by
  have hS (i j : Fin N) (h : i.val < j.val + ell) : ordinaryStrideShift R N (ell + q) i j = 0 := by
    have he : i.val ≠ j.val + (ell + q) := by omega
    simp [ordinaryStrideShift, he]
  have hW (i j : Fin N) (h : i.val < j.val + ell) : Shields.toeplitzLower coeff N i j = 0 := by
    rw [Shields.toeplitzLower_apply]
    by_cases he : j.val ≤ i.val
    · rw [ite_eq_left he, hcoeff _ (by omega)]
    · rw [ite_eq_right he]
  have hquad := rect_project_quadratic Q _ ha hb hdb hLeft hRight hS
  have ⟨hleft, hright⟩ := rect_project_connections Q _ ha hb hdb hLeft hRight hW
  rw [rect_shift_project ha hb q] at hquad
  rw [rect_connection_project coeff ha hb hcoeff] at hleft hright
  apply Matrix.ext
  intro i j
  simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.sub_apply]
  change ((Q * ordinaryStrideShift R N (ell + q) * Q).submatrix (strideWindow hb) (strideWindow ha)) i j +
    ((Q * Shields.toeplitzLower coeff N).submatrix (strideWindow hb) (strideWindow ha)) i j -
    ((Shields.toeplitzLower coeff N * Q).submatrix (strideWindow hb) (strideWindow ha)) i j = _
  rw [hquad, hleft, hright]

end RectProject

end SkewRestorationBash
