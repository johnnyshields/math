/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.LinearAlgebra.Matrix.Block
import SkewRestorationClock.Windows.BordersBoard

/-!
# Exact sign on the retained border matrix

The determinant calculation for `eq:borders` in «Whole components and the two end windows»:
the extreme entry has coefficient `(-1)^r * f^r`, and setting `f` to zero gives the product of
the diagonal entries with the same sign normalization.
-/

namespace SkewRestorationClock.Windows

open Matrix

variable {R S : Type*} [CommRing R] [CommRing S] {r : ℕ}

/-- In the retained matrix the extreme entry has cofactor `(-1)^r * f^r`. -/
theorem retained_corner_coefficient (Q : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (f t : R)
    (hzero : ∀ i j : Fin (r + 1), (i : ℕ) + 1 < j → Q i j = 0)
    (hf : ∀ i : Fin r, Q i.castSucc i.succ = f) :
    (Q.updateRow (Fin.last r) (Q (Fin.last r) + Pi.single 0 t)).det =
      Q.det + (-1) ^ r * f ^ r * t := by
  classical
  rw [Matrix.det_updateRow_add, Matrix.updateRow_eq_self]
  congr 1
  let B := Q.updateRow (Fin.last r) (Pi.single 0 t)
  change B.det = _
  rw [Matrix.det_succ_row B (Fin.last r), Finset.sum_eq_single 0]
  · have htri : (B.submatrix Fin.castSucc Fin.succ).IsLowerTriangular := by
      intro i j hij
      have hi : i.castSucc ≠ Fin.last r := Fin.castSucc_ne_last i
      simpa [B, hi] using hzero i.castSucc j.succ (by simpa using hij)
    have hd : ∀ i : Fin r, B i.castSucc i.succ = f := by
      intro i
      simpa [B, Fin.castSucc_ne_last i] using hf i
    simp only [Fin.val_last, Fin.val_zero, Nat.add_zero, Fin.succAbove_last, Fin.succAbove_zero,
      Matrix.det_of_isLowerTriangular _ htri, Matrix.submatrix_apply, hd, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, B, Matrix.updateRow_self, Pi.single_eq_same]
    ring
  · intro j _ hj
    simp [B, Pi.single_eq_of_ne hj]
  · simp

/-- After reduction on the selected prime, the normalized determinant is the signed product of
its reduced border monics. -/
theorem retained_border_product (Q : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (f : R)
    (hzero : ∀ i j : Fin (r + 1), (i : ℕ) + 1 < j → Q i j = 0)
    (hf : ∀ i : Fin r, Q i.castSucc i.succ = f) (reduce : R →+* S) (hreduced : reduce f = 0) :
    reduce ((-1) ^ r * Q.det) = (-1) ^ r * ∏ i, reduce (Q i i) := by
  classical
  have htri : (Q.map reduce).IsLowerTriangular := by
    intro i j hij
    have hij' : (i : ℕ) < j := hij
    by_cases h : (i : ℕ) + 1 < j
    · simp [hzero i j h]
    · have hji : (j : ℕ) = (i : ℕ) + 1 := by omega
      have hi : (i : ℕ) < r := by have := j.isLt; omega
      let k : Fin r := ⟨i, hi⟩
      have hk : k.castSucc = i := rfl
      have hk' : k.succ = j := Fin.ext hji.symm
      simpa [hk, hk'] using congrArg reduce (hf k) |>.trans hreduced
  rw [map_mul, map_pow, map_neg, map_one, RingHom.map_det, RingHom.mapMatrix_apply,
    Matrix.det_of_isLowerTriangular _ htri]
  rfl

/-- The parent Schur complement of a retained matrix. Its proper block deletes the last row
and the first column. -/
noncomputable def retainedParentMonic {K : Type*} [Field K]
    (Q : Matrix (Fin (r + 1)) (Fin (r + 1)) K) : K :=
  Q (Fin.last r) 0 - (fun j : Fin r => Q (Fin.last r) j.succ) ⬝ᵥ
    ((Q.submatrix Fin.castSucc Fin.succ)⁻¹ *ᵥ fun i : Fin r => Q i.castSucc 0)

/-- The sign-normalized determinant represents `f^r χ_parent` away from the prime. -/
theorem retained_parent_numerator {K : Type*} [Field K]
    (Q : Matrix (Fin (r + 1)) (Fin (r + 1)) K) {f : K} (hf0 : f ≠ 0)
    (hzero : ∀ i j : Fin (r + 1), (i : ℕ) + 1 < j → Q i j = 0)
    (hf : ∀ i : Fin r, Q i.castSucc i.succ = f) :
    f ^ r * retainedParentMonic Q = (-1) ^ r * Q.det := by
  classical
  let F := Q.submatrix (finRotate (r + 1)).symm (finRotate (r + 1))
  have hr (i : Fin r) : (finRotate (r + 1)).symm i.succ = i.castSucc := by
    rw [Equiv.symm_apply_eq, finRotate_apply, Fin.coeSucc_eq_succ]
  have h0 : (finRotate (r + 1)).symm 0 = Fin.last r := by
    rw [Equiv.symm_apply_eq, finRotate_last]
  have hc (i : Fin r) : finRotate (r + 1) i.castSucc = i.succ := by
    rw [finRotate_apply, Fin.coeSucc_eq_succ]
  have hP : F.submatrix Fin.succ Fin.castSucc = Q.submatrix Fin.castSucc Fin.succ := by
    ext i j
    simp [F, hr i, hc j]
  have htri : (Q.submatrix Fin.castSucc Fin.succ).IsLowerTriangular := by
    intro i j hij
    exact hzero i.castSucc j.succ (by simpa using hij)
  have hp : (F.submatrix Fin.succ Fin.castSucc).det = f ^ r := by
    rw [hP, Matrix.det_of_isLowerTriangular _ htri]
    simp [hf]
  have hD := Operators.det_bordered F (by rw [hp]; exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ hf0))
  have hrot : F.det = Q.det := det_rot Q
  have hnorm : Q.det = (-1) ^ r * f ^ r * retainedParentMonic Q := by
    rw [hrot, hp, hP] at hD
    simpa [retainedParentMonic, F, h0, hr, hc, finRotate_last] using hD
  rw [hnorm, ← mul_assoc, ← mul_assoc, ← mul_pow]
  simp

end SkewRestorationClock.Windows
