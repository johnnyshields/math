-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/HessenbergRecurrence.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/HessenbergRecurrence.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/HessenbergRecurrence.lean (dependency closure of the cell admission)
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Determinant of an upper Hessenberg matrix by its last column

Supports `eq:cell-coarsenings` in `shields-2026-skew-ribbon-period.tex`, section "Integral cuts
with a cell-only proper interior" (`app:cell-cut`, `thm:cell-cut`).

For an upper Hessenberg array `a` (`a i j = 0` when `j + 1 < i`) and an arbitrary last column `v`,
the `(n+1) × (n+1)` determinant is
`∑_{i ≤ n} (-1)^{n-i} v_i (∏_{k=i}^{n-1} a_{k+1,k}) D_i`, where `D_i` is the leading `i × i`
determinant.  Iterating gives the interval-cycle expansion over consecutive blocks.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset

section

variable {R : Type*} [CommRing R]

/-- The leading `i × i` determinant of the array `a`. -/
def leadDet (a : ℕ → ℕ → R) (i : ℕ) : R :=
  (Matrix.of fun r c : Fin i => a r c).det

/-- The `(n+1) × (n+1)` array `a` with last column replaced by `v`. -/
def hessMat (a : ℕ → ℕ → R) (v : ℕ → R) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun r c => if (c : ℕ) = n then v r else a r c

theorem leadDet_zero (a : ℕ → ℕ → R) : leadDet a 0 = 1 := by
  simp [leadDet]

/-- Expansion of a Hessenberg determinant along its last column. -/
theorem det_hessMat (a : ℕ → ℕ → R) (v : ℕ → R) (hH : ∀ i j, j + 1 < i → a i j = 0) (n : ℕ) :
    (hessMat a v n).det =
      ∑ i ∈ range (n + 1), (-1 : R) ^ (n - i) * v i * (∏ k ∈ Ico i n, a (k + 1) k) *
        leadDet a i := by
  induction n with
  | zero =>
    simp [hessMat, leadDet_zero, Matrix.det_unique]
  | succ n ih =>
    rw [Matrix.det_succ_row _ (Fin.last (n + 1)), Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hz : ∀ j : Fin n, (-1 : R) ^ ((Fin.last (n + 1) : ℕ) + ((j.castSucc.castSucc : Fin (n + 2)) : ℕ)) *
        hessMat a v (n + 1) (Fin.last (n + 1)) (j.castSucc.castSucc) *
        ((hessMat a v (n + 1)).submatrix (Fin.last (n + 1)).succAbove
          (j.castSucc.castSucc).succAbove).det = 0 := by
      intro j
      have : hessMat a v (n + 1) (Fin.last (n + 1)) (j.castSucc.castSucc) = 0 := by
        simp only [hessMat, Matrix.of_apply, Fin.val_last, Fin.val_castSucc]
        rw [if_neg (by have := j.isLt; omega)]
        exact hH _ _ (by have := j.isLt; omega)
      rw [this]; simp
    rw [Finset.sum_eq_zero (fun j _ => hz j), zero_add]
    have hA : (hessMat a v (n + 1)).submatrix (Fin.last (n + 1)).succAbove
        (Fin.last (n + 1)).succAbove = Matrix.of fun r c : Fin (n + 1) => a r c := by
      ext r c
      simp [hessMat, Fin.succAbove_last]
      intro h; have := c.isLt; omega
    have hB : (hessMat a v (n + 1)).submatrix (Fin.last (n + 1)).succAbove
        (Fin.last n).castSucc.succAbove = hessMat a v n := by
      ext r c
      simp only [Matrix.submatrix_apply, hessMat, Matrix.of_apply, Fin.succAbove_last]
      have key : (((Fin.last n).castSucc.succAbove c : Fin (n + 2)) : ℕ) =
          if (c : ℕ) < n then (c : ℕ) else (c : ℕ) + 1 := by
        unfold Fin.succAbove
        split_ifs <;> simp [Fin.lt_def] at * <;> omega
      have hr : ((r.castSucc : Fin (n + 2)) : ℕ) = r := by simp
      rw [hr, key]
      by_cases hc : (c : ℕ) < n
      · rw [if_pos hc, if_neg (by omega), if_neg (by omega)]
      · have hcn : (c : ℕ) = n := by have := c.isLt; omega
        rw [if_neg hc, if_pos (by omega), if_pos hcn]
    have e1 : hessMat a v (n + 1) (Fin.last (n + 1)) (Fin.last n).castSucc = a (n + 1) n := by
      simp [hessMat]
    have e2 : hessMat a v (n + 1) (Fin.last (n + 1)) (Fin.last (n + 1)) = v (n + 1) := by
      simp [hessMat]
    rw [hB, hA, e1, e2, ih, Finset.sum_range_succ _ (n + 1)]
    have hs : (-1 : R) ^ ((Fin.last (n + 1) : ℕ) + ((Fin.last n).castSucc : ℕ)) = -1 := by
      simp only [Fin.val_last, Fin.val_castSucc]
      rw [show n + 1 + n = 2 * n + 1 by ring, pow_succ, pow_mul]; simp
    have hs2 : (-1 : R) ^ ((Fin.last (n + 1) : ℕ) + ((Fin.last (n + 1)) : ℕ)) = 1 := by
      simp only [Fin.val_last]
      rw [← two_mul, pow_mul]; simp
    rw [hs, hs2, Finset.mul_sum]
    have : ∀ i ∈ range (n + 1), -1 * a (n + 1) n * ((-1 : R) ^ (n - i) * v i *
        (∏ k ∈ Ico i n, a (k + 1) k) * leadDet a i) =
        (-1 : R) ^ (n + 1 - i) * v i * (∏ k ∈ Ico i (n + 1), a (k + 1) k) * leadDet a i := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [Finset.prod_Ico_succ_top (by omega), show n + 1 - i = (n - i) + 1 by omega, pow_succ]
      ring
    rw [Finset.sum_congr rfl this]
    have hn : n + 1 - (n + 1) = 0 := by omega
    simp only [hn, pow_zero, Finset.Ico_self, Finset.prod_empty, mul_one, one_mul]
    simp only [leadDet]
end

end SkewRibbonPeriod
