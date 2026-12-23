/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2HeadDevSingle.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2NativePairBranchA
import SkewRestorationClock.Compensation.Comp2PhysicalBridge

/-!
# The deviation of a single-cell head vanishes

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`, the exact projections `A + X_i`, `B - X_i` with `X_i[0, w] = 0`; and
`lem:include`, `B - A = e f`) for a head whose window is a single cell.

If the first window of the board has no input flag below `w` and the window at `j p` has the one
entry `L[0, w] = h_w^{-1}`, then the difference of the two window blocks is
`U ⊗ (h_w^{-1} e_w)` with `U` the coefficient vector of the exterior gauge (`window_diff_eq`),
because `coeff_n U = [n = 0] - L[n, w] h_w` (`coeff_unitU_single_input`).  Multiplying by
`M_{1/U}` on the left turns `U` into `e_0`, so `B_j - B_0 = e ⊗ f` and the deviation is zero
(`headDev_zero_of_single_cell`).

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewRestorationClock.Operators SkewRestorationClock.Cell SkewRestorationClock.Domino
  PowerSeries

section Single

variable {M : ℕ} {L : Matrix (Fin (M + 1)) (Fin (M + 1)) LambdaField}

/-- **The coefficients of the exterior gauge of a board with no input flag below `w`.** -/
theorem coeff_unitU_single_input {w : ℕ} (hwM : w ≤ M) (hc1 : IsCut L (w + 1))
    (hI : ∀ x y : Fin (M + 1), (x : ℕ) ≤ w → (y : ℕ) < w → L x y = 0) {n : ℕ} (hn : n ≤ w) :
    coeff n (unitU M L jtSeries) = coeff n (1 : LambdaField⟦X⟧) -
      L ⟨n, by omega⟩ ⟨w, by omega⟩ * coeff w jtSeries := by
  have hn1 : n < M + 1 := by omega
  have hcoef : coeff n (unitU M L jtSeries) =
      coeff n (1 : LambdaField⟦X⟧) -
        ∑ j : Fin (M + 1), L ⟨n, hn1⟩ j * coeff (j : ℕ) jtSeries := by
    unfold unitU
    rw [map_sub, coeff_ofVec_of_lt _ hn1]
    simp [Matrix.mulVec, dotProduct, coeffVec]
  rw [hcoef]
  congr 1
  rw [Finset.sum_eq_single (⟨w, by omega⟩ : Fin (M + 1))]
  · intro j _ hj
    have hjw : (j : ℕ) ≠ w := fun h => hj (Fin.ext h)
    by_cases hlt : (j : ℕ) < w
    · rw [hI ⟨n, hn1⟩ j hn hlt, zero_mul]
    · have h1 := hc1 n j (by omega) (by omega)
      have h2 := ext_fin L ⟨n, hn1⟩ j
      rw [show ((⟨n, hn1⟩ : Fin (M + 1)) : ℕ) = n from rfl, h1] at h2
      rw [← h2, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **The difference of the two window blocks is the gauge column times a row.** -/
theorem window_diff_eq {w a : ℕ} (hwM : w ≤ M) (hwin : a + (w + 1) ≤ M + 1)
    (hc1 : IsCut L (w + 1)) (hI : ∀ x y : Fin (M + 1), (x : ℕ) ≤ w → (y : ℕ) < w → L x y = 0)
    (hcne : coeff w jtSeries ≠ 0)
    (hLj : ∀ i j : Fin (w + 1), blk L a a (w + 1) i j =
      if i = 0 ∧ j = Fin.last w then (coeff w jtSeries)⁻¹ else 0) :
    blk L a a (w + 1) - blk L 0 0 (w + 1) =
      Matrix.vecMulVec (coeffVec w (unitU M L jtSeries))
        (fun j => if j = Fin.last w then (coeff w jtSeries)⁻¹ else 0) := by
  have hw0 : 0 + (w + 1) ≤ M + 1 := by omega
  ext i j
  rw [Matrix.sub_apply, hLj, blk_apply_win L hw0 i j]
  have hE : winEmb 0 w hw0 i = ⟨i, by omega⟩ := Fin.ext (by simp [winEmb])
  have hE' : winEmb 0 w hw0 j = ⟨j, by omega⟩ := Fin.ext (by simp [winEmb])
  rw [hE, hE']
  simp only [Matrix.vecMulVec_apply, coeffVec_apply]
  by_cases hj : j = Fin.last w
  · subst hj
    have hu := coeff_unitU_single_input hwM hc1 hI (n := (i : ℕ)) (by have := i.isLt; omega)
    have hjv : (⟨(Fin.last w : Fin (w + 1)), by omega⟩ : Fin (M + 1)) = ⟨w, by omega⟩ :=
      Fin.ext (by simp)
    rw [hjv]
    rw [hu]
    by_cases hi : i = 0
    · subst hi
      simp only [and_self, ↓reduceIte, Fin.val_zero, coeff_one]
      field_simp
      try ring
    · have hi' : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
      simp only [hi, false_and, ↓reduceIte, coeff_one, hi']
      field_simp
      try ring
  · have hjlt : (j : ℕ) < w := by
      have := j.isLt
      have hne : (j : ℕ) ≠ w := fun h => hj (Fin.ext h)
      omega
    rw [hI ⟨i, by have := i.isLt; omega⟩ ⟨j, by have := j.isLt; omega⟩
      (by show (i : ℕ) ≤ w; have := i.isLt; omega) hjlt]
    simp [hj]

/-- **A single-cell head has zero deviation.**  `L` is a padded inverse with column `0` omitted, the
cut after the first window, no input flag below `w` in the first window, and the window at `j p` has
the single entry `h_w^{-1}` at `(0, w)`. -/
theorem headDev_zero_of_single_cell {w p j : ℕ} {C I : Finset (Fin (M + 1))}
    (hL : IsPaddedInverse (mulMat M jtSeries) L C I) (h0 : (0 : Fin (M + 1)) ∉ C)
    (hwM : w ≤ M) (hwin : j * p + (w + 1) ≤ M + 1) (hc1 : IsCut L (w + 1))
    (hca : IsCut L (j * p)) (hcb : IsCut L (j * p + (w + 1)))
    (hI : ∀ x y : Fin (M + 1), (x : ℕ) ≤ w → (y : ℕ) < w → L x y = 0)
    (hcne : coeff w jtSeries ≠ 0)
    (hLj : ∀ i k : Fin (w + 1), blk L (j * p) (j * p) (w + 1) i k =
      if i = 0 ∧ k = Fin.last w then (coeff w jtSeries)⁻¹ else 0) :
    headDev L p w j = 0 := by
  have hw0 : 0 + (w + 1) ≤ M + 1 := by omega
  have hU : constantCoeff (unitU M L jtSeries) ≠ 0 := by
    rw [unitU_const hL h0]; exact one_ne_zero
  have hB := blk_projOpOf L jtSeries (unitU M L jtSeries) (a := j * p) (w := w) hwin hca hcb
  have hA := blk_projOpOf L jtSeries (unitU M L jtSeries) (a := 0) (w := w) hw0
    (Operators.isCut_zero _) (by rw [zero_add]; exact hc1)
  have hB' : blk (projOp M L jtSeries) (j * p) (j * p) (w + 1) =
      mulMat w (unitU M L jtSeries)⁻¹ * blk L (j * p) (j * p) (w + 1) *
        mulMat w (jtSeries * unitU M L jtSeries) := hB
  have hA' : blk (projOp M L jtSeries) 0 0 (w + 1) =
      mulMat w (unitU M L jtSeries)⁻¹ * blk L 0 0 (w + 1) *
        mulMat w (jtSeries * unitU M L jtSeries) := hA
  have hD := window_diff_eq hwM hwin hc1 hI hcne hLj
  refine headDev_zero_of_rank_one L p w j
    (Matrix.vecMul (fun j => if j = Fin.last w then (coeff w jtSeries)⁻¹ else 0)
      (mulMat w (jtSeries * unitU M L jtSeries))) ?_
  rw [hB', hA', ← Matrix.sub_mul, ← Matrix.mul_sub, hD, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, mulMat_mulVec, PowerSeries.inv_mul_cancel _ hU]

end Single

end SkewRestorationClock.Compensation
