/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairX1.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2AdmitX1

/-!
# `X_1 = 0` at the first head of the `N = 20` mate

`prop:admission`, «Two free first heads»: `B_1^+ = A_+ + e f_1^+ + X_1`, `e_0^t X_1 = 0`.  At the
mate `pairMate` (`p = 3`, `w = 2`) the proper padded inverse `L` has, in the windows `[0, 2]` and
`[3, 5]`, one entry each: `y = L[1, 2]` and `x = L[3, 5]`, with `y h_1 = 1` and `x h_2 = 1` (left
inverse identities; the cuts at `3` and `6`).  The unit is `U = 1 - y h_2 z + 0 z^2 + ...`, so
`1/U = 1 + y h_2 z + (y h_2)^2 z^2 + ...` through degree `2`, and the two heads are
`mulMat (1/U) (x E_{02}) mulMat V` and `mulMat (1/U) (y E_{12}) mulMat V`: the rows `1, 2` agree
because `x y h_2 = y`.

* `pairMate_x1_zero`: `B_1^+ - A_+ = e ⊗ (B_1^+)_0`, i.e. `X_1 = 0`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words Matrix PowerSeries

theorem pairMate_memC (k : Fin (Prof.span pairMate + 1)) :
    k ∈ Finset.univ.image (Prof.properCol pairMate) ↔ (k : ℕ) ∈ profCols pairMate :=
  (mem_image_col pairMate k).trans (mem_profCols_iff pairMate k).symm

theorem pairMate_memR (k : Fin (Prof.span pairMate + 1)) :
    k ∈ Finset.univ.image (Prof.properRow pairMate) ↔ (k : ℕ) ∈ profRows pairMate :=
  (mem_image_row pairMate k).trans (mem_profRows_iff pairMate k).symm

theorem ext_row_zero {k : ℕ} (l : ℕ) (hk : k ∉ profCols pairMate) :
    Operators.ext (Prof.properPaddedInverse pairMate) k l = 0 := by
  unfold Operators.ext
  split_ifs with h
  · exact (Prof.isPaddedInverse_properPaddedInverse pairMate).row_eq_zero _
      (fun hm => hk ((pairMate_memC _).1 hm)) _
  · rfl

theorem ext_col_zero (k : ℕ) {l : ℕ} (hl : l ∉ profRows pairMate) :
    Operators.ext (Prof.properPaddedInverse pairMate) k l = 0 := by
  unfold Operators.ext
  split_ifs with h
  · exact (Prof.isPaddedInverse_properPaddedInverse pairMate).col_eq_zero _ _
      (fun hm => hl ((pairMate_memR _).1 hm))
  · rfl

/-- **The diagonal entry of the padded inverse at a one-row component**: `L[c, r] h_{r - c} = 1`. -/
theorem left_diag {c r cut : ℕ} (hc : c ∈ profCols pairMate) (hr : r ∈ profRows pairMate)
    (hcr : c ≤ r) (hcut : IsCut (Prof.properPaddedInverse pairMate) cut) (hck : c < cut)
    (hlow : ∀ i ∈ profRows pairMate, i ≠ r → i < c ∨ cut ≤ i) :
    Operators.ext (Prof.properPaddedInverse pairMate) c r * coeff (r - c) jtSeries = 1 := by
  have hL := Prof.isPaddedInverse_properPaddedInverse pairMate
  have hcl := cols_lt_span pairMate hc
  have hrl := rows_lt_span pairMate hr
  set cF : Fin (Prof.span pairMate + 1) := ⟨c, by omega⟩ with hcF
  set rF : Fin (Prof.span pairMate + 1) := ⟨r, by omega⟩ with hrF
  have hcC : cF ∈ Finset.univ.image (Prof.properCol pairMate) := (pairMate_memC cF).2 hc
  have hrI : rF ∈ Finset.univ.image (Prof.properRow pairMate) := (pairMate_memR rF).2 hr
  have key := hL.left cF hcC cF hcC
  rw [if_pos rfl, Finset.sum_eq_single rF] at key
  · have e1 : Operators.ext (Prof.properPaddedInverse pairMate) c r =
        Prof.properPaddedInverse pairMate cF rF := by
      unfold Operators.ext
      rw [dif_pos ⟨by omega, by omega⟩]
    have e2 : mulMat (Prof.span pairMate) jtSeries rF cF = coeff (r - c) jtSeries := by
      simp only [mulMat, Matrix.of_apply, hrF, hcF]
      rw [if_pos hcr]
    rw [e1, ← e2]; exact key
  · intro i hiI hir
    have hiR := (pairMate_memR i).1 hiI
    have hne : (i : ℕ) ≠ r := fun h => hir (Fin.ext (by simpa [hrF] using h))
    rcases hlow i hiR hne with h | h
    · have : ¬ (cF : ℕ) ≤ (i : ℕ) := by simp [hcF]; omega
      simp only [mulMat, Matrix.of_apply, if_neg this, mul_zero]
    · have := hcut c i hck h
      simp only [Operators.ext] at this
      rw [dif_pos ⟨by omega, i.2⟩] at this
      simp only [mul_eq_zero]
      left; simpa using this
  · intro h; exact absurd hrI h

/-- The two diagonal entries of the padded inverse of the mate in the windows `[3, 5]`, `[1, 2]`. -/
theorem pairMate_x_mul : Operators.ext (Prof.properPaddedInverse pairMate) 3 5 *
    coeff 2 (jtSeries : PowerSeries LambdaField) = 1 := by
  have := left_diag (c := 3) (r := 5) (cut := 6) (by simp [pairMate_cols]) (by simp [pairMate_rows])
    (by norm_num) pairG_cut6 (by norm_num) (by
      intro i hi hne
      rw [pairMate_rows] at hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      omega)
  simpa using this

theorem pairMate_y_mul : Operators.ext (Prof.properPaddedInverse pairMate) 1 2 *
    coeff 1 (jtSeries : PowerSeries LambdaField) = 1 := by
  have c3 := pairG_boardCuts.1
  have := left_diag (c := 1) (r := 2) (cut := 3) (by simp [pairMate_cols]) (by simp [pairMate_rows])
    (by norm_num) c3 (by norm_num) (by
      intro i hi hne
      rw [pairMate_rows] at hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      omega)
  simpa using this

/-- The window block of `L` at `[3, 5]`. -/
theorem blkL3 (i j : Fin 3) : Operators.blk (Prof.properPaddedInverse pairMate) 3 3 (2 + 1) i j =
    if (i : ℕ) = 0 ∧ (j : ℕ) = 2 then
      Operators.ext (Prof.properPaddedInverse pairMate) 3 5 else 0 := by
  simp only [Operators.blk, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp [ext_row_zero, ext_col_zero, pairMate_rows, pairMate_cols]

/-- The window block of `L` at `[0, 2]`. -/
theorem blkL0 (i j : Fin 3) : Operators.blk (Prof.properPaddedInverse pairMate) 0 0 (2 + 1) i j =
    if (i : ℕ) = 1 ∧ (j : ℕ) = 2 then
      Operators.ext (Prof.properPaddedInverse pairMate) 1 2 else 0 := by
  simp only [Operators.blk, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp [ext_row_zero, ext_col_zero, pairMate_rows, pairMate_cols]

theorem unitU_coeff_eq (n : ℕ) (hn : n < Prof.span pairMate + 1) :
    coeff n (unitU (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries) =
      (if n = 0 then 1 else 0) - ∑ j : Fin (Prof.span pairMate + 1),
        Prof.properPaddedInverse pairMate ⟨n, hn⟩ j * coeff (j : ℕ) jtSeries := by
  unfold unitU
  rw [map_sub, coeff_one, coeff_ofVec_of_lt _ hn]
  simp [Matrix.mulVec, dotProduct]

/-- **The unit `U = 1 - y h_2 z + 0 z^2 + ...` of the mate board.** -/
theorem pairMate_U_coeffs :
    coeff 0 (unitU (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries) = 1 ∧
    coeff 1 (unitU (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries) =
      -(Operators.ext (Prof.properPaddedInverse pairMate) 1 2 * coeff 2 jtSeries) ∧
    coeff 2 (unitU (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries) = 0 := by
  have hsp : Prof.span pairMate = 20 := pairMate_span
  have c3 := pairG_boardCuts.1
  have rowzero : ∀ (n : ℕ) (hn : n < Prof.span pairMate + 1), n ∉ profCols pairMate →
      ∑ j : Fin (Prof.span pairMate + 1),
        Prof.properPaddedInverse pairMate ⟨n, hn⟩ j * coeff (j : ℕ) jtSeries = 0 := by
    intro n hn hnc
    refine Finset.sum_eq_zero fun j _ => ?_
    have := ext_row_zero (l := j) hnc
    simp only [Operators.ext] at this
    rw [dif_pos ⟨hn, j.2⟩] at this
    rw [this, zero_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [unitU_coeff_eq 0 (by omega), rowzero 0 (by omega) (by simp [pairMate_cols])]; simp
  · rw [unitU_coeff_eq 1 (by omega)]
    rw [Finset.sum_eq_single (⟨2, by omega⟩ : Fin (Prof.span pairMate + 1))]
    · have e : Prof.properPaddedInverse pairMate ⟨1, by omega⟩ ⟨2, by omega⟩ =
          Operators.ext (Prof.properPaddedInverse pairMate) 1 2 := by
        simp only [Operators.ext]; rw [dif_pos ⟨by omega, by omega⟩]
      simp [e]
    · intro j _ hj
      by_cases hjR : (j : ℕ) ∈ profRows pairMate
      · have h5 : 3 ≤ (j : ℕ) := by
          have h2 : (j : ℕ) ≠ 2 := fun h => hj (Fin.ext h)
          rw [pairMate_rows] at hjR
          simp only [Finset.mem_insert, Finset.mem_singleton] at hjR
          omega
        have := c3 1 j (by norm_num) h5
        simp only [Operators.ext] at this
        rw [dif_pos ⟨by omega, j.2⟩] at this
        rw [show Prof.properPaddedInverse pairMate ⟨1, by omega⟩ j = 0 from by simpa using this,
          zero_mul]
      · have := ext_col_zero 1 hjR
        simp only [Operators.ext] at this
        rw [dif_pos ⟨by omega, j.2⟩] at this
        rw [show Prof.properPaddedInverse pairMate ⟨1, by omega⟩ j = 0 from by simpa using this,
          zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [unitU_coeff_eq 2 (by omega), rowzero 2 (by omega) (by simp [pairMate_cols])]; simp

/-- **The inverse of the unit through degree `2`**: `1/U = 1 + q z + q^2 z^2 + ...`, `q = y h_2`. -/
theorem pairMate_Uinv_coeffs :
    coeff 0 (unitU (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries)⁻¹ = 1 ∧
    coeff 1 (unitU (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries)⁻¹ =
      Operators.ext (Prof.properPaddedInverse pairMate) 1 2 * coeff 2 jtSeries ∧
    coeff 2 (unitU (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries)⁻¹ =
      (Operators.ext (Prof.properPaddedInverse pairMate) 1 2 * coeff 2 jtSeries) ^ 2 := by
  obtain ⟨u0, u1, u2⟩ := pairMate_U_coeffs
  set U := unitU (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries with hU
  have hc : constantCoeff U ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, u0]; exact one_ne_zero
  have hinv : U * U⁻¹ = 1 := PowerSeries.mul_inv_cancel U hc
  have e0 := congrArg (coeff 0) hinv
  have e1 := congrArg (coeff 1) hinv
  have e2 := congrArg (coeff 2) hinv
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_one] at e0 e1 e2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at e0 e1 e2
  simp only [coeff_one, if_true] at e0 e1 e2
  norm_num at e0 e1 e2
  have hcc : constantCoeff U = 1 := by rw [← coeff_zero_eq_constantCoeff_apply]; exact u0
  rw [hcc] at e1 e2
  rw [u2] at e2
  simp only [inv_one, one_mul, mul_one, mul_zero, add_zero] at e1 e2
  have h1 : coeff 1 U⁻¹ = -coeff 1 U := by linear_combination e1
  refine ⟨?_, ?_, ?_⟩
  · rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_inv, hcc, inv_one]
  · rw [h1, u1, neg_neg]
  · have h2 : coeff 2 U⁻¹ = -(coeff 1 U * coeff 1 U⁻¹) := by linear_combination e2
    rw [h2, h1, u1]; ring

/-- **`X_1 = 0` at the first internal head of the mate**: the plus heads at the windows `3` and `0`
differ by a first row. -/
theorem pairMate_x1_zero :
    Operators.blk (projOp (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries)
        3 3 (2 + 1) -
      Operators.blk (projOp (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries)
        0 0 (2 + 1) =
      Matrix.vecMulVec (coeffVec 2 (1 : LambdaField⟦X⟧))
        (Operators.blk
          (projOp (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries) 3 3 (2 + 1)
          0) := by
  have hsp : Prof.span pairMate = 20 := pairMate_span
  obtain ⟨c0, c1, c2⟩ := pairMate_Uinv_coeffs
  have hx := pairMate_x_mul
  have hy := pairMate_y_mul
  have cut3 := pairG_boardCuts.1
  have cut6 : IsCut (Prof.properPaddedInverse pairMate) (3 + (2 + 1)) := pairG_cut6
  have cut3' : IsCut (Prof.properPaddedInverse pairMate) (0 + (2 + 1)) := cut3
  have hB := blk_projOpOf (Prof.properPaddedInverse pairMate) jtSeries
    (unitU (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries) (a := 3) (w := 2)
    (by omega) cut3 cut6
  have hA := blk_projOpOf (Prof.properPaddedInverse pairMate) jtSeries
    (unitU (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries) (a := 0) (w := 2)
    (by omega) (isCut_zero _) cut3'
  have hB' : Operators.blk (projOp (Prof.span pairMate) (Prof.properPaddedInverse pairMate)
        jtSeries) 3 3 (2 + 1) =
      mulMat 2 (unitU (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries)⁻¹ *
        Operators.blk (Prof.properPaddedInverse pairMate) 3 3 (2 + 1) *
      mulMat 2 (jtSeries * unitU (Prof.span pairMate) (Prof.properPaddedInverse pairMate)
        jtSeries) := hB
  have hA' : Operators.blk (projOp (Prof.span pairMate) (Prof.properPaddedInverse pairMate)
        jtSeries) 0 0 (2 + 1) =
      mulMat 2 (unitU (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries)⁻¹ *
        Operators.blk (Prof.properPaddedInverse pairMate) 0 0 (2 + 1) *
      mulMat 2 (jtSeries * unitU (Prof.span pairMate) (Prof.properPaddedInverse pairMate)
        jtSeries) := hA
  rw [hB', hA']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, mulMat, blkL3, blkL0, Matrix.vecMulVec, coeffVec,
      c0, c1, c2, Matrix.sub_apply]
  all_goals grind

/-- **The admission test at the pair's first head, by the general chain with no hypothesis**:
`X_1 = 0` (`pairMate_x1_zero`) and `eq:free-first` (`pair_hfree`) give
`π (A_+ - T_+)|_{R_0} = 0`, hence the inclusion of the terminal support pair of the cell
`[6, 11]` in its initial pair. -/
theorem pair_terminalInInitial : TerminalInInitial 3 2 pairCell.cells :=
  pair_terminalInInitial_of_x1 pairMate_x1_zero

/-- The same inclusion decided directly on the flags (`Comp2PairCovered`): the two routes agree. -/
theorem pair_terminalInInitial_decided : TerminalInInitial 3 2 pairCell.cells := by
  obtain ⟨-, -, hT, -⟩ := Ribbon.pairMate_words_checks
  exact Ribbon.terminalInInitial_of_mate_words pairMate (d := 6) (b := 11) (p := 3) (w := 2)
    pairMate_comp1 (by norm_num) hT

end SkewRestorationClock.Cell
