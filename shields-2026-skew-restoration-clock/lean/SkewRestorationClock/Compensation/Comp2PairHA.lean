/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Compensation.Comp2PairCellRead

/-!
# The proper head of the cell `[6, 11]` is the initial head of the `N = 20` mate

`lem:windows`, `lem:cell-blocks`: the principal block of `properP` (the proper projection of the
cell with the gauges of the board) at the start `g = 6` equals the principal block of `projOp` at
`0`.

* `pairMate_row7_eq9`, `pairMate_row7_eq7`: the left inverse identities of the row `7` of the board.
* `pairMate_compInv_7_9`, `pairMate_compInv_7_8`: `compInv[7, 9] = 0` and `compInv[7, 8] = L[1, 2]`.
* `compInv_row7`, `T1CI_entry`: only the row `7` of the inverse of the cell enters the rows
  `6, 7, 8` of the proper projection.
* `pairMate_properP_head_eq_A`: the proper block at `g = 6` is the initial block of `projOp`.
* `pairMate_headDev_two`: `X_2 = 0` at the first start of the mate.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Domino Matrix PowerSeries

/-- **The left inverse identity at the row `r ∈ {6, 7}` and the column `c'`.** -/
theorem pairMate_rowr_sum (r c' : ℕ) (hr : r ∈ profCols pairMate) (hr6 : 6 ≤ r) (hr7 : r ≤ 7)
    (hc' : c' ∈ profCols pairMate) (h6 : 6 ≤ c') (h9 : c' ≤ 9) :
    Operators.ext (Prof.properPaddedInverse pairMate) r 8 *
          (if c' ≤ 8 then coeff (8 - c') jtSeries else 0) +
      (Operators.ext (Prof.properPaddedInverse pairMate) r 9 *
          (if c' ≤ 9 then coeff (9 - c') jtSeries else 0) +
        Operators.ext (Prof.properPaddedInverse pairMate) r 11 *
          (if c' ≤ 11 then coeff (11 - c') jtSeries else 0)) =
      if r = c' then 1 else 0 := by
  have hsp : Prof.span pairMate = 20 := pairMate_span
  have hL := Prof.isPaddedInverse_properPaddedInverse pairMate
  have c12 := pairMate_cut12
  set f8 : Fin (Prof.span pairMate + 1) := ⟨8, by omega⟩ with hf8
  set f9 : Fin (Prof.span pairMate + 1) := ⟨9, by omega⟩ with hf9
  set f11 : Fin (Prof.span pairMate + 1) := ⟨11, by omega⟩ with hf11
  set cr : Fin (Prof.span pairMate + 1) := ⟨r, by omega⟩ with hcr
  set cc : Fin (Prof.span pairMate + 1) := ⟨c', by omega⟩ with hcc
  have hrC : cr ∈ Finset.univ.image (Prof.properCol pairMate) := by
    rw [pairMate_memC]; exact hr
  have hccC : cc ∈ Finset.univ.image (Prof.properCol pairMate) := by
    rw [pairMate_memC]; exact hc'
  have key := hL.left cr hrC cc hccC
  have hsub : ({f8, f9, f11} : Finset (Fin (Prof.span pairMate + 1))) ⊆
      Finset.univ.image (Prof.properRow pairMate) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [pairMate_memR]
    rcases hi with rfl | rfl | rfl <;> simp [hf8, hf9, hf11, pairMate_rows]
  have hz : ∀ i ∈ Finset.univ.image (Prof.properRow pairMate),
      i ∉ ({f8, f9, f11} : Finset (Fin (Prof.span pairMate + 1))) →
      Prof.properPaddedInverse pairMate cr i * mulMat (Prof.span pairMate) jtSeries i cc = 0 := by
    intro i hiI hiS
    have hiR := (pairMate_memR i).1 hiI
    rw [pairMate_rows] at hiR
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiR hiS
    have hn8 : (i : ℕ) ≠ 8 := fun h => hiS (Or.inl (Fin.ext (by simp [hf8, h])))
    have hn9 : (i : ℕ) ≠ 9 := fun h => hiS (Or.inr (Or.inl (Fin.ext (by simp [hf9, h]))))
    have hn11 : (i : ℕ) ≠ 11 := fun h => hiS (Or.inr (Or.inr (Fin.ext (by simp [hf11, h]))))
    by_cases hlt : (i : ℕ) < 6
    · have : ¬ (cc : ℕ) ≤ (i : ℕ) := by simp [hcc]; omega
      rw [pair_M_entry, if_neg this, mul_zero]
    · have h14 : 12 ≤ (i : ℕ) := by omega
      have := c12 r i (by omega) h14
      simp only [Operators.ext] at this
      rw [dif_pos ⟨by omega, i.2⟩] at this
      rw [show Prof.properPaddedInverse pairMate cr i = 0 from by simpa [hcr] using this, zero_mul]
  rw [← Finset.sum_subset hsub hz] at key
  rw [Finset.sum_insert (by simp [hf8, hf9, hf11, Fin.ext_iff]),
    Finset.sum_insert (by simp [hf9, hf11, Fin.ext_iff]), Finset.sum_singleton] at key
  rw [pair_ext_eq r 8 (by omega) (by omega), pair_ext_eq r 9 (by omega) (by omega),
    pair_ext_eq r 11 (by omega) (by omega)]
  simp only [pair_M_entry] at key
  have e : (if cr = cc then (1 : LambdaField) else 0) = if r = c' then 1 else 0 := by
    by_cases h : r = c'
    · subst h; simp [hcr, hcc]
    · rw [if_neg h, if_neg (fun e => h (by simpa [hcr, hcc] using congrArg Fin.val e))]
  rw [e] at key
  simpa [hf8, hf9, hf11, hcr, hcc] using key

theorem pairMate_row7_eq9 :
    Operators.ext (Prof.properPaddedInverse pairMate) 7 9 +
      coeff 2 (jtSeries : PowerSeries LambdaField) *
        Operators.ext (Prof.properPaddedInverse pairMate) 7 11 = 0 := by
  have := pairMate_rowr_sum 7 9 (by simp [pairMate_cols]) (by norm_num) (by norm_num)
    (by simp [pairMate_cols]) (by norm_num) (by norm_num)
  norm_num [pair_h0] at this
  linear_combination this

theorem pairMate_row7_eq7 :
    coeff 1 (jtSeries : PowerSeries LambdaField) *
        Operators.ext (Prof.properPaddedInverse pairMate) 7 8 +
      coeff 2 (jtSeries : PowerSeries LambdaField) *
        Operators.ext (Prof.properPaddedInverse pairMate) 7 9 +
      coeff 4 (jtSeries : PowerSeries LambdaField) *
        Operators.ext (Prof.properPaddedInverse pairMate) 7 11 = 1 := by
  have := pairMate_rowr_sum 7 7 (by simp [pairMate_cols]) (by norm_num) (by norm_num)
    (by simp [pairMate_cols]) (by norm_num) (by norm_num)
  norm_num at this
  linear_combination this

/-- **`compInv[7, 9] = 0`.** -/
theorem pairMate_compInv_7_9 :
    Operators.ext (Prof.properPaddedInverse pairMate) 7 9 -
      Operators.ext (Prof.properPaddedInverse pairMate) 7 11 *
        Operators.ext (Prof.properPaddedInverse pairMate) 6 9 /
          Operators.ext (Prof.properPaddedInverse pairMate) 6 11 = 0 := by
  have hc := pairMate_L6_11_ne_zero
  have e9 := pairMate_row6_eq9
  have e9' := pairMate_row7_eq9
  field_simp
  linear_combination (Operators.ext (Prof.properPaddedInverse pairMate) 6 11) * e9' -
    (Operators.ext (Prof.properPaddedInverse pairMate) 7 11) * e9

/-- **`compInv[7, 8] = L[1, 2] = 1 / h_1`.** -/
theorem pairMate_compInv_7_8 :
    Operators.ext (Prof.properPaddedInverse pairMate) 7 8 -
      Operators.ext (Prof.properPaddedInverse pairMate) 7 11 *
        Operators.ext (Prof.properPaddedInverse pairMate) 6 8 /
          Operators.ext (Prof.properPaddedInverse pairMate) 6 11 =
      Operators.ext (Prof.properPaddedInverse pairMate) 1 2 := by
  have hc := pairMate_L6_11_ne_zero
  have h1 := Probes.coeff_jtSeries_ne_zero 1
  have hy := pairMate_y_mul
  have e9 := pairMate_row6_eq9
  have e9' := pairMate_row7_eq9
  have e7 := pairMate_row6_eq7
  have e7' := pairMate_row7_eq7
  set a := Operators.ext (Prof.properPaddedInverse pairMate) 6 8
  set c := Operators.ext (Prof.properPaddedInverse pairMate) 6 11
  set a' := Operators.ext (Prof.properPaddedInverse pairMate) 7 8
  set c' := Operators.ext (Prof.properPaddedInverse pairMate) 7 11
  set y := Operators.ext (Prof.properPaddedInverse pairMate) 1 2
  set k1 := coeff 1 (jtSeries : PowerSeries LambdaField)
  set k2 := coeff 2 (jtSeries : PowerSeries LambdaField)
  have key : k1 * (a' * c - c' * a) = c := by
    linear_combination c * e7' - c' * e7 - k2 * c * e9' + k2 * c' * e9
  have e : a' - c' * a / c = (a' * c - c' * a) / c := by field_simp
  rw [e, div_eq_iff hc]
  linear_combination y * key - (a' * c - c' * a) * hy

theorem mem_Icc_cell (c : Fin (Prof.span pairMate + 1)) :
    c ∈ Finset.Icc cellG cellY ↔ 6 ≤ (c : ℕ) ∧ (c : ℕ) ≤ 11 := by
  rw [Finset.mem_Icc, Fin.le_def, Fin.le_def]; simp [cellG, cellY]

/-- **Row `7` of the proper inverse of the cell.** -/
theorem compInv_row7 (c' : Fin (Prof.span pairMate + 1)) :
    compInv (Prof.properPaddedInverse pairMate) cellG cellY
        ⟨7, by rw [pairMate_span]; norm_num⟩ c' =
      if (c' : ℕ) = 8 then Operators.ext (Prof.properPaddedInverse pairMate) 1 2 else 0 := by
  have hsp : Prof.span pairMate = 20 := pairMate_span
  have hc := pairMate_L6_11_ne_zero
  have h7 : (⟨7, by omega⟩ : Fin (Prof.span pairMate + 1)) ∈ Finset.Icc cellG cellY := by
    rw [mem_Icc_cell]; simp
  by_cases hI : c' ∈ Finset.Icc cellG cellY
  · rw [compInv_apply_of_mem h7 hI]
    rw [mem_Icc_cell] at hI
    obtain ⟨c'v, hc'v⟩ := c'
    simp only at hI
    have e11 : Prof.properPaddedInverse pairMate ⟨7, by omega⟩ cellY =
        Operators.ext (Prof.properPaddedInverse pairMate) 7 11 := by
      rw [pair_ext_eq 7 11 (by omega) (by omega)]; rfl
    have e611 : Prof.properPaddedInverse pairMate cellG cellY =
        Operators.ext (Prof.properPaddedInverse pairMate) 6 11 := by
      rw [pair_ext_eq 6 11 (by omega) (by omega)]; rfl
    have eg : ∀ l (hl : l < Prof.span pairMate + 1),
        Prof.properPaddedInverse pairMate cellG ⟨l, hl⟩ =
          Operators.ext (Prof.properPaddedInverse pairMate) 6 l := fun l hl => by
      rw [pair_ext_eq 6 l (by omega) hl]; rfl
    have e7 : ∀ l (hl : l < Prof.span pairMate + 1),
        Prof.properPaddedInverse pairMate ⟨7, by omega⟩ ⟨l, hl⟩ =
          Operators.ext (Prof.properPaddedInverse pairMate) 7 l := fun l hl => by
      rw [pair_ext_eq 7 l (by omega) hl]
    rw [e11, eg, e7, e611]
    obtain ⟨h6, h11⟩ := hI
    interval_cases c'v
    · have z1 := ext_col_zero 7 (l := 6) (by simp [pairMate_rows])
      have z2 := ext_col_zero 6 (l := 6) (by simp [pairMate_rows])
      simp [z1, z2]
    · have z1 := ext_col_zero 7 (l := 7) (by simp [pairMate_rows])
      have z2 := ext_col_zero 6 (l := 7) (by simp [pairMate_rows])
      simp [z1, z2]
    · simpa using pairMate_compInv_7_8
    · simpa using pairMate_compInv_7_9
    · have z1 := ext_col_zero 7 (l := 10) (by simp [pairMate_rows])
      have z2 := ext_col_zero 6 (l := 10) (by simp [pairMate_rows])
      simp [z1, z2]
    · rw [if_neg (by norm_num), mul_div_cancel_right₀ _ hc, sub_self]
  · rw [compInv_apply_of_not_mem_right hI]
    rw [mem_Icc_cell] at hI
    have : (c' : ℕ) ≠ 8 := fun h => hI ⟨by omega, by omega⟩
    rw [if_neg this]

theorem compInv_row6 (c' : Fin (Prof.span pairMate + 1)) :
    compInv (Prof.properPaddedInverse pairMate) cellG cellY cellG c' = 0 := by
  have hcomp := pairMate_compData
  have hg : cellG ∈ Finset.Icc cellG cellY := by rw [mem_Icc_cell]; simp [cellG]
  by_cases hI : c' ∈ Finset.Icc cellG cellY
  · rw [compInv_apply_of_mem hg hI]
    rw [mul_div_cancel_left₀ _ hcomp.ne, sub_self]
  · exact compInv_apply_of_not_mem_right hI _

theorem compInv_row8 (c' : Fin (Prof.span pairMate + 1)) :
    compInv (Prof.properPaddedInverse pairMate) cellG cellY
      ⟨8, by rw [pairMate_span]; norm_num⟩ c' = 0 := by
  have hz : ∀ c'' : Fin (Prof.span pairMate + 1),
      Prof.properPaddedInverse pairMate ⟨8, by rw [pairMate_span]; norm_num⟩ c'' = 0 := fun c'' =>
    (Prof.isPaddedInverse_properPaddedInverse pairMate).row_eq_zero _
      (fun h => by have := (pairMate_memC _).1 h; simp [pairMate_cols] at this) _
  by_cases hI : (⟨8, by rw [pairMate_span]; norm_num⟩ : Fin (Prof.span pairMate + 1)) ∈
      Finset.Icc cellG cellY
  · by_cases hJ : c' ∈ Finset.Icc cellG cellY
    · rw [compInv_apply_of_mem hI hJ, hz, hz]; simp
    · exact compInv_apply_of_not_mem_right hJ _
  · exact compInv_apply_of_not_mem_left hI _

theorem compInv_row_lt (c c' : Fin (Prof.span pairMate + 1)) (hc : (c : ℕ) < 6) :
    compInv (Prof.properPaddedInverse pairMate) cellG cellY c c' = 0 :=
  compInv_apply_of_not_mem_left (fun h => by rw [mem_Icc_cell] at h; omega) _

/-- **The first factor of the proper projection, on the rows `6, 7, 8`**: only the row `7` of the
inverse of the cell contributes. -/
theorem T1CI_entry (a c' : Fin (Prof.span pairMate + 1)) (ha6 : 6 ≤ (a : ℕ)) (ha8 : (a : ℕ) ≤ 8) :
    (toep (Prof.span pairMate + 1) (uSer jtSeries (Prof.properPaddedInverse pairMate))⁻¹ *
        compInv (Prof.properPaddedInverse pairMate) cellG cellY) a c' =
      toep (Prof.span pairMate + 1) (uSer jtSeries (Prof.properPaddedInverse pairMate))⁻¹ a
          ⟨7, by rw [pairMate_span]; norm_num⟩ *
        compInv (Prof.properPaddedInverse pairMate) cellG cellY
          ⟨7, by rw [pairMate_span]; norm_num⟩ c' := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (⟨7, by rw [pairMate_span]; norm_num⟩ :
    Fin (Prof.span pairMate + 1))]
  · intro c _ hc7
    have hne : (c : ℕ) ≠ 7 := fun h => hc7 (Fin.ext (by simpa using h))
    by_cases hle : (c : ℕ) ≤ (a : ℕ)
    · have hc8 : (c : ℕ) ≤ 8 := by omega
      by_cases hlt : (c : ℕ) < 6
      · rw [compInv_row_lt c c' hlt, mul_zero]
      · have h6 : (c : ℕ) = 6 ∨ (c : ℕ) = 8 := by omega
        rcases h6 with h6 | h6
        · have : c = cellG := Fin.ext (by simp [cellG, h6])
          rw [this, compInv_row6, mul_zero]
        · have : c = ⟨8, by rw [pairMate_span]; norm_num⟩ := Fin.ext (by simp [h6])
          rw [this, compInv_row8, mul_zero]
    · rw [toep_apply, if_neg hle, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem properP_block_entry (i j : Fin 3) (hs : 6 + 2 < Prof.span pairMate + 1) :
    Cell.blk (w := 2) (properP jtSeries (Prof.properPaddedInverse pairMate) cellG cellY) 6 hs i j =
      toep (Prof.span pairMate + 1) (uSer jtSeries (Prof.properPaddedInverse pairMate))⁻¹
          ⟨6 + i, by have := i.2; omega⟩ ⟨7, by omega⟩ *
        Operators.ext (Prof.properPaddedInverse pairMate) 1 2 *
        toep (Prof.span pairMate + 1) (jtSeries * uSer jtSeries (Prof.properPaddedInverse pairMate))
          ⟨8, by omega⟩ ⟨6 + j, by have := j.2; omega⟩ := by
  have hsp : Prof.span pairMate = 20 := pairMate_span
  simp only [Cell.blk, Matrix.of_apply, properP]
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (⟨8, by omega⟩ : Fin (Prof.span pairMate + 1))]
  · rw [T1CI_entry _ _ (by simp) (by have := i.2; simp; omega), compInv_row7]
    simp
  · intro c' _ hc'
    have hne : (c' : ℕ) ≠ 8 := fun h => hc' (Fin.ext (by simpa using h))
    rw [T1CI_entry _ _ (by simp) (by have := i.2; simp; omega), compInv_row7, if_neg hne]
    simp
  · intro h; exact absurd (Finset.mem_univ _) h

theorem projOp_head0_entry (i j : Fin 3) :
    Operators.blk (projOp (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries)
        0 0 (2 + 1) i j =
      mulMat 2 (unitU (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries)⁻¹ i 1 *
        Operators.ext (Prof.properPaddedInverse pairMate) 1 2 *
        mulMat 2 (jtSeries * unitU (Prof.span pairMate) (Prof.properPaddedInverse pairMate)
          jtSeries) 2 j := by
  have hsp : Prof.span pairMate = 20 := pairMate_span
  have cut3' : IsCut (Prof.properPaddedInverse pairMate) (0 + (2 + 1)) := pairG_boardCuts.1
  have hA := blk_projOpOf (Prof.properPaddedInverse pairMate) jtSeries
    (unitU (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries) (a := 0) (w := 2)
    (by omega) (isCut_zero _) cut3'
  have hA' : Operators.blk (projOp (Prof.span pairMate) (Prof.properPaddedInverse pairMate)
        jtSeries) 0 0 (2 + 1) =
      mulMat 2 (unitU (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries)⁻¹ *
        Operators.blk (Prof.properPaddedInverse pairMate) 0 0 (2 + 1) *
      mulMat 2 (jtSeries * unitU (Prof.span pairMate) (Prof.properPaddedInverse pairMate)
        jtSeries) := hA
  rw [hA']
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, mulMat, blkL0] <;> ring

/-- **The proper head of the cell `[6, 11]` at `g = 6` is the initial head of the mate.** -/
theorem pairMate_properP_head_eq_A (hs : 6 + 2 < Prof.span pairMate + 1) :
    Cell.blk (w := 2) (properP jtSeries (Prof.properPaddedInverse pairMate) cellG cellY) 6 hs =
      Operators.blk (projOp (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries)
        0 0 (2 + 1) := by
  ext i j
  rw [properP_block_entry i j hs, projOp_head0_entry, uSer_eq_unitU]
  simp only [toep_apply, mulMat, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- **`X_2 = 0` at the first start `a = 2` of the `N = 20` mate**, unconditionally: the deviation of
the head at the start of the cell `[6, 11]` is zero (`eq:cell-blocks` and the window
identification `pairMate_properP_head_eq_A`). -/
theorem pairMate_headDev_two : headDev (Prof.properPaddedInverse pairMate) 3 2 2 = 0 :=
  pairMate_headDev_two_of (pairMate_properP_head_eq_A (by rw [pairMate_span]; norm_num))

end SkewRestorationClock.Cell
