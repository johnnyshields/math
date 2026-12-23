/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairCellData.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2CellBridge
import SkewRestorationClock.Compensation.Comp2PairX1
import SkewRestorationClock.Probes.W4Coframe

/-!
# The row of the cell `[6, 11]` of the `N = 20` mate in the padded inverse

`lem:cell-blocks`: the component `[6, 11]` of the mate has columns `6, 7, 9` and rows `8, 9, 11`.
The proper padded inverse `L` of the mate has the cut at `6` (`pairG_cut6`) and at `12`
(`pairMate_cut12`), so for `c' ∈ {6, 7, 9}` the left inverse identity `∑_i L[6, i] M[i, c'] = δ`
involves only the rows `8, 9, 11` and the right identity `∑_c M[8, c] L[c, 11] = 0` only the columns
`6, 7`.  Writing `a, b, c` for `L[6, 8], L[6, 9], L[6, 11]` and `h_k` for the coefficients of
`jtSeries`:

* `pairMate_row6_eq9`: `b + h_2 c = 0`;
* `pairMate_row6_eq7`: `h_1 a + h_2 b + h_4 c = 0`;
* `pairMate_row6_eq6`: `h_2 a + h_3 b + h_5 c = 1`;
* `pairMate_col11_eq8`: `h_2 L[6, 11] + h_1 L[7, 11] = 0`;
* `pairMate_L6_11_ne_zero`: `L[6, 11] ≠ 0`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip Matrix
  PowerSeries

theorem pairMate_hAt_twelve : hAt mateFlags 12 = 0 := by decide +kernel

/-- The proper board of the mate has the cut at `12 = (a + 1) p` for the cell `[6, 11]`. -/
theorem pairMate_cut12 : IsCut (Prof.properPaddedInverse pairMate) 12 := by
  refine isCut_properPadded_generic pairMate (by norm_num) (by rw [pairMate_span]; norm_num) ?_
  have h := pairMate_height 11 (by norm_num)
  rw [pairMate_flags, pairMate_hAt_twelve] at h
  show heightB pairMate.cells 11 = 1
  omega

theorem pair_ext_eq (k l : ℕ) (hk : k < Prof.span pairMate + 1) (hl : l < Prof.span pairMate + 1) :
    Operators.ext (Prof.properPaddedInverse pairMate) k l =
      Prof.properPaddedInverse pairMate ⟨k, hk⟩ ⟨l, hl⟩ := by
  unfold Operators.ext; rw [dif_pos ⟨hk, hl⟩]

theorem pair_M_entry (i c : Fin (Prof.span pairMate + 1)) :
    mulMat (Prof.span pairMate) jtSeries i c =
      if (c : ℕ) ≤ (i : ℕ) then coeff ((i : ℕ) - c) jtSeries else 0 := by
  simp only [mulMat, Matrix.of_apply]

theorem pair_h0 : coeff 0 (jtSeries : PowerSeries LambdaField) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_jtSeries]

/-- **The left inverse identity at the column `c' ∈ {6, 7, 9}`, row `6`**: only the rows `8, 9, 11`
occur. -/
theorem pairMate_row6_sum (c' : ℕ) (hc' : c' ∈ profCols pairMate) (h6 : 6 ≤ c') (h9 : c' ≤ 9) :
    Operators.ext (Prof.properPaddedInverse pairMate) 6 8 *
          (if c' ≤ 8 then coeff (8 - c') jtSeries else 0) +
      (Operators.ext (Prof.properPaddedInverse pairMate) 6 9 *
          (if c' ≤ 9 then coeff (9 - c') jtSeries else 0) +
        Operators.ext (Prof.properPaddedInverse pairMate) 6 11 *
          (if c' ≤ 11 then coeff (11 - c') jtSeries else 0)) =
      if 6 = c' then 1 else 0 := by
  have hsp : Prof.span pairMate = 20 := pairMate_span
  have hL := Prof.isPaddedInverse_properPaddedInverse pairMate
  have c12 := pairMate_cut12
  set f8 : Fin (Prof.span pairMate + 1) := ⟨8, by omega⟩ with hf8
  set f9 : Fin (Prof.span pairMate + 1) := ⟨9, by omega⟩ with hf9
  set f11 : Fin (Prof.span pairMate + 1) := ⟨11, by omega⟩ with hf11
  set c6 : Fin (Prof.span pairMate + 1) := ⟨6, by omega⟩ with hc6
  set cc : Fin (Prof.span pairMate + 1) := ⟨c', by omega⟩ with hcc
  have h6C : c6 ∈ Finset.univ.image (Prof.properCol pairMate) := by
    rw [pairMate_memC]; simp [hc6, pairMate_cols]
  have hccC : cc ∈ Finset.univ.image (Prof.properCol pairMate) := by
    rw [pairMate_memC]; exact hc'
  have key := hL.left c6 h6C cc hccC
  have hsub : ({f8, f9, f11} : Finset (Fin (Prof.span pairMate + 1))) ⊆
      Finset.univ.image (Prof.properRow pairMate) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [pairMate_memR]
    rcases hi with rfl | rfl | rfl <;> simp [hf8, hf9, hf11, pairMate_rows]
  have hz : ∀ i ∈ Finset.univ.image (Prof.properRow pairMate),
      i ∉ ({f8, f9, f11} : Finset (Fin (Prof.span pairMate + 1))) →
      Prof.properPaddedInverse pairMate c6 i * mulMat (Prof.span pairMate) jtSeries i cc = 0 := by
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
      have := c12 6 i (by norm_num) h14
      simp only [Operators.ext] at this
      rw [dif_pos ⟨by omega, i.2⟩] at this
      rw [show Prof.properPaddedInverse pairMate c6 i = 0 from by simpa [hc6] using this, zero_mul]
  rw [← Finset.sum_subset hsub hz] at key
  rw [Finset.sum_insert (by simp [hf8, hf9, hf11, Fin.ext_iff]),
    Finset.sum_insert (by simp [hf9, hf11, Fin.ext_iff]), Finset.sum_singleton] at key
  rw [pair_ext_eq 6 8 (by omega) (by omega), pair_ext_eq 6 9 (by omega) (by omega),
    pair_ext_eq 6 11 (by omega) (by omega)]
  simp only [pair_M_entry] at key
  have e : (if c6 = cc then (1 : LambdaField) else 0) = if 6 = c' then 1 else 0 := by
    by_cases h : 6 = c'
    · subst h; simp [hc6, hcc]
    · rw [if_neg h, if_neg (fun e => h (by simpa [hc6, hcc] using congrArg Fin.val e))]
  rw [e] at key
  simpa [hf8, hf9, hf11, hc6, hcc] using key

theorem pairMate_row6_eq9 :
    Operators.ext (Prof.properPaddedInverse pairMate) 6 9 +
      coeff 2 (jtSeries : PowerSeries LambdaField) *
        Operators.ext (Prof.properPaddedInverse pairMate) 6 11 = 0 := by
  have := pairMate_row6_sum 9 (by simp [pairMate_cols]) (by norm_num) (by norm_num)
  norm_num [pair_h0] at this
  linear_combination this

theorem pairMate_row6_eq7 :
    coeff 1 (jtSeries : PowerSeries LambdaField) *
        Operators.ext (Prof.properPaddedInverse pairMate) 6 8 +
      coeff 2 (jtSeries : PowerSeries LambdaField) *
        Operators.ext (Prof.properPaddedInverse pairMate) 6 9 +
      coeff 4 (jtSeries : PowerSeries LambdaField) *
        Operators.ext (Prof.properPaddedInverse pairMate) 6 11 = 0 := by
  have := pairMate_row6_sum 7 (by simp [pairMate_cols]) (by norm_num) (by norm_num)
  norm_num at this
  linear_combination this

theorem pairMate_row6_eq6 :
    coeff 2 (jtSeries : PowerSeries LambdaField) *
        Operators.ext (Prof.properPaddedInverse pairMate) 6 8 +
      coeff 3 (jtSeries : PowerSeries LambdaField) *
        Operators.ext (Prof.properPaddedInverse pairMate) 6 9 +
      coeff 5 (jtSeries : PowerSeries LambdaField) *
        Operators.ext (Prof.properPaddedInverse pairMate) 6 11 = 1 := by
  have := pairMate_row6_sum 6 (by simp [pairMate_cols]) (by norm_num) (by norm_num)
  norm_num at this
  linear_combination this

/-- **The extreme entry of the cell `[6, 11]` is nonzero.** -/
theorem pairMate_L6_11_ne_zero :
    Operators.ext (Prof.properPaddedInverse pairMate) 6 11 ≠ 0 := by
  intro hc
  have e9 := pairMate_row6_eq9
  have e7 := pairMate_row6_eq7
  have e6 := pairMate_row6_eq6
  rw [hc, mul_zero, add_zero] at e9
  rw [e9, hc] at e7 e6
  have h1 := Probes.coeff_jtSeries_ne_zero 1
  have ha : Operators.ext (Prof.properPaddedInverse pairMate) 6 8 = 0 := by
    have : coeff 1 (jtSeries : PowerSeries LambdaField) *
        Operators.ext (Prof.properPaddedInverse pairMate) 6 8 = 0 := by linear_combination e7
    exact (mul_eq_zero.1 this).resolve_left h1
  rw [ha] at e6
  norm_num at e6

/-- **The column `11`: `h_2 L[6, 11] + h_1 L[7, 11] = 0`** (right inverse identity at the row
`8`). -/
theorem pairMate_col11_eq8 :
    coeff 2 (jtSeries : PowerSeries LambdaField) *
        Operators.ext (Prof.properPaddedInverse pairMate) 6 11 +
      coeff 1 (jtSeries : PowerSeries LambdaField) *
        Operators.ext (Prof.properPaddedInverse pairMate) 7 11 = 0 := by
  have hsp : Prof.span pairMate = 20 := pairMate_span
  have hL := Prof.isPaddedInverse_properPaddedInverse pairMate
  have c6 := pairG_cut6
  set f8 : Fin (Prof.span pairMate + 1) := ⟨8, by omega⟩ with hf8
  set f11 : Fin (Prof.span pairMate + 1) := ⟨11, by omega⟩ with hf11
  set g6 : Fin (Prof.span pairMate + 1) := ⟨6, by omega⟩ with hg6
  set g7 : Fin (Prof.span pairMate + 1) := ⟨7, by omega⟩ with hg7
  have h8I : f8 ∈ Finset.univ.image (Prof.properRow pairMate) := by
    rw [pairMate_memR]; simp [hf8, pairMate_rows]
  have h11I : f11 ∈ Finset.univ.image (Prof.properRow pairMate) := by
    rw [pairMate_memR]; simp [hf11, pairMate_rows]
  have key := hL.right f8 h8I f11 h11I
  have hsub : ({g6, g7} : Finset (Fin (Prof.span pairMate + 1))) ⊆
      Finset.univ.image (Prof.properCol pairMate) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [pairMate_memC]
    rcases hi with rfl | rfl <;> simp [hg6, hg7, pairMate_cols]
  have hz : ∀ c ∈ Finset.univ.image (Prof.properCol pairMate),
      c ∉ ({g6, g7} : Finset (Fin (Prof.span pairMate + 1))) →
      mulMat (Prof.span pairMate) jtSeries f8 c * Prof.properPaddedInverse pairMate c f11 = 0 := by
    intro c hcC hcS
    have hcR := (pairMate_memC c).1 hcC
    rw [pairMate_cols] at hcR
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcR hcS
    have hn6 : (c : ℕ) ≠ 6 := fun h => hcS (Or.inl (Fin.ext (by simp [hg6, h])))
    have hn7 : (c : ℕ) ≠ 7 := fun h => hcS (Or.inr (Fin.ext (by simp [hg7, h])))
    by_cases hlt : (c : ℕ) < 6
    · have := c6 c 11 hlt (by norm_num)
      simp only [Operators.ext] at this
      rw [dif_pos ⟨c.2, by omega⟩] at this
      rw [show Prof.properPaddedInverse pairMate c f11 = 0 from by simpa [hf11] using this,
        mul_zero]
    · have : ¬ (c : ℕ) ≤ (f8 : ℕ) := by simp [hf8]; omega
      rw [pair_M_entry, if_neg this, zero_mul]
  rw [← Finset.sum_subset hsub hz, Finset.sum_insert (by simp [hg6, hg7, Fin.ext_iff]),
    Finset.sum_singleton] at key
  simp only [pair_M_entry] at key
  rw [pair_ext_eq 6 11 (by omega) (by omega), pair_ext_eq 7 11 (by omega) (by omega)]
  have e : (if f8 = f11 then (1 : LambdaField) else 0) = 0 := by
    rw [if_neg]; intro e; have := congrArg Fin.val e; simp [hf8, hf11] at this
  rw [e] at key
  simpa [hf8, hg6, hg7, hf11] using key

end SkewRestorationClock.Cell
