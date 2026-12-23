/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairCellRead.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2PairCellData
import SkewRestorationClock.Cell.CopyInstance
import SkewRestorationClock.Cell.CopyBlocks

/-!
# The cell `[6, 11]` of the `N = 20` mate as a `CompData` and a `CellRead`

`lem:cell-blocks`: `Cell.cell_blocks_pair` is stated for a `CellRead` of the board.  For the proper
padded inverse `L` of the mate and the component `[g, y] = [6, 11]`:

* `pairMate_compData`: `Domino.CompData`: the cuts at `6` and `12`, the selected column `6`, the
  selected row `11`, `L[6, 11] ≠ 0` (`pairMate_L6_11_ne_zero`);
* `pairMate_compU_agree`, `pairMate_compU_turn_agree`: the cell inputs `U_A` of the read and of the
  turned read agree with the units below `p = 3` (the fields `fw`, `fw'`);
* `pairMate_cellRead`: the `CellRead` of the cell `[6, 11]` (`p = 3`, `w = 2`);
* `pairMate_headDev_two_of`: `X_2 = 0` at the start `a = 2` of the cell, from `eq:cell-blocks`
  (`CellRead.first_head_block`) and the identification of the proper head at `g` with the initial
  head (`hA`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Domino Matrix PowerSeries

/-- The start `g = 6` of the cell, as a point of `Fin (span + 1)`. -/
def cellG : Fin (Prof.span pairMate + 1) := ⟨6, by rw [pairMate_span]; norm_num⟩

/-- The end `y = 11` of the cell. -/
def cellY : Fin (Prof.span pairMate + 1) := ⟨11, by rw [pairMate_span]; norm_num⟩

theorem toep_pairMate : toep (Prof.span pairMate + 1) (jtSeries : PowerSeries LambdaField) =
    mulMat (Prof.span pairMate) jtSeries := toep_eq_mulMat_gen _

theorem pairMate_compData : CompData (toep (Prof.span pairMate + 1) jtSeries)
    (Prof.properPaddedInverse pairMate) (Finset.univ.image (Prof.properCol pairMate))
    (Finset.univ.image (Prof.properRow pairMate)) cellG cellY := by
  have hsp : Prof.span pairMate = 20 := pairMate_span
  have hL := Prof.isPaddedInverse_properPaddedInverse pairMate
  have c6 := pairG_cut6
  have c12 := pairMate_cut12
  rw [toep_pairMate]
  refine ⟨fun i c hic => ?_, hL, fun x k hx hk => ?_, fun x k hx hk => ?_, ?_, ?_, ?_, ?_⟩
  · rw [pair_M_entry, if_neg (by have := Fin.lt_def.mp hic; omega)]
  · have h := c6 x k (by have := Fin.lt_def.mp hx; simp [cellG] at this; omega)
      (by have := Fin.le_def.mp hk; simp [cellG] at this; omega)
    simp only [Operators.ext] at h
    rw [dif_pos ⟨x.2, k.2⟩] at h
    simpa using h
  · have h := c12 x k (by have := Fin.le_def.mp hx; simp [cellY] at this; omega)
      (by have := Fin.lt_def.mp hk; simp [cellY] at this; omega)
    simp only [Operators.ext] at h
    rw [dif_pos ⟨x.2, k.2⟩] at h
    simpa using h
  · rw [pairMate_memC]; simp [cellG, pairMate_cols]
  · rw [pairMate_memR]; simp [cellY, pairMate_rows]
  · exact Fin.mk_le_mk.mpr (by norm_num)
  · have := pairMate_L6_11_ne_zero
    rw [pair_ext_eq 6 11 (by omega) (by omega)] at this
    exact this

/-- **The cell input `U_A` of the cell `[6, 11]` agrees with the unit `U` below `p = 3`.** -/
theorem pairMate_compU_agree : ∀ k, k < 3 →
    coeff k (compU jtSeries (Prof.properPaddedInverse pairMate) cellG cellY) =
      coeff k (uSer jtSeries (Prof.properPaddedInverse pairMate)) := by
  have hsp : Prof.span pairMate = 20 := pairMate_span
  have hcomp := pairMate_compData
  have hc : Operators.ext (Prof.properPaddedInverse pairMate) 6 11 ≠ 0 := pairMate_L6_11_ne_zero
  obtain ⟨u0, u1, u2⟩ := pairMate_U_coeffs
  have hy := pairMate_y_mul
  have e8 := pairMate_col11_eq8
  intro k hk
  rw [uSer_eq_unitU]
  interval_cases k
  · rw [coeff_compU_zero hcomp, u0]
  · rw [coeff_compU hcomp (m := 1) (by simp [cellG, cellY]), u1]
    have e : Prof.properPaddedInverse pairMate
        ⟨(cellG : ℕ) + 1, by simp [cellG, hsp]⟩ cellY = Operators.ext
        (Prof.properPaddedInverse pairMate) 7 11 := by
      rw [pair_ext_eq 7 11 (by omega) (by omega)]; rfl
    have e' : Prof.properPaddedInverse pairMate cellG cellY =
        Operators.ext (Prof.properPaddedInverse pairMate) 6 11 := by
      rw [pair_ext_eq 6 11 (by omega) (by omega)]; rfl
    rw [e, e', div_eq_iff hc]
    linear_combination (Operators.ext (Prof.properPaddedInverse pairMate) 1 2) * e8 -
      (Operators.ext (Prof.properPaddedInverse pairMate) 7 11) * hy
  · rw [coeff_compU hcomp (m := 2) (by simp [cellG, cellY]), u2]
    have e : Prof.properPaddedInverse pairMate
        ⟨(cellG : ℕ) + 2, by simp [cellG, hsp]⟩ cellY = 0 := by
      have := ext_row_zero (l := 11) (k := 8) (by simp [pairMate_cols])
      rw [pair_ext_eq 8 11 (by omega) (by omega)] at this
      exact this
    rw [e, zero_div]

theorem unitU_coeff_gen {m : ℕ} (X : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (n : ℕ)
    (hn : n < m + 1) :
    coeff n (unitU m X jtSeries) =
      (if n = 0 then 1 else 0) - ∑ j : Fin (m + 1), X ⟨n, hn⟩ j * coeff (j : ℕ) jtSeries := by
  unfold unitU
  rw [map_sub, coeff_one, coeff_ofVec_of_lt _ hn]
  simp [Matrix.mulVec, dotProduct]

theorem antiT_pair_entry (a b : Fin (Prof.span pairMate + 1)) :
    antiT (Prof.properPaddedInverse pairMate) a b =
      Operators.ext (Prof.properPaddedInverse pairMate) (20 - (b : ℕ)) (20 - (a : ℕ)) := by
  have hsp : Prof.span pairMate = 20 := pairMate_span
  rw [antiT_apply, pair_ext_eq _ _ (by have := b.2; omega) (by have := a.2; omega)]
  congr 1 <;> apply Fin.ext <;> simp [Fin.val_rev, hsp] <;> omega

theorem pairMate_L18_18 : Operators.ext (Prof.properPaddedInverse pairMate) 18 18 = 1 := by
  have hsp : Prof.span pairMate = 20 := pairMate_span
  have h := left_diag (c := 18) (r := 18) (cut := Prof.span pairMate + 1) (by simp [pairMate_cols])
    (by simp [pairMate_rows]) le_rfl (isCut_top _) (by omega) (by
      intro i hi hne
      rw [pairMate_rows] at hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      omega)
  simpa [pair_h0] using h

/-- **The unit of the turned read** through degree `2`: `1`, `0`, `-h_2`. -/
theorem pairMate_Uturn_coeffs :
    coeff 0 (uSer jtSeries (antiT (Prof.properPaddedInverse pairMate))) = 1 ∧
    coeff 1 (uSer jtSeries (antiT (Prof.properPaddedInverse pairMate))) = 0 ∧
    coeff 2 (uSer jtSeries (antiT (Prof.properPaddedInverse pairMate))) =
      -coeff 2 (jtSeries : PowerSeries LambdaField) := by
  have hsp : Prof.span pairMate = 20 := pairMate_span
  have c18 := pair_cut18
  simp only [uSer_eq_unitU]
  have colzero : ∀ (n : ℕ) (hn : n < Prof.span pairMate + 1), 20 - n ∉ profRows pairMate →
      ∑ j : Fin (Prof.span pairMate + 1),
        antiT (Prof.properPaddedInverse pairMate) ⟨n, hn⟩ j * coeff (j : ℕ) jtSeries = 0 := by
    intro n hn hr
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [antiT_pair_entry, ext_col_zero _ (by simpa using hr), zero_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [unitU_coeff_gen _ 0 (by omega), colzero 0 (by omega) (by simp [pairMate_rows])]; simp
  · rw [unitU_coeff_gen _ 1 (by omega), colzero 1 (by omega) (by simp [pairMate_rows])]; simp
  · rw [unitU_coeff_gen _ 2 (by omega)]
    rw [Finset.sum_eq_single (⟨2, by omega⟩ : Fin (Prof.span pairMate + 1))]
    · rw [antiT_pair_entry]
      simp only [show (20 - (2 : ℕ)) = 18 from rfl]
      rw [pairMate_L18_18]
      simp
    · intro j _ hj
      rw [antiT_pair_entry]
      have hv : (j : ℕ) ≠ 2 := fun h => hj (Fin.ext h)
      by_cases hlt : 20 - (j : ℕ) < 18
      · have := c18 (20 - (j : ℕ)) 18 hlt (by norm_num)
        rw [show (20 - ((⟨2, by omega⟩ : Fin (Prof.span pairMate + 1)) : ℕ)) = 18 from rfl, this,
          zero_mul]
      · have hj2 : (j : ℕ) < 2 := by omega
        rw [show (20 - ((⟨2, by omega⟩ : Fin (Prof.span pairMate + 1)) : ℕ)) = 18 from rfl,
          ext_row_zero 18 (by
            intro hm; rw [pairMate_cols] at hm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem pairMate_L_col_zero (l : ℕ) (hl : l ∉ profRows pairMate)
    (c : Fin (Prof.span pairMate + 1)) (hlt : l < Prof.span pairMate + 1) :
    Prof.properPaddedInverse pairMate c ⟨l, hlt⟩ = 0 :=
  (Prof.isPaddedInverse_properPaddedInverse pairMate).col_eq_zero _ _
    (fun h => hl ((pairMate_memR _).1 h))

/-- **The cell input of the turned read agrees with the unit of the turned read below `p = 3`.** -/
theorem pairMate_compU_turn_agree : ∀ k, k < 3 →
    coeff k (compU jtSeries (antiT (Prof.properPaddedInverse pairMate)) cellY.rev cellG.rev) =
      coeff k (uSer jtSeries (antiT (Prof.properPaddedInverse pairMate))) := by
  have hsp : Prof.span pairMate = 20 := pairMate_span
  have hcomp := pairMate_compData
  have hc : Operators.ext (Prof.properPaddedInverse pairMate) 6 11 ≠ 0 := pairMate_L6_11_ne_zero
  obtain ⟨u0, u1, u2⟩ := pairMate_Uturn_coeffs
  have e9 := pairMate_row6_eq9
  have hyg : (cellY : ℕ) - (cellG : ℕ) = 5 := by simp [cellY, cellG]
  have hLgy : Prof.properPaddedInverse pairMate cellG cellY =
      Operators.ext (Prof.properPaddedInverse pairMate) 6 11 := by
    rw [pair_ext_eq 6 11 (by omega) (by omega)]; rfl
  intro k hk
  interval_cases k
  · rw [coeff_compU_rev hcomp (m := 0) (by omega), u0]
    have : (⟨(cellY : ℕ) - 0, by omega⟩ : Fin (Prof.span pairMate + 1)) = cellY := by
      apply Fin.ext; simp
    rw [this, hLgy]; exact div_self hc
  · rw [coeff_compU_rev hcomp (m := 1) (by omega), u1]
    have := pairMate_L_col_zero 10 (by simp [pairMate_rows]) cellG (by omega)
    have e : (⟨(cellY : ℕ) - 1, by omega⟩ : Fin (Prof.span pairMate + 1)) = ⟨10, by omega⟩ := by
      apply Fin.ext; simp [cellY]
    rw [e, this, zero_div]
  · rw [coeff_compU_rev hcomp (m := 2) (by omega), u2]
    have e : (⟨(cellY : ℕ) - 2, by omega⟩ : Fin (Prof.span pairMate + 1)) = ⟨9, by omega⟩ := by
      apply Fin.ext; simp [cellY]
    have e' : Prof.properPaddedInverse pairMate cellG ⟨9, by omega⟩ =
        Operators.ext (Prof.properPaddedInverse pairMate) 6 9 := by
      rw [pair_ext_eq 6 9 (by omega) (by omega)]; rfl
    rw [e, e', hLgy, div_eq_iff hc]
    linear_combination e9

/-- **The cell `[6, 11]` of the mate as a `CellRead`** (`p = 3`, `w = 2`). -/
theorem pairMate_cellRead : CellRead jtSeries (Prof.properPaddedInverse pairMate)
    (Finset.univ.image (Prof.properCol pairMate)) (Finset.univ.image (Prof.properRow pairMate))
    cellG cellY 3 2
    (jtSeries * uSer jtSeries (Prof.properPaddedInverse pairMate) *
      uSer jtSeries (antiT (Prof.properPaddedInverse pairMate))) where
  inv := by rw [toep_pairMate]; exact Prof.isPaddedInverse_properPaddedInverse pairMate
  zero_not_col := Prof.properPadded_zero_notMem pairMate
  last_not_row := by
    rw [Fin.rev_zero]; exact Prof.properPadded_last_notMem pairMate
  H0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  comp := pairMate_compData
  hy := by simp [cellY, cellG]
  hwp := by norm_num
  fw := by
    intro k hk1 hk2
    have hU : constantCoeff (uSer jtSeries (Prof.properPaddedInverse pairMate)) ≠ 0 := by
      rw [constantCoeff_uSer (by rw [toep_pairMate]; exact
        Prof.isPaddedInverse_properPaddedInverse pairMate) (Prof.properPadded_zero_notMem pairMate)]
      exact one_ne_zero
    exact fw_of_agree pairMate_compU_agree hk1 hk2 hU
  fw' := by
    intro k hk1 hk2
    have hU : constantCoeff (uSer jtSeries (antiT (Prof.properPaddedInverse pairMate))) ≠ 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, pairMate_Uturn_coeffs.1]; exact one_ne_zero
    exact fw_of_agree pairMate_compU_turn_agree hk1 hk2 hU
  hW := fun k _ => rfl

/-- **`X_2 = 0` at the start `a = 2` of the cell `[6, 11]`**, from `eq:cell-blocks` for the
`CellRead` `pairMate_cellRead`: the head at `g = 6` is the proper head plus a first row, so it is
the initial head plus a first row when the proper head at `g` is the initial head (`hA`, the window
identification of `lem:windows`). -/
theorem pairMate_headDev_two_of
    (hA : Cell.blk (w := 2) (properP jtSeries (Prof.properPaddedInverse pairMate) cellG cellY) 6
        (by rw [pairMate_span]; norm_num) =
      Operators.blk (projOp (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries)
        0 0 (2 + 1)) :
    headDev (Prof.properPaddedInverse pairMate) 3 2 2 = 0 := by
  have hsp : Prof.span pairMate = 20 := pairMate_span
  have hG : (cellG : ℕ) = 6 := rfl
  have hs : (cellG : ℕ) + 2 < Prof.span pairMate + 1 := by omega
  have h := pairMate_cellRead.first_head_block (w := 2) hs
  rw [cellBlk_bigP_eq_blk_projOp] at h
  have hA' : Cell.blk (w := 2) (properP jtSeries (Prof.properPaddedInverse pairMate) cellG cellY)
      (cellG : ℕ) hs =
      Operators.blk (projOp (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries)
        0 0 (2 + 1) := hA
  set r := lVec (Prof.properPaddedInverse pairMate) cellG cellY
      (jtSeries * uSer jtSeries (Prof.properPaddedInverse pairMate) *
        uSer jtSeries (antiT (Prof.properPaddedInverse pairMate))) 3 2 +
      Operators.gram 2 (jtSeries * uSer jtSeries (Prof.properPaddedInverse pairMate) *
        uSer jtSeries (antiT (Prof.properPaddedInverse pairMate))) *ᵥ
        bVec jtSeries (antiT (Prof.properPaddedInverse pairMate)) cellY.rev cellG.rev 3 2 with hr
  have hD : Operators.blk (projOp (Prof.span pairMate) (Prof.properPaddedInverse pairMate)
        jtSeries) (cellG : ℕ) (cellG : ℕ) (2 + 1) -
      Operators.blk (projOp (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries)
        0 0 (2 + 1) = Matrix.vecMulVec (e0 2) r := by
    rw [h, hA']; abel
  have hD' : Operators.blk (projOp (Prof.span pairMate) (Prof.properPaddedInverse pairMate)
        jtSeries) (2 * 3) (2 * 3) (2 + 1) -
      Operators.blk (projOp (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries)
        0 0 (2 + 1) = Matrix.vecMulVec (e0 2) r := hD
  unfold headDev
  rw [hD', coeffVec_one_eq_e0]
  have : (Matrix.vecMulVec (e0 2) r) 0 = r := by
    ext j; simp [Matrix.vecMulVec, e0]
  rw [this]; exact sub_self _

end SkewRestorationClock.Cell
