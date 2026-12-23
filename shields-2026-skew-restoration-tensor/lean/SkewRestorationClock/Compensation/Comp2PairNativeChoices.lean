/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairNativeChoices.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2SingleCellN20
import SkewRestorationClock.Compensation.Comp2NonspanFlags
import SkewRestorationClock.Compensation.Comp2Between
import SkewRestorationClock.Strip.WordsPairN20

/-!
# The two native choices at the `N = 20` mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`, proof; `eq:cap-table`, case VV) at the mate `pairMark.compose matOuter`
(`p = 3`, `w = 2`, `M = 6`, span `20`).

The head lists of the closed word `mat_words` at the heads `j = 0, 1, 6` are, with the base
`R = {2}`, `C = {0}` and the phases `s = 1`, `t = 0`,
* the initial cap `I = slotHead .b 1 0 {2} {0} 0 1 = ({2}, {0, 1})` (`j = 0`),
* the terminal cap `T = slotHead .b 1 0 {2} {0} 1 0 = ({0, 2}, {0})` (`j = 6`),
* the head `j = 1`: the neutral choice `Z_1 = slotHead .b 1 0 {2} {0} 1 1 = ({2}, {0})`
  (`pair_head_lists`).
The other native choice is `Z_0 = slotHead .b 1 0 {2} {0} 0 0 = ({0, 2}, {0, 1})`.  Both lie between
the caps (`pair_native_between`).  The flags of the window `[3, 5]` of the proper board of the
mate are those of `Z_1` (`pair_window_flags`), and `Z_0` carries the square cut before the seat `1`
(`pair_Z0_cut`).

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Ribbon
  SkewRestorationClock.Operators SkewRestorationClock.Strip SkewRestorationClock.Cell PowerSeries

/-- The closed word of the mate composite. -/
abbrev pairWordsB : Diagram := pairMark.compose matOuter

theorem pair_head_lists :
    headLists (wordX pairWordsB) (wordY pairWordsB) 3 2 0 = slotHead .b 1 0 {2} {0} 0 1 ∧
    headLists (wordX pairWordsB) (wordY pairWordsB) 3 2 6 = slotHead .b 1 0 {2} {0} 1 0 ∧
    headLists (wordX pairWordsB) (wordY pairWordsB) 3 2 1 = slotHead .b 1 0 {2} {0} 1 1 := by
  obtain ⟨-, hX, hY⟩ := mat_words
  have hv := capTable_VV (s := 1) (t := 0) (R := {2}) (C := {0}) (by decide) (by decide)
  obtain ⟨h01, -, h11, h10⟩ := hv
  rw [h01, h10, h11]
  have hrows : ∀ j ≤ 6, (headLists (wordX pairWordsB) (wordY pairWordsB) 3 2 j).1 =
      (Finset.range 3).filter fun r => j * 3 + r ∈ ({2, 5, 8, 9, 11, 14, 15, 17, 18, 20} :
        Finset ℕ) := by
    intro j hj
    unfold headLists
    apply Finset.filter_congr
    intro r hr
    rw [Finset.mem_range] at hr
    exact hX _ (by omega)
  have hcols : ∀ j ≤ 6, (headLists (wordX pairWordsB) (wordY pairWordsB) 3 2 j).2 =
      (Finset.range 3).filter fun r => j * 3 + r ∈ ({0, 1, 3, 6, 7, 9, 12, 13, 15, 18} :
        Finset ℕ) := by
    intro j hj
    unfold headLists
    apply Finset.filter_congr
    intro r hr
    rw [Finset.mem_range] at hr
    exact hY _ (by omega)
  refine ⟨?_, ?_, ?_⟩ <;> refine Prod.ext ?_ ?_
  · rw [hrows 0 (by norm_num)]; decide
  · rw [hcols 0 (by norm_num)]; decide
  · rw [hrows 6 (by norm_num)]; decide
  · rw [hcols 6 (by norm_num)]; decide
  · rw [hrows 1 (by norm_num)]; decide
  · rw [hcols 1 (by norm_num)]; decide

/-- **Both native choices lie between the two caps.** -/
theorem pair_native_between :
    BetweenCaps (slotHead .b 1 0 {2} {0} 0 1) (slotHead .b 1 0 {2} {0} 1 0)
        (slotHead .b 1 0 {2} {0} 1 1) ∧
      BetweenCaps (slotHead .b 1 0 {2} {0} 0 1) (slotHead .b 1 0 {2} {0} 1 0)
        (slotHead .b 1 0 {2} {0} 0 0) := by
  obtain ⟨h01, h00, h11, h10⟩ :=
    capTable_VV (s := 1) (t := 0) (R := {2}) (C := {0}) (by decide) (by decide)
  rw [h01, h00, h11, h10]
  unfold BetweenCaps
  decide

/-- **The flags of the window `[3, 5]` of the proper board of the mate are those of `Z_1`.** -/
theorem pair_window_flags :
    ((Finset.univ.filter fun j : Fin (2 + 1) =>
        winEmb 3 2 (by decide +kernel : 3 + (2 + 1) ≤ Prof.span pairMate + 1) j ∈
          Finset.univ.image (Prof.properRow pairMate)).image Fin.val,
      (Finset.univ.filter fun j : Fin (2 + 1) =>
        winEmb 3 2 (by decide +kernel : 3 + (2 + 1) ≤ Prof.span pairMate + 1) j ∈
          Finset.univ.image (Prof.properCol pairMate)).image Fin.val) =
      slotHead .b 1 0 {2} {0} 1 1 := by
  obtain ⟨-, -, h11, -⟩ :=
    capTable_VV (s := 1) (t := 0) (R := {2}) (C := {0}) (by decide) (by decide)
  rw [h11, pairMate_window_rows, pairMate_window_cols]
  decide

/-- The flags `{0, 1}`, `{0, 2}` of `Z_0` as embeddings of `Fin 2`. -/
def z0Rows : Fin 2 ↪ Fin (2 + 1) := ⟨![0, 2], by decide⟩

def z0Cols : Fin 2 ↪ Fin (2 + 1) := ⟨![0, 1], by decide⟩

/-- **`Z_0` carries the square cut before the seat `1`**: its first row and column are `0`, the
second row is `2` and the second column is `1`. -/
theorem pair_Z0_cut :
    HasSquareCutBefore (fun i => (z0Rows i).val) (fun j => (z0Cols j).val) 1 := by
  unfold HasSquareCutBefore
  decide

/-- **The other native choice has the cleared residue zero at every pole.**  Any padded inverse of
`mulMat 2 jtSeries` with the flags of `Z_0`, under the exterior gauge of the proper board of the
mate, is regular. -/
theorem pair_Z0_residue_zero
    {L0 : Matrix (Fin (2 + 1)) (Fin (2 + 1)) LambdaField}
    (hL0 : IsPaddedInverse (mulMat 2 jtSeries) L0 {0, 1} {0, 2}) (α : markedCapLowerField 2) :
    HasClearedLiveMatrix (markedCapRawEval 2) α
      (-twoSided 2 (unitU (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries) L0)
      0 := by
  have hsp : Prof.span pairMate = 20 := pairMate_span
  have hL := Prof.isPaddedInverse_properPaddedInverse pairMate
  have hrows : ({0, 2} : Finset (Fin (2 + 1))) = Finset.univ.map z0Rows := by decide
  have hcols : ({0, 1} : Finset (Fin (2 + 1))) = Finset.univ.map z0Cols := by decide
  exact nonspanning_head_residue_zero (by norm_num) z0Rows z0Cols (Or.inr (Or.inr ⟨1, by norm_num,
    by norm_num, pair_Z0_cut⟩)) hL0 hrows hcols
    (det_flag_block_ne_zero z0Rows z0Cols hL0 hrows hcols) hL
    (Prof.properPadded_zero_notMem pairMate) (by rw [hsp]; norm_num) pairG_boardCuts.1 α

theorem letter_one_ne_zero : SkewAreaInduction.physicalCoframeLetters 1 ≠ 0 := by
  intro h
  have h2 : SkewGluing.hPos 1 = 0 :=
    (IsFractionRing.injective SkewGluing.Lambda LambdaField) (h.trans (map_zero _).symm)
  have h3 : SkewGluing.hPos ((1 : ℕ+) : ℕ) = MvPolynomial.X 1 := SkewGluing.hPos_pnat 1
  exact MvPolynomial.X_ne_zero _ (h3.symm.trans h2)

set_option linter.unnecessarySeqFocus false in
/-- **A padded inverse with the flags of `Z_0` exists** (the proper block is lower triangular with
diagonal `1`, `h_1`). -/
theorem exists_Z0_padded_inverse :
    ∃ L0 : Matrix (Fin (2 + 1)) (Fin (2 + 1)) LambdaField,
      IsPaddedInverse (mulMat 2 jtSeries) L0 {0, 1} {0, 2} := by
  have h1 : (PowerSeries.coeff 1 jtSeries : LambdaField) ≠ 0 := by
    rw [coeff_jtSeries_eq_letter]; exact letter_one_ne_zero
  have h0 : (PowerSeries.coeff 0 jtSeries : LambdaField) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact constantCoeff_jtSeries
  refine ⟨Matrix.of ![![1, 0, 0],
    ![-(PowerSeries.coeff 2 jtSeries) / PowerSeries.coeff 1 jtSeries, 0,
      1 / PowerSeries.coeff 1 jtSeries], ![0, 0, 0]], ?_, ?_, ?_, ?_⟩
  · intro c hc i
    have : c = 2 := by
      revert c; decide
    subst this; fin_cases i <;> simp
  · intro c i hi
    have : i = 1 := by
      revert i; decide
    subst this; fin_cases c <;> simp
  · intro c hc c' hc'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc hc'
    rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl <;>
      simp [mulMat_apply, h0] <;> field_simp <;> ring
  · intro i hi i' hi'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'
    rcases hi with rfl | rfl <;> rcases hi' with rfl | rfl <;>
      simp [mulMat_apply, h0] <;> field_simp <;> ring

end SkewRestorationClock.Compensation