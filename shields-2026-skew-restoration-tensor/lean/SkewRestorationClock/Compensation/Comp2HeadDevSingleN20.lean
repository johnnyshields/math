/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2HeadDevSingleN20.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2HeadDevSingle
import SkewRestorationClock.Compensation.Comp2SingleCellN20
import SkewRestorationClock.Compensation.Comp2PairNativeChoices

/-!
# Both deviations vanish at the first head of the `N = 20` mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`): "each unreturned doubly free pair has exact projections `A + X_i`, `B - X_i`,
with `X_i[0, w] = 0`", at the mate `pairMate` (`p = 3`, `w = 2`, `M = 6`) and `i = 1`.

The window `[3, 5]` of the proper board is a single cell and the first window has no input flag
below `2`, so `headDev_zero_of_single_cell` gives the plain deviation; the turned board has the
single cell at the window `[15, 17]` (the turn of `[3, 5]`) and no input flag below `2` in its first
window, which gives the turned deviation.  `pairMate_deviations` is the conclusion of
`NativePairResidue` at this head.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewAreaInduction SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Cell SkewRestorationClock.Domino PowerSeries

/-- **The entries of a single-cell window inverse.** -/
theorem single_cell_entries {w : ℕ}
    {Lwin : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat w jtSeries) Lwin {0} {Fin.last w}) :
    coeff w jtSeries ≠ 0 ∧ ∀ i j : Fin (w + 1), Lwin i j =
      if i = 0 ∧ j = Fin.last w then (coeff w jtSeries)⁻¹ else 0 := by
  have hcc : mulMat w jtSeries (Fin.last w) 0 = coeff w jtSeries := by
    rw [mulMat_apply]; simp
  have hone := hL.right (Fin.last w) (by simp) (Fin.last w) (by simp)
  simp only [Finset.sum_singleton, ite_true] at hone
  rw [hcc] at hone
  refine ⟨left_ne_zero_of_mul_eq_one hone, fun i j => ?_⟩
  by_cases hi : i = 0
  · by_cases hj : j = Fin.last w
    · subst hi; subst hj
      simp only [and_self, ↓reduceIte]
      exact eq_inv_of_mul_eq_one_right hone
    · simp only [hi, hj, and_false, ↓reduceIte]
      exact hL.col_eq_zero _ _ (by simpa using hj)
  · simp only [hi, false_and, ↓reduceIte]
    exact hL.row_eq_zero _ (by simpa using hi) _

theorem pairMate_no_high_col :
    ∀ y : Fin (Prof.span pairMate + 1), 19 ≤ (y : ℕ) →
      y ∉ Finset.univ.image (Prof.properCol pairMate) := by
  decide +kernel

/-- **`X_1 = 0` in both readings at the first internal head of the `N = 20` mate.** -/
theorem pairMate_deviations :
    headDev (Prof.properPaddedInverse pairMate) 3 2 1 = 0 ∧
      headDev (antiT (Prof.properPaddedInverse pairMate)) 3 2 (6 - 1) = 0 := by
  have hsp : Prof.span pairMate = 20 := pairMate_span
  have hL := Prof.isPaddedInverse_properPaddedInverse pairMate
  have h0 := Prof.properPadded_zero_notMem pairMate
  have hlast := Prof.properPadded_last_notMem pairMate
  have hw : 3 + (2 + 1) ≤ Prof.span pairMate + 1 := by rw [hsp]; norm_num
  have hc1 : IsCut (Prof.properPaddedInverse pairMate) 3 := pairG_boardCuts.1
  have hc2 : IsCut (Prof.properPaddedInverse pairMate) (3 + (2 + 1)) := pairG_cut6
  have hblk := isPaddedInverse_blk hL hw hc1 hc2
  rw [pairMate_window_cols, pairMate_window_rows] at hblk
  obtain ⟨hcne, hent⟩ := single_cell_entries hblk
  have hI : ∀ x y : Fin (Prof.span pairMate + 1), (x : ℕ) ≤ 2 → (y : ℕ) < 2 →
      Prof.properPaddedInverse pairMate x y = 0 := fun x y _ hy =>
    hL.col_eq_zero x y (pairMate_no_low_input y hy)
  have hbl : ∀ i j : Fin (2 + 1),
      Operators.blk (Prof.properPaddedInverse pairMate) 3 3 (2 + 1) i j =
      if i = 0 ∧ j = Fin.last 2 then (coeff 2 jtSeries)⁻¹ else 0 := hent
  refine ⟨?_, ?_⟩
  · exact headDev_zero_of_single_cell hL h0 (by rw [hsp]; norm_num) (by rw [hsp]; norm_num) hc1
      (by simpa using hc1) (by simpa using hc2) hI hcne (by simpa using hbl)
  · -- the turned board
    have hL' := isPaddedInverse_antiT (H := jtSeries) hL
    have h0' : (0 : Fin (Prof.span pairMate + 1)) ∉
        (Finset.univ.image (Prof.properRow pairMate)).map Fin.revPerm.toEmbedding := by
      intro h
      obtain ⟨y, hy, hy0⟩ := Finset.mem_map.mp h
      have : y = Fin.last _ := by
        have := congrArg Fin.rev hy0
        simpa using this
      exact hlast (this ▸ hy)
    have e18 : Prof.span pairMate + 1 - 18 = 3 := by rw [hsp]
    have e15 : Prof.span pairMate + 1 - 15 = 6 := by rw [hsp]
    have e3 : Prof.span pairMate + 1 - 3 = 18 := by rw [hsp]
    have c15 : IsCut (antiT (Prof.properPaddedInverse pairMate)) 15 :=
      isCut_antiT_of _ (by rw [e15]; simpa using hc2)
    have c18 : IsCut (antiT (Prof.properPaddedInverse pairMate)) 18 :=
      isCut_antiT_of _ (by rw [e18]; exact hc1)
    have hI' : ∀ x y : Fin (Prof.span pairMate + 1), (x : ℕ) ≤ 2 → (y : ℕ) < 2 →
        antiT (Prof.properPaddedInverse pairMate) x y = 0 := by
      intro x y _ hy
      rw [antiT_apply]
      refine hL.row_eq_zero _ (pairMate_no_high_col _ ?_) _
      simp only [Fin.val_rev]
      omega
    have hbl' : ∀ i j : Fin (2 + 1),
        Operators.blk (antiT (Prof.properPaddedInverse pairMate)) 15 15 (2 + 1) i j =
        if i = 0 ∧ j = Fin.last 2 then (coeff 2 jtSeries)⁻¹ else 0 := by
      intro i j
      rw [blk_antiT (Prof.properPaddedInverse pairMate) (a := 3) (a' := 15) (by rw [hsp]),
        antiT_apply, hbl]
      exact if_congr (by fin_cases i <;> fin_cases j <;> decide) rfl rfl
    exact headDev_zero_of_single_cell hL' h0' (by rw [hsp]; norm_num) (by rw [hsp]; norm_num)
      pairG_boardCuts.2 (by simpa using c15) (by simpa using c18) hI' hcne (by simpa using hbl')

end SkewRestorationClock.Compensation
