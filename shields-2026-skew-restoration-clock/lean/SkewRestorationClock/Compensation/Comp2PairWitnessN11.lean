/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Compensation.Comp2PairLemma
import SkewRestorationClock.Strip.WordsPairN20
import SkewRestorationClock.Strip.Band
import SkewRestorationClock.Windows.BordersWinCornerFlags
import SkewRestorationClock.Cell.N17BothHyp

/-!
# A doubly free head with a spanning member: the `N = 11` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`).

The chart source `n11Src` is the composite of `pairMark` (period `3`, width `2`) with the outer
`(2, 2)/(1)` (span `3`); the mate `n11Mate` is the composite with the outer `(2, 1)`, whose skew
Schur function is equal.  The words of the two agree on the first and last `3` positions.  At the
head `1` (window `[3, 5]`) the mate has the flags `{0}`, `{2}` (a single cell), is cut in both
readings at `3` and `6`, and has a nonzero plain corner and a zero turned corner.
`n11_freeHead_dev` is `freeHead_dev_of_chart_one` there with every hypothesis discharged: the
cap table of the base `(b, 1, 0, {2}, {0})`, the two neutral padded inverses, the windows of the
pair, the Schur equality, the chart of the source.  `n11_native_pair_flags` is the first sentence of
`lem_native_pair_chart` there: the window flags of the head are those of a neutral choice.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Windows
  SkewRestorationClock.Grid SkewRestorationClock.Cell

/-- The outer of the source. -/
abbrev n11OuterS : Diagram := skewOf [2, 2] [1, 0]

/-- The outer of the mate. -/
abbrev n11OuterM : Diagram := skewOf [2, 1] [0, 0]

/-- The source: the cells of `pairMark ∘ (2, 2)/(1)`, translated to the profile frame. -/
def n11Src : Profile 5 where
  r := ![2, 3, 4, 2, 2, 2]
  g := ![0, 2, 1, 0, 1]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

/-- The mate: the cells of `pairMark ∘ (2, 1)`. -/
def n11Mate : Profile 5 where
  r := ![2, 2, 2, 3, 4, 2]
  g := ![0, 1, 0, 2, 1]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

/-- The profile of the source outer. -/
def n11OutS : Profile 1 where
  r := ![1, 2]
  g := ![0]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

/-- The profile of the mate outer. -/
def n11OutM : Profile 1 where
  r := ![2, 1]
  g := ![0]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

theorem n11OuterS_connected : IsConnectedSkew n11OuterS := by decide +kernel
theorem n11OuterM_connected : IsConnectedSkew n11OuterM := by decide +kernel
theorem n11OuterS_span : span n11OuterS = 3 := by decide +kernel
theorem n11Src_span : Prof.span n11Src = 11 := by decide +kernel
theorem n11Mate_span : Prof.span n11Mate = 11 := by decide +kernel

theorem n11Src_composite :
    n11Src.cells = translate (2, 7) (pairMark.compose n11OuterS) := by decide +kernel

theorem n11Mate_composite :
    n11Mate.cells = translate (2, 7) (pairMark.compose n11OuterM) := by decide +kernel

theorem n11OutS_normalize :
    SkewGluing.normalize n11OutS.cells = SkewGluing.normalize n11OuterS := by decide +kernel

theorem n11OutM_normalize :
    SkewGluing.normalize n11OutM.cells = SkewGluing.normalize n11OuterM := by decide +kernel

theorem n11OutS_xi : ∀ i, n11OutS.xi i = ![3, 2] i := by decide +kernel
theorem n11OutS_zeta : ∀ i, n11OutS.zeta i = ![2, 0] i := by decide +kernel
theorem n11OutM_xi : ∀ i, n11OutM.xi i = ![3, 1] i := by decide +kernel
theorem n11OutM_zeta : ∀ i, n11OutM.zeta i = ![1, 0] i := by decide +kernel

/-- The outers have equal skew Schur functions (`s_{(2,2)/(1)} = s_{(2,1)}`). -/
theorem n11_outer_schur : n11OutS.schur = n11OutM.schur := by
  unfold Profile.schur
  simp only [n11OutS_xi, n11OutS_zeta, n11OutM_xi, n11OutM_zeta]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

theorem n11_outer_cellSchur : cellSchur n11OuterS = cellSchur n11OuterM := by
  have h1 : cellSchur n11OuterS = n11OutS.schur := by
    rw [← cellSchur_normalize n11OuterS, ← n11OutS_normalize, cellSchur_normalize,
      cellSchur_cells]
  have h2 : cellSchur n11OuterM = n11OutM.schur := by
    rw [← cellSchur_normalize n11OuterM, ← n11OutM_normalize, cellSchur_normalize,
      cellSchur_cells]
  rw [h1, h2, n11_outer_schur]

/-- **The skew Schur functions of the source and the mate are equal.** -/
theorem n11Schur : n11Src.schur = n11Mate.schur := by
  have h1 : cellSchur n11Src.cells = cellSchur (pairMark.compose n11OuterS) := by
    rw [n11Src_composite, cellSchur_translate]
  have h2 : cellSchur n11Mate.cells = cellSchur (pairMark.compose n11OuterM) := by
    rw [n11Mate_composite, cellSchur_translate]
  have h3 := cellSchur_compose_eq pairMark_legal n11OuterS_connected n11OuterM_connected
    n11_outer_cellSchur
  have := h1.trans (h3.trans h2.symm)
  rwa [cellSchur_cells, cellSchur_cells] at this

/-- The chart of the source. -/
def n11Chart : Chart := ⟨n11OuterS, pairMark⟩

theorem n11Chart_proper : IsProperLegalOfPitch n11Chart 3 :=
  ⟨⟨n11OuterS_connected, by decide +kernel, by decide +kernel, pairMark_legal⟩, by
    change pairMark.period = ((3 : ℕ) : ℤ)
    exact pairMark_period⟩

theorem n11Src_chartOf : n11Chart.IsChartOf n11Src.cells :=
  ⟨(2, 7), n11Src_composite⟩

/-- The first and last windows of source and mate agree. -/
theorem n11_windows : WindowsAgree 3 n11Src.cells n11Mate.cells :=
  ⟨⟨0, by decide +kernel⟩, ⟨0, by decide +kernel⟩⟩

/-! ### The head `1` of the mate -/

theorem n11Mate_height_two : heightB n11Mate.cells 2 = 1 := by decide +kernel
theorem n11Mate_height_five : heightB n11Mate.cells 5 = 1 := by decide +kernel
theorem n11Mate_height_six : heightB n11Mate.cells 6 = 1 := by decide +kernel
theorem n11Mate_height_eight : heightB n11Mate.cells 8 = 1 := by decide +kernel

theorem n11Mate_cols : profCols n11Mate = {1, 3, 6, 7, 9} := by decide +kernel
theorem n11Mate_rows : profRows n11Mate = {2, 5, 6, 8, 9} := by decide +kernel

/-- The head `1` of the mate is cut at `3` and `6` in both readings, and the plain board is also
cut at `7`. -/
theorem n11Mate_cuts :
    IsCut (Prof.properPaddedInverse n11Mate) 3 ∧ IsCut (Prof.properPaddedInverse n11Mate) 6 ∧
    IsCut (antiT (Prof.properPaddedInverse n11Mate)) 3 ∧
    IsCut (antiT (Prof.properPaddedInverse n11Mate)) 6 ∧
    IsCut (Prof.properPaddedInverse n11Mate) 7 := by
  have hsp := n11Mate_span
  have c3 : IsCut (Prof.properPaddedInverse n11Mate) 3 :=
    isCut_properPadded_generic n11Mate (by norm_num) (by rw [hsp]; norm_num) n11Mate_height_two
  have c6 : IsCut (Prof.properPaddedInverse n11Mate) 6 :=
    isCut_properPadded_generic n11Mate (by norm_num) (by rw [hsp]; norm_num) n11Mate_height_five
  have c7 : IsCut (Prof.properPaddedInverse n11Mate) 7 :=
    isCut_properPadded_generic n11Mate (by norm_num) (by rw [hsp]; norm_num) n11Mate_height_six
  have c9 : IsCut (Prof.properPaddedInverse n11Mate) 9 :=
    isCut_properPadded_generic n11Mate (by norm_num) (by rw [hsp]; norm_num) n11Mate_height_eight
  refine ⟨c3, c6, Ribbon.isCut_antiT_of _ (by omega) ?_, Ribbon.isCut_antiT_of _ (by omega) ?_, c7⟩
  · have : Prof.span n11Mate + 1 - 3 = 9 := by rw [hsp]
    rw [this]; exact c9
  · have : Prof.span n11Mate + 1 - 6 = 6 := by rw [hsp]
    rw [this]; exact c6

/-- The plain corner of the head `1` is nonzero. -/
theorem n11Mate_corner :
    blk (Prof.properPaddedInverse n11Mate) 3 3 (2 + 1) 0 (Fin.last 2) ≠ 0 := by
  refine corner_ne_zero_of_flags n11Mate (by rw [n11Mate_span]; norm_num) n11Mate_cuts.1
    (by simpa using n11Mate_cuts.2.1) ?_ ?_ ?_ ?_
  · rw [n11Mate_cols]; decide
  · intro k h1 h2
    rw [n11Mate_cols]
    interval_cases k <;> decide
  · rw [n11Mate_rows]; decide
  · intro k h1
    rw [n11Mate_rows]
    interval_cases k <;> decide

/-- The turned corner of the head `1` is zero: it is the plain corner at `6`, and the board is cut
at `7`. -/
theorem n11Mate_turned_corner :
    blk (antiT (Prof.properPaddedInverse n11Mate)) 3 3 (2 + 1) 0 (Fin.last 2) = 0 := by
  rw [corner_blk_antiT (a := 6) (by rw [n11Mate_span])]
  exact corner_zero_of_cut_in (by rw [n11Mate_span]; norm_num) n11Mate_cuts.2.2.2.2 (by norm_num)
    (by norm_num)

/-- The cap table of the mate at the blocks `0` and `3`, for the base `(b, 1, 0, {2}, {0})`. -/
theorem n11Mate_capTable :
    IsBase .b 1 0 {2} {0} ∧
    headLists (wordX n11Mate.cells) (wordY n11Mate.cells) 3 2 0 = slotHead .b 1 0 {2} {0} 0 1 ∧
    headLists (wordX n11Mate.cells) (wordY n11Mate.cells) 3 2 3 = slotHead .b 1 0 {2} {0} 1 0 := by
  obtain ⟨-, h00, -, h10⟩ :=
    capTable_VV (s := 1) (t := 0) (R := {2}) (C := {0}) (by decide) (by decide)
  refine ⟨by unfold IsBase; decide, ?_, ?_⟩
  · rw [(capTable_VV (s := 1) (t := 0) (R := {2}) (C := {0}) (by decide) (by decide)).1]
    decide +kernel
  · rw [h10]
    decide +kernel

/-- The neutral cap `0 1` of the base `(b, 1, 0, {2}, {0})`: one more column than rows, and every
prefix has at least one more column. -/
theorem n11_cap_prefix :
    (slotHead .b 1 0 {2} {0} 0 1).2.card = (slotHead .b 1 0 {2} {0} 0 1).1.card + 1 ∧
    (∀ x, prefixCount (slotHead .b 1 0 {2} {0} 0 1).1 x + 1 ≤
      prefixCount (slotHead .b 1 0 {2} {0} 0 1).2 x) := by
  obtain ⟨h01, -, -, -⟩ :=
    capTable_VV (s := 1) (t := 0) (R := {2}) (C := {0}) (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · rw [h01]; decide
  · rw [h01]
    intro x
    unfold prefixCount
    rcases Nat.lt_or_ge x 3 with hx | hx
    · interval_cases x <;> decide
    · have e1 : Finset.filter (fun r => r ≤ x) (({2}, {1, 0}) : Finset ℕ × Finset ℕ).1 =
          (({2}, {1, 0}) : Finset ℕ × Finset ℕ).1 :=
        Finset.filter_true_of_mem (by intro y hy; simp at hy; omega)
      have e2 : Finset.filter (fun r => r ≤ x) (({2}, {1, 0}) : Finset ℕ × Finset ℕ).2 =
          (({2}, {1, 0}) : Finset ℕ × Finset ℕ).2 :=
        Finset.filter_true_of_mem (by intro y hy; simp at hy; omega)
      rw [e1, e2]; decide

/-- **`lem:native-pair` at a doubly free head with a spanning member, with every hypothesis of
`freeHead_dev_of_chart_one` discharged.**  The head `1` of `n11Mate` (the chart source `n11Src` of
pitch `3`, width `2`, outer span `3`): the plain corner is nonzero, the turned corner is zero, the
head is cut in both readings at `3` and `6`, the end windows of source and mate agree, and the cap
table is that of the base `(b, 1, 0, {2}, {0})`. -/
theorem n11_freeHead_dev : Cell.headDev (Prof.properPaddedInverse n11Mate) 3 2 1 = 0 := by
  obtain ⟨hb, hI, hT⟩ := n11Mate_capTable
  obtain ⟨hcI, hfI⟩ := n11_cap_prefix
  obtain ⟨hZ0, hZ1⟩ := exists_neutral_padded_images (w := 2) hb (by decide) (by decide)
    (by norm_num) (by norm_num) hcI hfI
  have hspD : span n11Chart.D = 3 := n11OuterS_span
  refine freeHead_dev_of_chart_one (χ := n11Chart) (F := n11Src.cells) (a := 3) (t := 1) (w := 2)
    n11Chart_proper n11Src_chartOf n11Src n11Mate n11Schur 0 (by rw [translate_zero])
    n11_windows rfl rfl le_rfl (by rw [hspD]; norm_num) (by norm_num) hb ?_ ?_ n11Mate_cuts.1
    (by simpa using n11Mate_cuts.2.1) n11Mate_cuts.2.2.1 (by simpa using n11Mate_cuts.2.2.2.1)
    n11Mate_corner n11Mate_turned_corner hZ0 hZ1
  · exact hI
  · rw [hspD]; exact hT

/-- The windows of the mark `pairMark.E` against the mate (`lem:windows`). -/
theorem n11_windowsE : WindowsAgree 3 n11Chart.ω.E n11Mate.cells :=
  ⟨⟨(-3, -5), by decide +kernel⟩, ⟨(0, -8), by decide +kernel⟩⟩

/-- **`lem:native-pair` at the head `1` of the `N = 11` mate, first sentence**: the hypotheses of
`lem_native_pair_chart` hold (the product condition is vacuous, the turned corner being zero), and the
window flags of the head are those of a neutral choice of a base of the cap table. -/
theorem n11_native_pair_flags :
    ∃ (cs : SkewGluing.AttachCase) (s t' : ℕ) (R Cb : Finset ℕ), IsBase cs s t' R Cb ∧
      ∃ e : ℤ, (e = 0 ∨ e = 1) ∧ ∀ h : 3 + (2 + 1) ≤ Prof.span n11Mate + 1,
        ((winSel 3 2 h (properBoardPair n11Mate).I).image Fin.val,
          (winSel 3 2 h (properBoardPair n11Mate).C).image Fin.val) = slotHead cs s t' R Cb e e := by
  have hspD : span n11Chart.D = 3 := n11OuterS_span
  obtain ⟨cs, s, t', R, Cb, hb, h1, -⟩ := lem_native_pair_chart (χ := n11Chart) (F := n11Src.cells)
    (a := 3) (t := 1) (w := 2) n11Chart_proper n11Src_chartOf n11Src n11Mate n11Schur 0
    (by rw [translate_zero]) n11_windowsE rfl rfl le_rfl (by rw [hspD]; norm_num) (by norm_num)
    n11Mate_cuts.1 (by simpa using n11Mate_cuts.2.1) n11Mate_cuts.2.2.1
    (by simpa using n11Mate_cuts.2.2.2.1) (fun _ h => absurd n11Mate_turned_corner h)
  obtain ⟨⟨e, he, hfl, -⟩, -⟩ := h1 n11Mate_corner
  exact ⟨cs, s, t', R, Cb, hb, e, he, fun _ => hfl⟩

end SkewRestorationClock.Compensation
