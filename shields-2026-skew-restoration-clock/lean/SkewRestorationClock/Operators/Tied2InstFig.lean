/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Statements.Witness
import SkewRestorationClock.Operators.Tied2InstFinal
import SkewRestorationClock.Operators.Tied2CaseSplit
import SkewRestorationClock.Operators.Tied2Flip
import SkewRestorationClock.Operators.Tied2UniqueChart
import SkewRestorationClock.Operators.Tied2RotCast

/-!
# Non-vacuity of the largest-once case at the figure chart

Formalizes the case hypotheses of `ribbonSelIncl_largestOnce_flip` at the figure chart
(`figureChart`, outer domino on the chart-figure inner of period `3` and width `2`, parent of span
`8 = 2 · 3 + 2`, `M = 2`).  `figureProfile` is the profile of the parent (`ξ = (8, 7, 4, 1)`,
`ζ = (6, 3, 1, 0)`); the only internal head `t = 1` is the window `[3, 5]`.

The head has a column at the local position `0` and a row at `1` in the plain reading, so it has an initial
signature of span `d = 1 < w = 2` there; the turned reading has none.  So the mate (equal to the source)
has no spanning internal head (`figure_nosp`) and a largest signature of span `1` occurs once, in the plain
read (`figure_largestOnce`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock SkewRestorationClock.Ribbon
  SkewRestorationClock.Words

/-- The profile of the figure parent: row lengths `2, 4, 3, 1`, overlaps minus one `1, 1, 0`. -/
def figureProfile : Profile 3 where
  r := ![2, 4, 3, 1]
  g := ![1, 1, 0]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

theorem figureProfile_span : Prof.span figureProfile = 8 := by decide +kernel

theorem figureChart_parent : figureChart.parent = translate (-3, -3) figureProfile.cells := by
  decide +kernel

theorem figureChart_isRibbon : SkewRestorationClock.Ribbon.IsRibbon figureChart.D := by
  unfold SkewRestorationClock.Ribbon.IsRibbon
  exact ⟨by decide +kernel, by decide +kernel⟩

theorem figure_natC : natC figureProfile = {1, 3, 6} := by decide +kernel

theorem figure_natR : natR figureProfile = {1, 4, 7} := by decide +kernel

theorem figure_cut5 : IsCut (Prof.properPaddedInverse figureProfile) 5 :=
  isCut_properPadded figureProfile (by omega) (by rw [figureProfile_span]; omega) (by decide +kernel)

theorem figure_cut3 : IsCut (Prof.properPaddedInverse figureProfile) 3 :=
  isCut_properPadded figureProfile (by omega) (by rw [figureProfile_span]; omega) (by decide +kernel)

/-- Row `3` of the turned board vanishes: the position `3` is not a selected column of the turned board. -/
theorem figure_turned_row3 (k : ℕ) :
    ext (antiT (Prof.properPaddedInverse figureProfile)) 3 k = 0 := by
  obtain ⟨hA, -, -⟩ := board_antiT (Prof.isPaddedInverse_properPaddedInverse figureProfile)
    (Prof.properPadded_zero_notMem _) (Prof.properPadded_last_notMem _)
  unfold ext
  split_ifs with h
  · apply hA.row_eq_zero
    intro hmem
    have : (3 : ℕ) ∈ natSet ((Finset.univ.image (Prof.properRow figureProfile)).map
        Fin.revPerm.toEmbedding) := (mem_natSet _ _).mpr ⟨_, hmem, rfl⟩
    rw [mem_natSet_map_rev, natSet_image_properRow, figure_natR, figureProfile_span] at this
    revert this
    decide +kernel
  · rfl

/-- The window `[3, 4]` of the plain board is spanning: its corner is nonzero. -/
theorem figure_corner_plain :
    blk (Prof.properPaddedInverse figureProfile) (1 * 3) (1 * 3) (1 + 1) 0 (Fin.last 1) ≠ 0 := by
  have hw : 1 * 3 + (1 + 1) ≤ Prof.span figureProfile + 1 := by rw [figureProfile_span]; omega
  have hH := Prof.isPaddedInverse_properPaddedInverse figureProfile
  have hC : natSet (Finset.univ.image (Prof.properCol figureProfile)) = natC figureProfile :=
    natSet_image_properCol _
  have hI : natSet (Finset.univ.image (Prof.properRow figureProfile)) = natR figureProfile :=
    natSet_image_properRow _
  have hp0 : (0 : Fin (1 + 1)) ∈ winSel (1 * 3) 1 hw
      (Finset.univ.image (Prof.properCol figureProfile)) := by
    rw [mem_winSel_iff, hC, figure_natC]; decide +kernel
  have hpl : Fin.last 1 ∈ winSel (1 * 3) 1 hw (Finset.univ.image (Prof.properRow figureProfile)) := by
    rw [mem_winSel_iff, hI, figure_natR]; decide +kernel
  have hst : NoStart (winSel (1 * 3) 1 hw (Finset.univ.image (Prof.properCol figureProfile)))
      (winSel (1 * 3) 1 hw (Finset.univ.image (Prof.properRow figureProfile))) := by
    refine noStart_of_zero ?_
    intro s hs
    rw [mem_winSel_iff, hC, figure_natC] at hs
    obtain ⟨k, hk⟩ := s
    have hk2 : k < 2 := hk
    interval_cases k
    · rfl
    · simp at hs
  obtain ⟨n, P, hs, hhead, -, -⟩ := window_profile (by omega) hw hH (by simpa using figure_cut3)
    (by simpa using figure_cut5) hp0 hpl hst
  rw [corner_of_spanning hhead]
  exact inv_ne_zero (chi_ne_zero P (by omega) hs)

/-- **The corners of the head block at `t = 1` vanish in both readings** (`hnosp` for the mate equal to the
source). -/
theorem figure_nosp (w : ℕ) (hw : w = 2) :
    blk (Prof.properPaddedInverse figureProfile) (1 * 3) (1 * 3) (w + 1) 0 (Fin.last w) = 0 ∧
      blk (antiT (Prof.properPaddedInverse figureProfile)) (1 * 3) (1 * 3) (w + 1) 0 (Fin.last w) =
        0 := by
  subst hw
  refine ⟨blk_corner_zero_of_cut _ figure_cut5 (by omega) (by omega), ?_⟩
  have := figure_turned_row3 5
  simpa [blk, Fin.last] using this

/-- **A largest signature of span `1` occurs once at the head `t = 1`**, in the plain read. -/
theorem figure_largestOnce :
    LargestOnce (Prof.properPaddedInverse figureProfile)
      (antiT (Prof.properPaddedInverse figureProfile)) (1 * 3) 2 := by
  refine ⟨1, by omega, by omega, Or.inl ⟨by simpa using figure_cut5, figure_corner_plain⟩, ?_, ?_⟩
  · intro d' h1 h2
    have : d' = 2 := by omega
    subst this
    refine ⟨fun h => h.2 ?_, fun h => h.2 ?_⟩
    · exact blk_corner_zero_of_cut _ figure_cut5 (by omega) (by omega)
    · have := figure_turned_row3 5
      simpa [blk, Fin.last] using this
  · rintro ⟨-, h2, -⟩
    apply h2.2
    have := figure_turned_row3 4
    simpa [blk, Fin.last] using this

/-- **The hypotheses of `incl_all_of_largestOnce` hold at the figure chart**, with the mate equal to the
source, so its conclusion is a statement about a nonempty family: a color `s` of span `1`. -/
theorem figure_instance :
    ∃ (s : Lambda) (d : ℕ), Prime s ∧ 0 < d ∧ d ≤ 2 ∧ ColorSpan s d := by
  obtain ⟨-, hnum1, -, hnum2, -⟩ := figure_numbers
  obtain ⟨CF, IF, CH, IH, hF, hH, -⟩ := span_head_boards figureProfile figureProfile rfl rfl
  obtain ⟨eF, heF⟩ := exists_sorted_pairing (padded_card_eq hF)
  have hwF := padded_col_le_row hF eF heF
  obtain ⟨eH, heH⟩ := exists_sorted_pairing (padded_card_eq hH)
  have hwH := padded_col_le_row hH eH heH
  obtain ⟨s, d, hp, hd0, hdw, hCS, -⟩ := incl_all_of_largestOnce (χ := figureChart) (p := 3)
    figureChart_isProperLegalOfPitch figureChart_isChartOf figureChart_isRibbon figureProfile
    figureProfile (-3, -3) figureChart_parent rfl rfl (by rw [hnum2]; omega)
    (fun t h1 h2 => by
      have : t = 1 := by rw [hnum1] at h2; omega
      subst this
      exact figure_nosp _ hnum2)
    hF hH eF eH heF hwF heH hwH (t := 1) le_rfl (by rw [hnum1]; omega)
    (by rw [hnum2]; exact figure_largestOnce)
  exact ⟨s, d, hp, hd0, by rw [hnum2] at hdw; exact hdw, hCS⟩

/-- **The hypotheses of `incl_all_of_largestOnce` hold at the half-turn of the figure chart**, where the
signature is in the turned read. -/
theorem figure_instance_rot :
    ∃ (s : Lambda) (d : ℕ), Prime s ∧ 0 < d ∧ d ≤ 2 ∧ ColorSpan s d := by
  obtain ⟨-, hnum1, -, hnum2, -⟩ := figure_numbers
  obtain ⟨hχ', hF'', hD', ⟨v', hFeq'⟩, hS', hwid, hspan⟩ := rot_chart_data
    figureChart_isProperLegalOfPitch figureChart_isChartOf figureChart_isRibbon figureProfile
    figureProfile (-3, -3) figureChart_parent rfl
  have hm' : Prof.span figureProfile.rotate = Prof.span figureProfile.rotate := rfl
  obtain ⟨CF, IF, CH, IH, hF, hH, -⟩ := span_head_boards figureProfile.rotate figureProfile.rotate
    hS' hm'
  obtain ⟨eF, heF⟩ := exists_sorted_pairing (padded_card_eq hF)
  have hwF := padded_col_le_row hF eF heF
  obtain ⟨eH, heH⟩ := exists_sorted_pairing (padded_card_eq hH)
  have hwH := padded_col_le_row hH eH heH
  have hw2 : figureChart.rotate.ω.width = 2 := by rw [hwid, hnum2]
  have hM2 : span figureChart.rotate.D = 2 := by rw [hspan, hnum1]
  obtain ⟨s, d, hp, hd0, hdw, hCS, -⟩ := incl_all_of_largestOnce (χ := figureChart.rotate) (p := 3)
    hχ' hF'' hD' figureProfile.rotate figureProfile.rotate v' hFeq' hS' hm' (by rw [hw2]; omega)
    (fun t h1 h2 => by
      have : t = 1 := by rw [hM2] at h2; omega
      subst this
      rw [hw2]
      have h := figure_nosp 2 rfl
      rw [blk_rot, blk_rot_anti]
      exact ⟨h.2, h.1⟩)
    hF hH eF eH heF hwF heH hwH (t := 1) le_rfl (by rw [hM2]; omega)
    (by
      rw [hw2]
      obtain ⟨d0, hd01, hd02, hcar, hmax, hnot⟩ := figure_largestOnce
      refine ⟨d0, hd01, hd02, ?_, ?_, ?_⟩
      · rcases hcar with h | h
        · exact Or.inr ((readSig_rot_anti figureProfile _ _).mpr h)
        · exact Or.inl ((readSig_rot figureProfile _ _).mpr h)
      · intro d' h1 h2
        exact ⟨fun h => (hmax d' h1 h2).2 ((readSig_rot figureProfile _ _).mp h),
          fun h => (hmax d' h1 h2).1 ((readSig_rot_anti figureProfile _ _).mp h)⟩
      · rintro ⟨h1, h2, h3⟩
        apply hnot
        refine ⟨(readSig_rot_anti figureProfile _ _).mp h2, (readSig_rot figureProfile _ _).mp h1, ?_⟩
        rw [blk_rot, blk_rot_anti] at h3
        exact h3.symm)
  exact ⟨s, d, hp, hd0, by rw [hw2] at hdw; exact hdw, hCS⟩

end SkewRestorationClock.Operators
