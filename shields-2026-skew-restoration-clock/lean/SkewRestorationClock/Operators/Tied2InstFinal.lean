/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Tied2InstBoard

/-!
# Non-vacuity of `lem_tied_chart_final'`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`).

`tied_instance`: `lem_tied_chart_final'` applies to the chart `tiedChart` (outer domino, inner of period
`4` and width `3`, `M = 2`), its source profile `tiedProfile` and the mate `tiedProfile` itself, at the
head `t = 1` with the signature of span `d = 1`.  Every hypothesis is discharged: the chart (legality by
kernel evaluation), the heights and cuts of the source word (`hnosp`, `hcutM`), the window selections of
both readings (`hspanp`, `hspanm`) and the span-one profiles (`hassoc`).  A chart with `d > 0` needs
`w ≥ 2 d + 1 ≥ 3` (`tied_hsep`); `w = 3`, `d = 1` is the smallest case.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock SkewRestorationClock.Ribbon
  SkewRestorationClock.Words

theorem tied_natC : natC tiedProfile = {2, 4, 6, 8, 10} := by decide +kernel

theorem tied_natR : natR tiedProfile = {3, 5, 7, 9, 10} := by decide +kernel

/-- The plus reading: the window `[4, 5]` has the column `4`, the row `5` and nothing else. -/
theorem tied_spanp (hw : 1 * 4 + (1 + 1) ≤ Prof.span tiedProfile + 1)
    (CH IH : Finset (Fin (Prof.span tiedProfile + 1)))
    (hH : IsPaddedInverse (mulMat (Prof.span tiedProfile) jtSeries)
      (Prof.properPaddedInverse tiedProfile) CH IH) :
    (0 : Fin (1 + 1)) ∈ winSel (1 * 4) 1 hw CH ∧ Fin.last 1 ∈ winSel (1 * 4) 1 hw IH ∧
      NoStart (winSel (1 * 4) 1 hw CH) (winSel (1 * 4) 1 hw IH) := by
  obtain ⟨e1, e2⟩ := padded_sel_unique hH (Prof.isPaddedInverse_properPaddedInverse tiedProfile)
  have hC : natSet CH = natC tiedProfile := by rw [e1, natSet_image_properCol]
  have hI : natSet IH = natR tiedProfile := by rw [e2, natSet_image_properRow]
  refine ⟨?_, ?_, noStart_of_zero ?_⟩
  · rw [mem_winSel_iff, hC, tied_natC]; decide +kernel
  · rw [mem_winSel_iff, hI, tied_natR]; decide +kernel
  · intro s hs
    rw [mem_winSel_iff, hC, tied_natC] at hs
    obtain ⟨k, hk⟩ := s
    have hk2 : k < 2 := hk
    interval_cases k
    · rfl
    · simp at hs

/-- The minus reading: the window `[4, 5]` of the turned board. -/
theorem tied_spanm (hw : 1 * 4 + (1 + 1) ≤ Prof.span tiedProfile + 1)
    (CH IH : Finset (Fin (Prof.span tiedProfile + 1)))
    (hH : IsPaddedInverse (mulMat (Prof.span tiedProfile) jtSeries)
      (antiT (Prof.properPaddedInverse tiedProfile)) CH IH) :
    (0 : Fin (1 + 1)) ∈ winSel (1 * 4) 1 hw CH ∧ Fin.last 1 ∈ winSel (1 * 4) 1 hw IH ∧
      NoStart (winSel (1 * 4) 1 hw CH) (winSel (1 * 4) 1 hw IH) := by
  obtain ⟨hA, -, -⟩ := board_antiT (Prof.isPaddedInverse_properPaddedInverse tiedProfile)
    (Prof.properPadded_zero_notMem tiedProfile) (Prof.properPadded_last_notMem tiedProfile)
  obtain ⟨e1, e2⟩ := padded_sel_unique hH hA
  have hC : ∀ y, y ∈ natSet CH ↔ y ≤ 11 ∧ 11 - y ∈ natR tiedProfile := fun y => by
    rw [e1, mem_natSet_map_rev, natSet_image_properRow]
    exact Iff.rfl
  have hI : ∀ y, y ∈ natSet IH ↔ y ≤ 11 ∧ 11 - y ∈ natC tiedProfile := fun y => by
    rw [e2, mem_natSet_map_rev, natSet_image_properCol]
    exact Iff.rfl
  refine ⟨?_, ?_, noStart_of_zero ?_⟩
  · rw [mem_winSel_iff, hC, tied_natR]; decide +kernel
  · rw [mem_winSel_iff, hI, tied_natC]; decide +kernel
  · intro s hs
    rw [mem_winSel_iff, hC, tied_natR] at hs
    obtain ⟨k, hk⟩ := s
    have hk2 : k < 2 := hk
    interval_cases k
    · rfl
    · simp at hs

/-- **The hypotheses of `lem_tied_chart_final'` hold at the smallest tied instance**, so its conclusion
is a statement about a nonempty family. -/
theorem tied_instance :
    ∃ CH IH : Finset (Fin (Prof.span tiedProfile + 1)),
      IsPaddedInverse (mulMat (Prof.span tiedProfile) jtSeries)
        (Prof.properPaddedInverse tiedProfile) CH IH := by
  have hw3 := tiedChart_numbers.2.1
  have hM2 := tiedChart_numbers.1
  obtain ⟨CH, IH, hH, -⟩ := lem_tied_chart_final' (χ := tiedChart) (p := 4)
    tiedChart_isProperLegalOfPitch tiedChart_isChartOf tiedChart_isRibbon tiedProfile tiedProfile
    (-2, 2) tiedChart_parent rfl rfl (t := 1) (d := 1) le_rfl (by rw [hM2]; omega) (by omega)
    (by rw [hw3]; omega)
    (fun t h1 h2 => by
      have : t = 1 := by rw [hM2] at h2; omega
      subst this
      exact tiedProfile_nosp _ hw3)
    tiedProfile_cuts
    (fun hw CH IH h => tied_spanp hw CH IH h)
    (fun hw CH IH h => tied_spanm hw CH IH h)
    (fun P P' hs hs' _ _ => tied_hassoc P P' hs hs')
  exact ⟨CH, IH, hH⟩

end SkewRestorationClock.Operators
