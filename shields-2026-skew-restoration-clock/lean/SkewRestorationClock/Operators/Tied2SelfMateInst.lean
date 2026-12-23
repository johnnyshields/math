/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Tied2SelfMate

/-!
# Witnesses of the case-split theorems at `twoChart`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`).  `two_selfMate_witness`: `otherPos_selfMate` at `twoChart` (mate equal to
the source) with every hypothesis produced (chart facts, `hnosp` by the cuts at `9`, `hmax` from
`readSig_unique`), giving `OtherColorStartsPos` for the boards of `twoProfile` and every color.
`two_witness_gen2`: `ribbonSelIncl_of_cases_gen2` at `twoChart` with every hypothesis discharged
(`two_selIncl`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock SkewRestorationClock.Ribbon
  SkewRestorationClock.Words

theorem two_selfMate_witness (s : Lambda) :
    ∃ (CF IF CH IH : Finset (Fin (Prof.span twoProfile + 1))) (eF : CF ≃ IF) (eH : CH ≃ IH),
      OtherColorStartsPos eF eH s 6 5 2 2 := by
  obtain ⟨hnum1, hw5, -, -, -⟩ := twoChart_numbers
  obtain ⟨CF, IF, CH, IH, hF, hH, -⟩ := span_head_boards twoProfile twoProfile rfl rfl
  obtain ⟨eF, heF⟩ := exists_sorted_pairing (padded_card_eq hF)
  have hwF := padded_col_le_row hF eF heF
  obtain ⟨eH, heH⟩ := exists_sorted_pairing (padded_card_eq hH)
  have hwH := padded_col_le_row hH eH heH
  refine ⟨CF, IF, CH, IH, eF, eH, ?_⟩
  have key := otherPos_selfMate (χ := twoChart) (p := 6) twoChart_isProperLegalOfPitch twoChart_chartOf
    twoChart_isRibbon twoProfile (0, 0) twoChart_parent0 (by rw [hw5]; omega)
    (fun t h1 h2 => by
      have : t = 1 := by rw [hnum1] at h2; omega
      subst this
      rw [hw5]
      exact ⟨blk_corner_zero_of_cut _ two_cuts9 (by omega) (by omega),
        blk_corner_zero_of_cut _ two_cuts9T (by omega) (by omega)⟩)
    hF hH eF eH heF hwF heH hwH (t := 1) le_rfl (by rw [hnum1]; omega) (d := 2)
    (fun d' h1 h2 => ⟨fun h => by have := readSig_unique two_readSig_plain h; omega,
      fun h => by have := readSig_unique two_readSig_turned h; omega⟩) s
  rw [hw5, hnum1] at key
  exact key

/-- `ribbonSelIncl_of_cases_gen2` at `twoChart`, every hypothesis discharged. -/
theorem two_witness_gen2 (hwz : 0 + (twoChart.ω.width + 1) ≤ Prof.span twoProfile + 1) :
    (∀ j, 1 ≤ j → j < 1 + 1 →
        ∀ hws : j * 6 + (twoChart.ω.width + 1) ≤ Prof.span twoProfile + 1,
        Incl twoChart.ω.width (j * 6) hwz hws
          (Finset.univ.image (Prof.properCol twoProfile))
          (Finset.univ.image (Prof.properRow twoProfile))) ∧
      (∀ j, 1 ≤ j → j < 1 + 1 →
        ∀ hws : (1 + 1 - j) * 6 + (twoChart.ω.width + 1) ≤ Prof.span twoProfile + 1,
        Incl twoChart.ω.width ((1 + 1 - j) * 6) hwz hws
          ((Finset.univ.image (Prof.properRow twoProfile)).map Fin.revPerm.toEmbedding)
          ((Finset.univ.image (Prof.properCol twoProfile)).map Fin.revPerm.toEmbedding)) :=
  two_selIncl hwz

end SkewRestorationClock.Operators
