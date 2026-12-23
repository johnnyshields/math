/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryLiveHeads

/-!
# Non-vacuity witnesses for the word-level statements of the balanced sector

Concrete small ribbons that discharge every hypothesis of `calibrated_words_unique`,
`tts_turned_words_reflect`, `tts_zero_flags_words` and `tts_band_of_board_flags`.  The ribbons are
`witU`, a row of three cells (span `3`), and `witH`, a six-cell ribbon of span `6 = 1 * 3 + 3`
whose first window deletes the row slot `3` and whose last window deletes no column (`y = 0`); and
a row of five cells with grid data `M = 2`, `p = 2`, `w = 1`.  Each witness is an `example` that
uses the theorem, so the hypotheses are instantiated and not only assumed.
-/

namespace SkewRestorationBash

open SkewGluing

/-- A row of three cells, connected and of span `3`. -/
def witU : Diagram := {(0, 0), (1, 0), (2, 0)}

/-- A six-cell ribbon of span `6`. -/
def witH : Diagram := {(0, 0), (1, 0), (2, 0), (2, -1), (3, -1), (4, -1)}

/-- A row of five cells, connected and of span `5`. -/
def witRow : Diagram := {(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)}

theorem wit_connected : IsConnectedSkew witU ∧ IsConnectedSkew witH ∧ IsConnectedSkew witRow := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- The mate `witH` calibrates `witU`: the first window deletes the row slot `3`, the last window
the column slot `0`, with `M = 1`, `p = 3`, `w = 3`. -/
theorem wit_calibrated : OrdinaryCapCalibratedWords witH witU 1 3 3 3 0 := by
  constructor
  · intro k hk0 hkw
    interval_cases k <;> decide
  · intro k hk0 hkw
    interval_cases k <;> decide

/-- `calibrated_words_unique` with both calibrations given by `wit_calibrated`. -/
example : ∀ k : ℤ, 0 ≤ k → k ≤ 3 → Xw witU k = Xw witU k ∧ Yw witU k = Yw witU k :=
  calibrated_words_unique wit_calibrated wit_calibrated (by decide) (by decide) (by decide)
    (by decide)

/-- `tts_turned_words_reflect` at `k = 1`, `c = 2`. -/
example :
    Xw (rotate witH) (((1 : ℕ) * 3 + 2 : ℕ) : ℤ) = Yw witH ((((1 : ℕ) - 1) * 3 + (3 - 2) : ℕ) : ℤ) ∧
      Yw (rotate witH) (((1 : ℕ) * 3 + 2 : ℕ) : ℤ) =
        Xw witH ((((1 : ℕ) - 1) * 3 + (3 - 2) : ℕ) : ℤ) :=
  tts_turned_words_reflect (H := witH) (M := 1) (p := 3) (w := 3) (k := 1) (c := 2)
    (wit_connected.2.1) (by decide) (by omega) (by omega)

/-- A diagram whose first window has the zero words of `witU` for the slots `(1, 2)`. -/
def witZ : Diagram := {(2, 0), (3, 0), (2, 1), (3, 1)}

/-- `tts_zero_flags_words` on the candidate boards of `witU` with the slots `(1, 2)`; the words of
`witZ` over its first window are the zero words. -/
example : ∃ (V Z : OrdinaryGapBoard (physicalRawMatrix (3 + 1))) (a t' : Fin (3 + 1)),
    ∀ i : Fin (3 + 1), (i ∈ Z.rows ↔ Xw witZ (((0 + i.val : ℕ)) : ℤ) = 1) ∧
      (i ∈ Z.cols ↔ Yw witZ (((0 + i.val : ℕ)) : ℤ) = 1) := by
  obtain ⟨V, Z, Vo, Zo, hV, hZr, hZc, -⟩ := tts_candidate_boards (U := witU) (w := 3) (s := 1)
    (t := 2) wit_connected.1 (by decide)
    (by rw [SkewRibbonPeriod.mem_betaX_iff_Xw wit_connected.1]; exact ⟨by decide, by decide, by decide⟩)
    (by rw [SkewRibbonPeriod.mem_betaY_iff_Yw wit_connected.1]; exact ⟨by decide, by decide, by decide⟩)
  refine ⟨V, Z, 1, 2, fun i => ?_⟩
  exact tts_zero_flags_words (D := witZ) wit_connected.1 (by decide) V Z 0 1 2 hV hZr hZc
    (by decide) (by decide)
    (fun c hc => by
      have hc' : c ≤ 3 := hc
      interval_cases c <;> decide) i

/-- `tts_band_of_board_flags` on the five-cell row with `M = 2`, `p = 2`, `w = 1`, at the pin
`j = 1`, using the board that `tts_read_band_board` returns. -/
example : True := by
  have hD := wit_connected.2.2
  have hspan : (span witRow : ℤ) = ((4 + 1 : ℕ) : ℤ) := by decide
  have hTop : (cellProfile witRow).2.xi 0 = ((4 + 1 : ℕ) : ℤ) :=
    (SkewRibbonPeriod.span_eq_xi_zero hD).symm.trans hspan
  have hcuts : OrdinaryRibbonGridCuts witRow 2 2 1 := by
    refine ⟨fun j hj hjM => ?_, fun j hjM => ?_⟩
    · interval_cases j
      · exact (physical_square_cut_after_iff_word_height hD (w := 1) (by decide)).mpr (by decide)
      · exact (physical_square_cut_after_iff_word_height hD (w := 3) (by decide)).mpr (by decide)
    · interval_cases j
      · exact (physical_square_cut_after_iff_word_height hD (w := 1) (by decide)).mpr (by decide)
      · exact (physical_square_cut_after_iff_word_height hD (w := 3) (by decide)).mpr (by decide)
  obtain ⟨hg, B, hB, -⟩ := tts_read_band_board (D := witRow) hD hTop (M := 2) (p := 2) (w := 1)
    (by decide) (by decide) hcuts (j := 1) (by decide) (by decide)
  have := tts_band_of_board_flags (⟨witRow, hTop⟩ : NoTailRead 4) hD (M := 2) (p := 2) (w := 1)
    (by decide) (by decide) hcuts (j := 1) (by decide) (by decide) B hB
  trivial

end SkewRestorationBash
