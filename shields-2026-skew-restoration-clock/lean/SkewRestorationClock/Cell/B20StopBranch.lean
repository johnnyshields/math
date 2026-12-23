/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.FreeStopB20Final
import SkewRestorationClock.Cell.FreeStopB20Source
import SkewRestorationClock.Cell.AdmCellAllOff

/-!
# The stop-branch input of `prop:admission` at the `N = 20`b pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`, the single-stop signature case).

`b20_stop_branch_inputs` is the `hStop` input of `prop_admission_cell_off` for the chart source
`b20Partner`, the mate `b20Mate`, `p = 3`, `w = 2`, `k = 2`, with the same quantification (every board
datum `D` over the cast board, every weak pairing of the first head, every color `d`): the greatest
signature occurs once at the window `3`, the start counts of `StartCountsOff` hold at every color, and
both projection corners at `p` vanish.  The branch input is therefore satisfiable at a nonribbon chart
source.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Windows PowerSeries Matrix

set_option synthInstance.maxHeartbeats 1000000

/-- **`StartCountsOff` at the `N = 20`b pair**: the start indicators of the windows `3` and `0` of the mate
agree at every color and position, so the counts hold for every pairing and every color. -/
theorem b20_startCountsOff (D : EnterBoardData (Prof.span b20Partner) 2 3)
    (hLH : D.LH = castBoard b20Mate b20Mate_span_eq) {eF : D.CF ≃ D.IF}
    (heF : ∀ c d : D.CF, ((c : Fin (Prof.span b20Partner + 1)) : ℕ) <
      (d : Fin (Prof.span b20Partner + 1)) →
      ((eF c : Fin (Prof.span b20Partner + 1)) : ℕ) <
        ((eF d : Fin (Prof.span b20Partner + 1)) : ℕ))
    (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span b20Partner + 1)) : ℕ) ≤
      ((eF c : Fin (Prof.span b20Partner + 1)) : ℕ)) (d : ℕ) :
    StartCountsOff D heF hwF' d := by
  have hm := b20Mate_span_eq
  have hw0 : 0 + (2 + 1) ≤ Prof.span b20Partner + 1 := by rw [b20Partner_span]; norm_num
  intro e he hweak E _ hsum
  clear hsum
  revert hLH heF hwF' he hweak e eF
  rcases D with ⟨LF, LH, CF, IF, CH, IH, hF, hH, h0F, h0H, hlastF, hlastH, hχ, hws, cF1, cF2, cF0,
    cG1, cG2, cG0, cH1, cH2, cH0, cK1, cK2, cK0, hIp, hCp, hIm, hCm, hs1⟩
  intro hLH eF heF hwF' e he hweak
  change LH = castBoard b20Mate hm at hLH
  subst hLH
  exact Finset.sum_congr rfl fun l _ =>
    b20_start_eq hm hH he hweak hws hw0 cH1 cH2 _ _ E.hirr (l + 1)

/-- **The stop-branch input `hStop` of `prop_admission_cell_off` at the `N = 20`b pair.** -/
theorem b20_stop_branch_inputs (D : EnterBoardData (Prof.span b20Partner) 2 3)
    (hLF : D.LF = Prof.properPaddedInverse b20Partner)
    (hLH : D.LH = castBoard b20Mate b20Mate_span_eq) {eF : D.CF ≃ D.IF}
    (heF : ∀ c d : D.CF, ((c : Fin (Prof.span b20Partner + 1)) : ℕ) <
      (d : Fin (Prof.span b20Partner + 1)) →
      ((eF c : Fin (Prof.span b20Partner + 1)) : ℕ) <
        ((eF d : Fin (Prof.span b20Partner + 1)) : ℕ))
    (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span b20Partner + 1)) : ℕ) ≤
      ((eF c : Fin (Prof.span b20Partner + 1)) : ℕ)) (d : Fin (2 + 1))
    (h0 : 0 < (d : ℕ)) (h2 : (d : ℕ) < 2) (_hA : SrcAbove D heF hwF' d)
    (_hD : SrcDiffer D heF hwF' d) :
    (∀ j, 1 ≤ j → j < 2 → LargestOnceAt (Prof.properPaddedInverse b20Partner)
        (antiT (Prof.properPaddedInverse b20Partner)) (j * 3) 2 d) ∧ StartCountsOff D heF hwF' d ∧
      Operators.blk (projOp (Prof.span b20Partner) (castBoard b20Mate b20Mate_span_eq) jtSeries)
        (1 * 3) (1 * 3) (2 + 1) 0 (Fin.last 2) = 0 ∧
      Operators.blk (projOp (Prof.span b20Partner) (antiT (castBoard b20Mate b20Mate_span_eq))
        jtSeries) (1 * 3) (1 * 3) (2 + 1) 0 (Fin.last 2) = 0 := by
  have hm := b20Mate_span_eq
  have hd : (d : ℕ) = 1 := by omega
  have hcP : Operators.blk (projOp (Prof.span b20Mate) (Prof.properPaddedInverse b20Mate)
      jtSeries) 3 3 (2 + 1) 0 2 = 0 := by
    obtain ⟨-, -, hcornerP⟩ := b20Mate_terminal_enter.choose_spec
    have := b20Mate_terminal_corner
    rw [show Fin.last 2 = 2 from rfl] at this hcornerP
    rw [hcornerP, this]
  obtain ⟨tc3, -⟩ := b20Mate_turn_corners
  refine ⟨fun j h1 h2 => ?_, b20_startCountsOff D hLH heF hwF' d, ?_, ?_⟩
  · have : j = 1 := by omega
    subst this
    rw [hd]
    simpa using b20_largestOnceAt
  · rw [blk_projOp_cast b20Mate hm, show Fin.last 2 = 2 from rfl, one_mul]; exact hcP
  · rw [blk_projOp_cast_turn b20Mate hm, show Fin.last 2 = 2 from rfl, one_mul]; exact tc3

/-- The `hStop` input of `prop_admission_cell_off`, instantiated at the `N = 20`b pair and discharged. -/
theorem b20_hStop :
    ∀ (D : EnterBoardData (Prof.span b20Partner) 2 3), D.LF = Prof.properPaddedInverse b20Partner →
      D.LH = castBoard b20Mate b20Mate_span_eq → ∀ {eF : D.CF ≃ D.IF}
      (heF : ∀ c d : D.CF, ((c : Fin (Prof.span b20Partner + 1)) : ℕ) <
        (d : Fin (Prof.span b20Partner + 1)) →
        ((eF c : Fin (Prof.span b20Partner + 1)) : ℕ) <
          ((eF d : Fin (Prof.span b20Partner + 1)) : ℕ))
      (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span b20Partner + 1)) : ℕ) ≤
        ((eF c : Fin (Prof.span b20Partner + 1)) : ℕ)) (d : Fin (2 + 1)),
      0 < (d : ℕ) → (d : ℕ) < 2 → SrcAbove D heF hwF' d → SrcDiffer D heF hwF' d →
      (∀ j, 1 ≤ j → j < 2 → LargestOnceAt (Prof.properPaddedInverse b20Partner)
        (antiT (Prof.properPaddedInverse b20Partner)) (j * 3) 2 d) ∧ StartCountsOff D heF hwF' d ∧
      Operators.blk (projOp (Prof.span b20Partner) (castBoard b20Mate b20Mate_span_eq) jtSeries)
        (1 * 3) (1 * 3) (2 + 1) 0 (Fin.last 2) = 0 ∧
      Operators.blk (projOp (Prof.span b20Partner) (antiT (castBoard b20Mate b20Mate_span_eq))
        jtSeries) (1 * 3) (1 * 3) (2 + 1) 0 (Fin.last 2) = 0 :=
  fun D hLF hLH _ heF hwF' d h0 h2 hA hD => b20_stop_branch_inputs D hLF hLH heF hwF' d h0 h2 hA hD

end SkewRestorationClock.Cell
