/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.TwoStartsSrcRows
import SkewRestorationClock.Cell.TwoStartPair

/-!
# The positive rows of the composite source `tsB`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:two-starts`): "In the source the positive rows at start and end are initial by `lem:strip` and
the neutral inclusion."

`tsB` is the composite of `markP3W1` (`p = 3`, `w = 1`) with the outer `tsO1` of span `7`.  The
strip formula for `tsO1` over the row `(8)` comes from the coframe input `p3w1_coframe`
(`lem_strip_of_coframe`); `tsB_cellProfile` identifies the profile of the composite with `tsB`.
`tsB_rows_initial`, `tsB_rows_initial_turn`: for `j = 1, …, 6` the rows `i ≥ 1` of the head block of
the projection of `tsB` at `3 j`, plain and turned, are those at `0`.  No cut of `tsB` at the windows
`3 j` is used (`tsB` has none at `6`).

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon SkewRestorationClock.Domino Matrix PowerSeries

theorem tsB_cellProfile :
    cellProfile (markP3W1.compose tsO1.cells) = ⟨18, tsB⟩ := by
  have hC : IsConnectedSkew (markP3W1.compose tsO1.cells) :=
    markP3W1_legal.isConnectedSkew_compose tsO1_connected
  have h1 : cellProfile tsB.cells = ⟨18, tsB⟩ := cellProfile_cells tsB
  have h2 : cellProfile (normalize tsB.cells) = cellProfile tsB.cells :=
    cellProfile_translate (Profile.isConnectedSkew_cells _) _
  have h3 : cellProfile (normalize (markP3W1.compose tsO1.cells)) =
      cellProfile (markP3W1.compose tsO1.cells) := cellProfile_translate hC _
  rw [← h3, ← tsB_composite, h2, h1]

theorem tsO1_strip : StripConclusion markP3W1 (skewOf [8] []) tsO1.cells 3 7 :=
  lem_strip_of_coframe (ω := markP3W1) (R := skewOf [8] []) (A := tsO1.cells) (p := 3) (M := 7)
    (N := 8) markP3W1_legal markP3W1_period (by norm_num) tsO1_connected p3w1_row_words.1
    tsO1_span (by decide +kernel) (by norm_num) (by decide +kernel)
    (p3w1_coframe tsO1_connected (by rw [tsO1_span]))

theorem tsB_rows_initial {j : ℕ} (hj1 : 1 ≤ j) (hj : j < 7) :
    ∀ i : Fin (1 + 1), i ≠ 0 → ∀ j' : Fin (1 + 1),
      Operators.blk (projOp (Prof.span tsB) (Prof.properPaddedInverse tsB) jtSeries)
        (j * 3) (j * 3) (1 + 1) i j' =
      Operators.blk (projOp (Prof.span tsB) (Prof.properPaddedInverse tsB) jtSeries)
        0 0 (1 + 1) i j' := by
  obtain ⟨l, l', c, hl0, -, hstrip, -, -, -, -, -, ⟨s, t, hph, -⟩⟩ := tsO1_strip
  have h := source_rows_initial (ω := markP3W1) (p := 3) (R := skewOf [8] []) (M := 7) (N := 8)
    markP3W1_legal markP3W1_period (by norm_num) hph tsO1_connected p3w1_row_words.1 tsO1_span
    (by decide +kernel) (by norm_num) (by decide +kernel) hl0 hstrip hj1 hj
  have e := tsB_cellProfile
  unfold bdL at h
  generalize cellProfile (markP3W1.compose tsO1.cells) = Q at h e
  subst e
  exact h

theorem tsB_rows_initial_turn {j : ℕ} (hj1 : 1 ≤ j) (hj : j < 7) :
    ∀ i : Fin (1 + 1), i ≠ 0 → ∀ j' : Fin (1 + 1),
      Operators.blk (projOp (Prof.span tsB) (antiT (Prof.properPaddedInverse tsB)) jtSeries)
        (j * 3) (j * 3) (1 + 1) i j' =
      Operators.blk (projOp (Prof.span tsB) (antiT (Prof.properPaddedInverse tsB)) jtSeries)
        0 0 (1 + 1) i j' := by
  obtain ⟨l, l', c, -, hl0, -, hstrip, -, -, -, -, ⟨s, t, hph, -⟩⟩ := tsO1_strip
  have h := source_rows_initial_turn (ω := markP3W1) (p := 3) (R := skewOf [8] []) (M := 7)
    (N := 8) markP3W1_legal markP3W1_period (by norm_num) hph tsO1_connected p3w1_row_words.1
    tsO1_span (by decide +kernel) (by norm_num) (by decide +kernel) hl0 hstrip hj1 hj
  have e := tsB_cellProfile
  unfold bdL at h
  generalize cellProfile (markP3W1.compose tsO1.cells) = Q at h e
  subst e
  exact h

end SkewRestorationClock.Strip
