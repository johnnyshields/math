/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.FreeStopHopp
import SkewRestorationClock.Cell.FreeStopProfiles
import SkewRestorationClock.Cell.TwoStartsSrcRows
import SkewRestorationClock.Cell.TwoStartsEdgeInst
import SkewRestorationClock.Cell.PairP4W1
import SkewRestorationClock.Strip.WordsPairCoframe

/-!
# The positive rows of the source `p4Src` and `hopp_of_source_head_rows` at the `p = 4` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:cell-blocks`, one start): "The paired sum has the initial positive rows by the source."

The source `p4Src` is the composite of `markP4W1` (`p = 4`, `w = 1`) with the outer `p4OuterS` of
span `4`.  The strip formula over the row `(7)` comes from the coframe input `p4w1_coframe`
(`lem_strip_of_coframe`); `p4Src_cellProfile` identifies the profile of the composite with `p4Src`.

* `p4Src_rows_initial`, `p4Src_rows_initial_turn`: for `j = 1, 2, 3` the rows `i ≥ 1` of the head
  block of the projection of `p4Src` at `4 j`, plain and turned, are those at `0`.  No cut of
  `p4Src` at the windows `4 j` is used.
* `p4Mate_hopp`: the nonfirst differences of the two mate heads at the first internal window `4` are
  opposite (`hopp_of_source_head_rows` with the source `p4Src`, the mate `p4Mate` transported to the
  span of the source, `χ` from `chi_of_profile_pair`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon SkewRestorationClock.Domino SkewRestorationClock.Strip Matrix
  PowerSeries

theorem p4Src_composite' :
    normalize p4Src.cells = normalize (markP4W1.compose p4OuterS) := by decide +kernel

theorem p4OuterS_span : span p4OuterS = 4 := by decide +kernel

theorem p4Src_cellProfile :
    cellProfile (markP4W1.compose p4OuterS) = ⟨11, p4Src⟩ := by
  have hC : IsConnectedSkew (markP4W1.compose p4OuterS) :=
    markP4W1_legal.isConnectedSkew_compose p4OuterS_connected
  have h1 : cellProfile p4Src.cells = ⟨11, p4Src⟩ := cellProfile_cells p4Src
  have h2 : cellProfile (normalize p4Src.cells) = cellProfile p4Src.cells :=
    cellProfile_translate (Profile.isConnectedSkew_cells _) _
  have h3 : cellProfile (normalize (markP4W1.compose p4OuterS)) =
      cellProfile (markP4W1.compose p4OuterS) := cellProfile_translate hC _
  rw [← h3, ← p4Src_composite', h2, h1]

theorem p4OuterS_strip : StripConclusion markP4W1 (skewOf [7] []) p4OuterS 4 4 :=
  lem_strip_of_coframe (ω := markP4W1) (R := skewOf [7] []) (A := p4OuterS) (p := 4) (M := 4)
    (N := 7) markP4W1_legal markP4W1_period (by norm_num) p4OuterS_connected p4w1_row_words.1
    p4OuterS_span (by decide +kernel) (by norm_num) (by decide +kernel)
    (p4w1_coframe p4OuterS_connected (by rw [p4OuterS_span]; norm_num))

theorem p4Src_rows_initial {j : ℕ} (hj1 : 1 ≤ j) (hj : j < 4) :
    ∀ i : Fin (1 + 1), i ≠ 0 → ∀ j' : Fin (1 + 1),
      Operators.blk (projOp (Prof.span p4Src) (Prof.properPaddedInverse p4Src) jtSeries)
        (j * 4) (j * 4) (1 + 1) i j' =
      Operators.blk (projOp (Prof.span p4Src) (Prof.properPaddedInverse p4Src) jtSeries)
        0 0 (1 + 1) i j' := by
  obtain ⟨l, l', c, hl0, -, hstrip, -, -, -, -, -, ⟨s, t, hph, -⟩⟩ := p4OuterS_strip
  have h := source_rows_initial (ω := markP4W1) (p := 4) (R := skewOf [7] []) (M := 4) (N := 7)
    markP4W1_legal markP4W1_period (by norm_num) hph p4OuterS_connected p4w1_row_words.1
    p4OuterS_span (by decide +kernel) (by norm_num) (by decide +kernel) hl0 hstrip hj1 hj
  have e := p4Src_cellProfile
  unfold bdL at h
  generalize cellProfile (markP4W1.compose p4OuterS) = Q at h e
  subst e
  exact h

theorem p4Src_rows_initial_turn {j : ℕ} (hj1 : 1 ≤ j) (hj : j < 4) :
    ∀ i : Fin (1 + 1), i ≠ 0 → ∀ j' : Fin (1 + 1),
      Operators.blk (projOp (Prof.span p4Src) (antiT (Prof.properPaddedInverse p4Src)) jtSeries)
        (j * 4) (j * 4) (1 + 1) i j' =
      Operators.blk (projOp (Prof.span p4Src) (antiT (Prof.properPaddedInverse p4Src)) jtSeries)
        0 0 (1 + 1) i j' := by
  obtain ⟨l, l', c, -, hl0, -, hstrip, -, -, -, -, ⟨s, t, hph, -⟩⟩ := p4OuterS_strip
  have h := source_rows_initial_turn (ω := markP4W1) (p := 4) (R := skewOf [7] []) (M := 4)
    (N := 7) markP4W1_legal markP4W1_period (by norm_num) hph p4OuterS_connected p4w1_row_words.1
    p4OuterS_span (by decide +kernel) (by norm_num) (by decide +kernel) hl0 hstrip hj1 hj
  have e := p4Src_cellProfile
  unfold bdL at h
  generalize cellProfile (markP4W1.compose p4OuterS) = Q at h e
  subst e
  exact h

/-- **`hopp` for a pair of Schur-equal profiles from the positive rows of the source heads.** -/
theorem hopp_of_profiles {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {w s : ℕ}
    (hsrcP : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
      Operators.blk (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) s s (w + 1) i j =
        Operators.blk (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) 0 0
          (w + 1) i j)
    (hsrcM : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
      Operators.blk (projOp (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries) s s
          (w + 1) i j =
        Operators.blk (projOp (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries) 0 0
          (w + 1) i j) :
    ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
      (Operators.blk (projOp (Prof.span PF) (castBoard PH hm) jtSeries) s s (w + 1) -
          Operators.blk (projOp (Prof.span PF) (castBoard PH hm) jtSeries) 0 0 (w + 1)) i j +
        (Operators.blk (projOp (Prof.span PF) (antiT (castBoard PH hm)) jtSeries) s s (w + 1) -
          Operators.blk (projOp (Prof.span PF) (antiT (castBoard PH hm)) jtSeries) 0 0
            (w + 1)) i j = 0 := by
  obtain ⟨CH, IH, hH, h0H, hlH⟩ := cast_board_data PH hm
  exact hopp_of_source_head_rows (Prof.isPaddedInverse_properPaddedInverse PF) hH
    (Prof.properPadded_zero_notMem PF) h0H (Prof.properPadded_last_notMem PF) hlH
    (chi_of_profile_pair PF PH hS hm) hsrcP hsrcM

/-- **`hopp` at the mate of the `p = 4` pair**, the first internal window `4`. -/
theorem p4Mate_hopp (hm : Prof.span p4Mate = Prof.span p4Src) :
    ∀ i : Fin (1 + 1), i ≠ 0 → ∀ j,
      (Operators.blk (projOp (Prof.span p4Src) (castBoard p4Mate hm) jtSeries) 4 4 (1 + 1) -
          Operators.blk (projOp (Prof.span p4Src) (castBoard p4Mate hm) jtSeries) 0 0
            (1 + 1)) i j +
        (Operators.blk (projOp (Prof.span p4Src) (antiT (castBoard p4Mate hm)) jtSeries) 4 4
            (1 + 1) -
          Operators.blk (projOp (Prof.span p4Src) (antiT (castBoard p4Mate hm)) jtSeries) 0 0
            (1 + 1)) i j = 0 := by
  have r1 := fun i hi j => p4Src_rows_initial (j := 1) le_rfl (by norm_num) i hi j
  have r2 := fun i hi j => p4Src_rows_initial_turn (j := 1) le_rfl (by norm_num) i hi j
  simp only [Nat.one_mul] at r1 r2
  exact hopp_of_profiles p4Src p4Mate p4Schur hm r1 r2

end SkewRestorationClock.Cell
