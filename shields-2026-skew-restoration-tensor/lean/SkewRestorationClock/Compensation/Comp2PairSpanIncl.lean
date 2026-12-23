/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairSpanIncl.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2PairCorner

/-!
# `lem_span_head_incl` does not apply to the source of the `N = 20` pair

`lem:span-head`, `prop:admission`: `Operators.lem_span_head_incl` gives the inclusions of both mate
reads at a spanning internal head from the nonzero corner of the mate window and the inclusions of
the source at the window.  Its source hypotheses are `h1`, `h2`: the height of the source word is
`1` at every window boundary `j p + w` (`j < M`), i.e. the source board and its turn have the cuts
at every window `j p` and `j p + w + 1` (`head_cuts_of_heights`).

The source `pairSrc` of the `N = 20` pair is not of that kind.  Its proper board has no cut at `6`,
so its first internal head (window `[3, 5]`, cut at `3` and `6` in the mate) is cut in the turned
read only.

* `pairSrc_height_five`: `heightB pairSrc.cells 5 = 2`, so `h1` fails at `j = 1`.
* `pairSrc_h1_false`: `h1` is false for `pairSrc`; `lem_span_head_incl` is vacuous at the pair.
* `pairSrc_not_cut6`: the proper board of the source has no cut at `6`.
* `pairSrc_incl_window`: the four source inclusions `hsrcIncl` at the window `3` and its
  reflection `15` do hold (finite check), so `h1`, `h2` are the only failing source hypotheses.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words Matrix PowerSeries

theorem pairSrc_hAt_six : hAt srcFlags 6 = 1 := by decide +kernel

/-- The height of the source word at the position `5` is `2`, not `1`. -/
theorem pairSrc_height_five : heightB pairSrc.cells 5 = 2 := by
  have h := pairSrc_height 5 (by norm_num)
  rw [pairSrc_flags, pairSrc_hAt_six] at h
  omega

/-- **The window-boundary heights of the source word are not all `1`.** -/
theorem pairSrc_h1_false : ¬ ∀ j, j < 6 → heightB pairSrc.cells (j * 3 + 2) = 1 := by
  intro h
  have := h 1 (by norm_num)
  have e : 1 * 3 + 2 = 5 := by norm_num
  rw [e, pairSrc_height_five] at this
  omega

/-- **The proper board of the source has no cut at `6`.** -/
theorem pairSrc_not_cut6 : ¬ IsCut (Prof.properPaddedInverse pairSrc) 6 := by
  intro h
  have hb := bal_of_isCut_profile pairSrc h
  rw [pairSrc_rows, pairSrc_cols] at hb
  revert hb
  unfold Bal below
  decide +kernel

/-- **The source inclusions of `lem:include` at the windows `3` and `15`, in both readings, do
hold at the pair** (finite check on the selections of the source board): the failure of
`lem_span_head_incl` is in `h1`, `h2` alone. -/
theorem pairSrc_incl_window {CF IF : Finset (Fin (Prof.span pairSrc + 1))}
    (hF : IsPaddedInverse (mulMat (Prof.span pairSrc) jtSeries)
      (Prof.properPaddedInverse pairSrc) CF IF)
    (hw : 1 * 3 + (2 + 1) ≤ Prof.span pairSrc + 1) :
    Incl 2 (1 * 3) (by omega) hw CF IF ∧
      Incl 2 (Prof.span pairSrc + 1 - (1 * 3 + (2 + 1))) (by omega) (by omega) CF IF ∧
      Incl 2 (1 * 3) (by omega) hw (IF.map Fin.revPerm.toEmbedding)
        (CF.map Fin.revPerm.toEmbedding) ∧
      Incl 2 (Prof.span pairSrc + 1 - (1 * 3 + (2 + 1))) (by omega) (by omega)
        (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding) := by
  obtain ⟨rfl, rfl⟩ := padded_sel_unique hF (Prof.isPaddedInverse_properPaddedInverse pairSrc)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold Incl <;> decide +kernel +revert

end SkewRestorationClock.Cell
