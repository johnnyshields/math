/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsPrivP3Child.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Strip.WordsPrivP3Layout
import SkewRestorationClock.Grid.MixedTrialChildren
import SkewRestorationClock.Windows.BordersWinOccGrid

/-!
# The child `Setting` of the mate at the `p = 3`, `w = 1`, `N = 22` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`).

`p3_childSetting` is `ChildSetting p3Mate markP3W1 3 cellD 4`: a `Setting` (`p3_setting`) whose mate
occurrence at `12 = 4 p` has the cell `markP3W1 ∘ cellD`, up to a translate (`exists_composite_occ`,
a connected diagram of span `1` is a translate of `cellD`).

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Grid
  SkewRestorationClock.Probes

theorem cellD_nonempty : cellD.Nonempty := by
  unfold cellD; decide +kernel

/-- **`ChildSetting` of the mate for the single child.** -/
theorem p3_childSetting : ChildSetting p3Mate markP3W1 3 cellD 4 := by
  obtain ⟨S, ⟨i, hi, hai⟩, -⟩ := p3_setting
  have hLH : LargeHeights (markP3W1.compose matP3A) 3 markP3W1.width (Prof.span p3Mate) := by
    rw [p3Mate_span, markP3W1_width]; exact p3w1_matA_largeHeights
  obtain ⟨v, hv⟩ := p3Mate_hv
  obtain ⟨D, hD, hsD, u, hu⟩ := exists_composite_occ p3Mate S.O₂ markP3W1_legal markP3W1_period
    (by norm_num) (t := 1) outers_connected.2.2.2.1 (eq_translate_symm hv) hLH le_rfl
    (by rw [markP3W1_width]) hi
  obtain ⟨w0, hw0⟩ := eq_translate_of_bits cellD_connected hD (by rw [hsD, cellD_span])
    (fun k hk1 hk2 => by rw [cellD_span] at hk2; omega)
    (fun k hk1 hk2 => by rw [cellD_span] at hk2; omega)
  have hcell : S.cellOf (i + 1) =
      translate (u + markP3W1.outerShift w0) (markP3W1.compose cellD) := by
    have e : S.cellOf (i + 1) = (compProfile (S.O₂.flags.comp i hi)).cells := by
      simp only [Setting.cellOf, hi, ↓reduceDIte]
    rw [e, hu, hw0, MarkedInner.compose_translate_outer w0 cellD_nonempty markP3W1,
      translate_translate]
  exact ⟨18, 4, _, p3Src, S, i, _, hi, by rw [hai], hcell, by rw [cellD_span, markP3W1_width]⟩

end SkewRestorationClock.Strip
