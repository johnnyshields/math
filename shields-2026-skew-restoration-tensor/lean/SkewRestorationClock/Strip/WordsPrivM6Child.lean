/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsPrivM6Child.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Strip.WordsPrivM6Layout
import SkewRestorationClock.Strip.WordsPrivP3Child

/-!
# The child `Setting`s of the mate at the `p = 4`, `w = 1`, `N = 25` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`).

`m6_childSettings` is `ChildSetting m6Mate markP4W1 4 cellD 1` and
`ChildSetting m6Mate markP4W1 4 cellD 3`: the `Setting` `m6_setting` has the two mate occurrences
`[4, 9]`, `[12, 17]` (`a 1 = 4 = 1 p`, `a 2 = 12 = 3 p`), whose cells are translates of
`markP4W1 ∘ cellD`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Grid
  SkewRestorationClock.Probes

theorem m6_childSettings :
    ChildSetting m6Mate markP4W1 4 cellD 1 ∧ ChildSetting m6Mate markP4W1 4 cellD 3 := by
  obtain ⟨S, h2, hmax⟩ := m6_setting
  have h1 := hmax 4 m6Mate_comp1 m6_minor_eq
  have hr := m6_mate_occ_two S.O₂ h2 h1
  obtain ⟨i2, hi2, ha2⟩ := h2
  obtain ⟨i1, hi1, ha1⟩ := h1
  have l1 : S.O₂.a 1 < S.O₂.a 2 := S.O₂.flags.a_inc 0 (by omega)
  have hA2 : S.O₂.a 2 = 12 ∧ S.O₂.a 1 = 4 := by
    have hc : i2 = 0 ∨ i2 = 1 := by omega
    have hd : i1 = 0 ∨ i1 = 1 := by omega
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> simp_all
  have hLH : LargeHeights (markP4W1.compose m6MateOuter) 4 markP4W1.width (Prof.span m6Mate) := by
    rw [m6Mate_span, markP4W1_width]; exact m6_largeHeights_mate
  obtain ⟨v, hv⟩ := m6Mate_hv
  have cell : ∀ k (hk : k < S.O₂.r), ∃ v, S.cellOf (k + 1) =
      translate v (markP4W1.compose cellD) := by
    intro k hk
    obtain ⟨D, hD, hsD, u, hu⟩ := exists_composite_occ m6Mate S.O₂ markP4W1_legal
      markP4W1_period (by norm_num) (t := 1) m6_outers.2.1 (eq_translate_symm hv) hLH le_rfl
      (by rw [markP4W1_width]) hk
    obtain ⟨w0, hw0⟩ := eq_translate_of_bits cellD_connected hD (by rw [hsD, cellD_span])
      (fun k hk1 hk2 => by rw [cellD_span] at hk2; omega)
      (fun k hk1 hk2 => by rw [cellD_span] at hk2; omega)
    refine ⟨u + markP4W1.outerShift w0, ?_⟩
    have e : S.cellOf (k + 1) = (compProfile (S.O₂.flags.comp k hk)).cells := by
      simp only [Setting.cellOf, hk, ↓reduceDIte]
    rw [e, hu, hw0, MarkedInner.compose_translate_outer w0 cellD_nonempty markP4W1,
      translate_translate]
  refine ⟨?_, ?_⟩
  · obtain ⟨v1, hv1⟩ := cell 0 (by omega)
    exact ⟨16, 5, _, m6Src, S, 0, v1, by omega, by rw [hA2.2], hv1,
      by rw [cellD_span, markP4W1_width]⟩
  · obtain ⟨v1, hv1⟩ := cell 1 (by omega)
    exact ⟨16, 5, _, m6Src, S, 1, v1, by omega, by rw [hA2.1], hv1,
      by rw [cellD_span, markP4W1_width]⟩

end SkewRestorationClock.Strip
