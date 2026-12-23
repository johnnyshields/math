/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinStripEndsW2.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Windows.BordersWinStripEndsComposite
import SkewRestorationClock.Strip.WordsPairP4W2M6

/-!
# `StripEnds` and `lem:windows` at the width-two pairs

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "Every such source product is `U_E U_{E^*}` to this order by the extreme windows
of the composition."

The two `Setting 4 2 6` of `Strip.WordsPairP4W2Setting` (span `18`, `markP4W2 ∘ srcP4`) and
`Strip.WordsPairP4W2M6` (span `26`, `markP4W2 ∘ m6SrcOuter`) have the ends of the source below
`p = 4` equal to those of `markP4W2 ∘ R` for every connected row or outer `R`
(`stripEnds_of_largeHeights`): the argument uses the words of the composite on `1, …, p - 1` and
the height at `p - 1`, not the strip formula, so no nonvanishing of the signals of `markP4W2 ∘ R`
enters.  Hence `q4_stripEnds`, `q4_sourceEnds`, `q4_chainSource`, `n6_stripEnds`, `n6_sourceEnds`,
`n6_chainSource`, and `WindowsAgree` for the `Setting`s `q4_windows`, `n6_windows_two`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Strip

theorem q4_stripEnds {f : Lambda} (S : Setting 4 2 6 f q4Src q4Mate) {R : Diagram}
    (hR : IsConnectedSkew R) : S.StripEnds (markP4W2.compose R) := by
  obtain ⟨v, hv⟩ := q4Src_hv
  exact S.stripEnds_of_largeHeights markP4W2_legal markP4W2_period (by norm_num)
    outers_connected.1 hR (eq_translate_symm hv) (t := 1)
    (by rw [q4Src_span, markP4W2_width]; exact p4w2_src_largeHeights) le_rfl
    (by rw [markP4W2_width])

theorem q4_sourceEnds {f : Lambda} (S : Setting 4 2 6 f q4Src q4Mate) : S.SourceEnds :=
  S.sourceEnds_of_strips (q4_stripEnds S outers_connected.1)

theorem q4_chainSource {f : Lambda} (S : Setting 4 2 6 f q4Src q4Mate) : S.ChainSource :=
  S.chainSource_of_ends (by norm_num) (q4_sourceEnds S)

/-- `lem:windows`, second clause, at the `Setting` of the pair `q4`. -/
theorem q4_windows :
    ∃ S : Setting 4 2 6 (compProfile q4Mate_comp).schur q4Src q4Mate,
      ∀ k ≤ S.O₂.r, WindowsAgree 4 (S.cellOf k) q4Mate.cells := by
  obtain ⟨S, h1, -⟩ := q4_setting
  exact ⟨S, S.windows_of_ends (q4_parentCuts S h1) (q4_sourceEnds S)⟩

theorem n6_stripEnds {f : Lambda} (S : Setting 4 2 6 f n6Src n6Mate) {R : Diagram}
    (hR : IsConnectedSkew R) : S.StripEnds (markP4W2.compose R) := by
  obtain ⟨v, hv⟩ := n6Src_hv
  exact S.stripEnds_of_largeHeights markP4W2_legal markP4W2_period (by norm_num)
    m6_outers.1 hR (eq_translate_symm hv) (t := 1)
    (by rw [n6Src_span, markP4W2_width]; exact n6_largeHeights_src) le_rfl
    (by rw [markP4W2_width])

theorem n6_sourceEnds {f : Lambda} (S : Setting 4 2 6 f n6Src n6Mate) : S.SourceEnds :=
  S.sourceEnds_of_strips (n6_stripEnds S m6_outers.1)

theorem n6_chainSource {f : Lambda} (S : Setting 4 2 6 f n6Src n6Mate) : S.ChainSource :=
  S.chainSource_of_ends (by norm_num) (n6_sourceEnds S)

/-- `lem:windows`, second clause, at the `Setting` of the pair `n6` with two occurrences. -/
theorem n6_windows_two :
    ∃ S : Setting 4 2 6 (compProfile n6Mate_comp2).schur n6Src n6Mate,
      S.O₂.r = 2 ∧ ∀ k ≤ S.O₂.r, WindowsAgree 4 (S.cellOf k) n6Mate.cells := by
  obtain ⟨S, hr, hcuts⟩ := n6_setting_two
  exact ⟨S, hr, S.windows_of_ends hcuts (n6_sourceEnds S)⟩

end SkewRestorationClock.Windows
