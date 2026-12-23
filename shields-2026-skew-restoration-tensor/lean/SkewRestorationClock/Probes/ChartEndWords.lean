/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/ChartEndWords.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Probes.WindowEndWords
import SkewRestorationClock.Probes.ParentCutsRows

/-!
# The mate's words on both end windows, at a proper legal chart source

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`, clause 2) at a `Setting` whose source is a proper legal chart.

`mate_endWords_of_chart_source`: for every occurrence `k` of the `Setting`, the words of the whole
mate board `P₂.cells` at the distances `1, …, p - 1` from either end are those of the cell diagram
`S.cellOf k` (`windows_of_chart_source_rows` and `endWords_of_windowsAgree`).  The cell diagram is
connected and of span at least `p` by hypothesis.  These are the words of the end private blocks
(`hΔ`'s input); the projection blocks of the padded inverse are not asserted.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon

theorem mate_endWords_of_chart_source {n₁ n₂ p w s M t : ℕ} {f : Lambda} {P₁ : Profile n₁}
    {P₂ : Profile n₂} (S : Setting p w s f P₁ P₂) {χ : Chart}
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells) (hper : χ.period = p)
    (hwid : χ.ω.width = w) (hp : 2 ≤ p) (hM : 2 ≤ M) (hw : w < p) (hps : p ≤ s)
    (hN : SkewGluing.span P₁.cells = M * p + w) (ht : 1 ≤ t) (hs : s = t * p + χ.ω.width)
    {k : ℕ} (hk : k ≤ S.O₂.r) (hKc : IsConnectedSkew (S.cellOf k))
    (hKp : p ≤ span (S.cellOf k)) (hHp : p ≤ span P₂.cells) :
    (∀ j, 1 ≤ j → j < p → wordX (S.cellOf k) j = wordX P₂.cells j ∧
      wordY (S.cellOf k) j = wordY P₂.cells j) ∧
    (∀ j, 1 ≤ j → j < p →
      wordX (S.cellOf k) (span (S.cellOf k) - j) = wordX P₂.cells (span P₂.cells - j) ∧
      wordY (S.cellOf k) (span (S.cellOf k) - j) = wordY P₂.cells (span P₂.cells - j)) :=
  endWords_of_windowsAgree hKc P₂.isConnectedSkew_cells (by omega) hKp hHp
    (windows_of_chart_source_rows S hχ hch hper hwid hp hM hw hps hN ht hs k hk)

end SkewRestorationClock.Probes
