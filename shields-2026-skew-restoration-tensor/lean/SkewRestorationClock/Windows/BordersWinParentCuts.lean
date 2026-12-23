/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinParentCuts.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Windows.BordersWinRot
import SkewRestorationClock.Windows.BordersWinSrc
import SkewRestorationClock.Windows.BordersWinCuts

/-!
# `ParentCuts` from cuts of the proper board of the parent

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "The cuts before `p` from each end hold in the parent."

`Setting.parentCuts_of_isCut`: `ParentCuts` follows from `p ≤ s`, the matching, `w ≤ s` and two
cuts (`Operators.IsCut`) of the proper padded inverse of the mate: at `p`, and at
`span P₂ + 1 - p` (the cut at `p` of the half-turn).  Both are the cuts of the proper board of a
composite `ω.compose R` with a row strip `R` of span `N`, `span = N p + w`: `Strip.isCut_row_priv`
at `j = 0` gives the cut at `p`, and `Strip.isCut_row_head` at `j = N - 1` gives the cut at
`(N - 1) p + w + 1 = span + 1 - p`.

`Setting.windows_of_isCut`: the second clause from these cuts and `SourceEnds`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon

variable {n₁ n₂ : ℕ} {p w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}

namespace Setting

variable (S : Setting p w s f P₁ P₂)

/-- **`ParentCuts` from two cuts of the proper board of the mate.** -/
theorem parentCuts_of_isCut (hmatch : S.MatchingC) (hws : w ≤ s) (hps : p ≤ s)
    (hF : IsCut (Prof.properPaddedInverse P₂) p)
    (hB : IsCut (Prof.properPaddedInverse P₂) (Prof.span P₂ + 1 - p)) : S.ParentCuts :=
  S.parentCuts_of_bal hmatch hws hps (bal_of_isCut_profile P₂ hF)
    (bal_rotate_of_bal P₂ (S.span_ge hps) (bal_of_isCut_profile P₂ hB))

/-- **`lem:windows`, second clause**, from the cuts of the mate and the ends of the source. -/
theorem windows_of_isCut (hmatch : S.MatchingC) (hws : w ≤ s) (hps : p ≤ s)
    (hF : IsCut (Prof.properPaddedInverse P₂) p)
    (hB : IsCut (Prof.properPaddedInverse P₂) (Prof.span P₂ + 1 - p)) (hends : S.SourceEnds) :
    ∀ k ≤ S.O₂.r, WindowsAgree p (S.cellOf k) P₂.cells :=
  S.windows_of_ends (S.parentCuts_of_isCut hmatch hws hps hF hB) hends

end Setting

end SkewRestorationClock.Windows
