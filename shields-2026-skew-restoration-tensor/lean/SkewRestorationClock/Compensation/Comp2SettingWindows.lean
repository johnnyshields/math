/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2SettingWindows.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Compensation.Comp2ComponentWindows
import SkewRestorationClock.Windows.BordersWinFinal

/-!
# The windows of a component of the mate of a `Setting`

`lem:windows`: for a `Setting` of the mate `P₂` with the cuts of the parent (`ParentCuts`) and the
source product (`ChainSource`), each positive component `[a (i + 1), e i]` of the occurrence has its
first and last `p`-diagonal windows agreeing with those of `P₂`.  This is the `Setting`-level
producer of `WindowsAgree p (compProfile _).cells P₂.cells` for `CoveredHeadAt'`.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Windows SkewRestorationClock.Operators

variable {n₁ n₂ : ℕ} {p w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}

/-- **The windows of the `i`-th component of the mate occurrence** from `ParentCuts` and
`ChainSource`. -/
theorem windowsAgree_of_setting (S : Setting p w s f P₁ P₂) (hcuts : S.ParentCuts)
    (hsrc : S.ChainSource) {i : ℕ} (hi : i < S.O₂.r) :
    WindowsAgree p (compProfile (S.O₂.flags.comp i hi)).cells P₂.cells := by
  have := S.windows_of_parentCuts hcuts hsrc (i + 1) (by omega)
  simpa only [Setting.cellOf, dif_pos hi] using this

end SkewRestorationClock.Ribbon
