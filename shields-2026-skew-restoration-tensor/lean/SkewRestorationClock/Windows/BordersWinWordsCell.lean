/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinWordsCell.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Windows.BordersWinWordsComp
import SkewRestorationClock.Windows.BordersWinAssemble

/-!
# The words of the occurrences of a `Setting` are those of the mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): the diagram of the occurrence `i + 1` of the mate, `Setting.cellOf (i + 1)`,
has at `j`, `1 ≤ j ≤ s`, the words `X`, `Y` of the mate `P₂.cells` at `a (i + 1) + j`
(`Setting.words_cellOf_eq`).

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words

variable {n₁ n₂ : ℕ} {p w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}

namespace Setting

variable (S : Setting p w s f P₁ P₂)

/-- **The words of the occurrence `i + 1` are those of the mate on its window.** -/
theorem words_cellOf_eq {i : ℕ} (hi : i < S.O₂.r) {j : ℕ} (hj1 : 1 ≤ j) (hjs : j ≤ s) :
    wordX (S.cellOf (i + 1)) j = wordX P₂.cells (S.O₂.a (i + 1) + j) ∧
      wordY (S.cellOf (i + 1)) j = wordY P₂.cells (S.O₂.a (i + 1) + j) := by
  have h1 : S.cellOf (i + 1) = (compProfile (S.O₂.flags.comp i hi)).cells := by
    simp only [cellOf, dif_pos hi]
  rw [h1]
  have := S.O₂.e_eq i hi
  exact wordsComp_eq P₂ (S.O₂.flags.comp i hi) hj1 (by omega)

end Setting

end SkewRestorationClock.Windows
