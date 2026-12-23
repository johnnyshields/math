/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Windows.BordersWinTrailing

/-!
# The trailing-component hypothesis is equivalent to the private words

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:private-return`): "every private interval has its prescribed bits from `K`".

`hK_iff_private_words`: for the component `[d, b]`, `d = i p + w + 1`, `p - w - 2 ≤ b - d`, of a
cut of `P`, the words of the component at `r - w - 1` are those of `K` at `r` for all private
phases `w < r < p` exactly when the words of `P` at `i p + r` are.  The hypothesis `hK` of
`private_words_of_trailing` is therefore the private-window statement itself for the window `I_i`,
not a reduction of it.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words

variable {n : ℕ}

/-- **`hK` of the trailing component is the private-window statement of `P` for the window.** -/
theorem hK_iff_private_words (P : Profile n) {d b i p w : ℕ}
    (h : IsPosComp (profRows P, profCols P) d b) (hd : d = i * p + w + 1)
    (hbd : p - w - 2 ≤ b - d) {K : Diagram} :
    (∀ r, w < r → r < p →
      wordX (compProfile h).cells (r - w - 1) = wordX K r ∧
        wordY (compProfile h).cells (r - w - 1) = wordY K r) ↔
    ∀ r, w < r → r < p → wordX P.cells (i * p + r) = wordX K r ∧
      wordY P.cells (i * p + r) = wordY K r := by
  refine ⟨private_words_of_trailing P h hd hbd, fun H r h1 h2 => ?_⟩
  obtain ⟨a, b'⟩ := trailing_window_words P h (j := r - w - 1) (by omega)
  have e : i * p + r = d + (r - w - 1) := by omega
  obtain ⟨c, d'⟩ := H r h1 h2
  rw [e] at c d'
  exact ⟨a.symm.trans c, b'.symm.trans d'⟩

end SkewRestorationClock.Windows
