/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinWeak.lean (prime occurrences)
import SkewRestorationClock.Ribbon.WeakHeight

/-!
# The order-paired weak selection of a board

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`): the selected columns and rows of a board are paired in increasing order
and each column lies weakly before its row.

`exists_sorted_weak_pairing`: every padded inverse `L` of `M_H`, `H = jtSeries`, with selection
`(C, I)` has a bijection `e : C ≃ I` that is strictly increasing (`he`) and satisfies
`c ≤ e c` (`hweak`).  These are the hypotheses `he`, `hweak` of `HeadBoard.ofWindow`,
`projOp_head` and `neutralIsCapBoard_of_window`; no cut or window is needed for them.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewRestorationClock.Operators SkewRestorationClock.Ribbon

/-- **A board has an increasing weak pairing of its selection.** -/
theorem exists_sorted_weak_pairing {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I) :
    ∃ e : C ≃ I,
      (∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
        ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ)) ∧
      (∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) := by
  obtain ⟨e, he⟩ := exists_sorted_pairing (padded_card_eq hL)
  exact ⟨e, he, padded_col_le_row hL e he⟩

end SkewRestorationClock.Windows
