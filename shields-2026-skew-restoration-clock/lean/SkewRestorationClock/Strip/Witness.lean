/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Strip.Formula

/-!
# A witness for the word-level hypotheses of the strip formula

The case-(a) mark of the chart figure (pitch `3`, width `2`), the outer `(1, 1)` of span `2` and
the row `(5)` of span `5` satisfy every hypothesis of `strip_formula` that concerns words and
diagrams: legality, phases, connectedness, spans, `m ≤ N` and `Y_R(i) = 0` for `1 ≤ i ≤ N`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words

example : ∃ s t : ℕ, chartFigureInner.IsLegal ∧ chartFigureInner.HasPhases s t ∧
    chartFigureInner.period = ((3 : ℕ) : ℤ) ∧ 2 ≤ 3 ∧
    IsConnectedSkew (skewOf [1, 1] []) ∧ IsConnectedSkew (skewOf [5] []) ∧
    span (skewOf [1, 1] []) = 2 ∧ span (skewOf [5] []) = 5 ∧ 2 ≤ 5 ∧
    ∀ i, 1 ≤ i → i ≤ 5 → wordY (skewOf [5] []) i = 0 := by
  have hleg : chartFigureInner.IsLegal := by decide +kernel
  obtain ⟨s, t, hph⟩ := MarkedInner.IsLegal.exists_hasPhases hleg
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hleg hph
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  exact ⟨s', t', hleg, hph, by decide +kernel, by norm_num, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by norm_num, by decide +kernel⟩

end SkewRestorationClock.Strip
