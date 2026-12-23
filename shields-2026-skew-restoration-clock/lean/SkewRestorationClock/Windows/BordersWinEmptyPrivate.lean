/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Windows.BordersWinMatePrivate

/-!
# Private windows beyond the span

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:private-return`): "For an empty private interval there is nothing to prove."

A private window `i` is the set of positions `i p + r`, `w < r < p`.
* `private_interval_empty`: for `p ≤ w + 1` there is no private phase.
* `words_zero_of_gt_span`: beyond the span both words are `0`.
* `private_words_beyond_span`: if `span B < i p + w + 1`, the body of `PrivateWindowWords B K p w i`
  says that `K` has the words `(0, 0)` at every private phase.  So it is false for a window beyond
  the span as soon as `K` has a flag at a private phase.  The private windows of a mate of span
  `M p + w` are those with `i < M` (`private_window_inside`).

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Words

theorem private_interval_empty {p w : ℕ} (h : p ≤ w + 1) : ¬ ∃ r, w < r ∧ r < p :=
  fun ⟨r, h1, h2⟩ => by omega

theorem words_zero_of_gt_span (B : Diagram) {k : ℕ} (hk : span B < k) :
    wordX B k = 0 ∧ wordY B k = 0 := by
  have h0 : k ≠ 0 := by omega
  unfold wordX wordY
  rw [if_neg h0, if_neg h0, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  exact ⟨rfl, rfl⟩

/-- **Beyond the span the private words of the window are zero**: the equality of the body of
`PrivateWindowWords` with the words of `K` holds iff `K` has `(0, 0)` at the private phases. -/
theorem private_words_beyond_span (B K : Diagram) {p w i : ℕ} (h : span B < i * p + w + 1) :
    (∀ r, w < r → r < p → wordX B (i * p + r) = wordX K r ∧ wordY B (i * p + r) = wordY K r) ↔
      ∀ r, w < r → r < p → wordX K r = 0 ∧ wordY K r = 0 := by
  constructor
  · intro H r h1 h2
    have := words_zero_of_gt_span B (k := i * p + r) (by omega)
    have := H r h1 h2
    exact ⟨by omega, by omega⟩
  · intro H r h1 h2
    have a := words_zero_of_gt_span B (k := i * p + r) (by omega)
    have b := H r h1 h2
    exact ⟨a.1.trans b.1.symm, a.2.trans b.2.symm⟩

/-- **The private windows of a mate of span `M p + w` with `i < M` lie inside the span**
(`i p + p - 1 < M p + w` iff `i < M` or `w = p - 1`): the quantification `i < M` of the layout
statement stays inside the range of `mate_private_words`. -/
theorem private_window_inside {p w M i : ℕ} (hw : w < p) (hi : i < M) :
    i * p + p - 1 < M * p + w + 1 := by
  have : (i + 1) * p ≤ M * p := Nat.mul_le_mul_right p hi
  rw [Nat.add_mul, one_mul] at this
  omega

end SkewRestorationClock.Windows
