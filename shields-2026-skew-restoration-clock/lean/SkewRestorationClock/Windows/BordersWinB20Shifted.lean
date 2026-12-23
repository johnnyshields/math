/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Windows.BordersWinB20Flags
import SkewRestorationClock.Compensation.Comp2P4Enter

/-!
# No window of `b20Partner` other than the thin ones has the cuts of both readings

Formalizes `shields-2026-skew-restoration-clock.tex`, «An internal component spanning the head»
(`lem:span-head`): the unordered-pair argument for the four corners at a window
(`corner_pair_of_cuts`) needs the cuts of the source board, its turn, the mate board and its turn
at `a` and `a + (w + 1)`.

`b20Partner_four_cuts_window`: for the source `b20Partner` (span `20`) and a window `[s, s + k)`
with `k ∈ {2, 3}`, the four cuts at `s` and `s + k` (board and turn) hold only for
`s ∈ {1, 3, 15, 18, 19}`: the thin windows `3`, `15` (`k = 3`) and windows at the ends of the
span.  In particular the shifted windows `[4, 5]`, `[4, 6]`, `[16, 17]` carry no pair argument:
the turn has no cut at `4` (the height `H(16)` is `2`) and none at `16` (`H(4) = 2`).

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Cell

/-- **The four cuts at a window of `b20Partner` hold only at the thin windows.** -/
theorem b20Partner_four_cuts_window {s k : ℕ} (hk : k = 2 ∨ k = 3) (hs1 : 1 ≤ s)
    (hs : s + k ≤ Prof.span b20Partner + 1)
    (h1 : IsCut (Prof.properPaddedInverse b20Partner) s)
    (h2 : IsCut (Prof.properPaddedInverse b20Partner) (s + k))
    (h3 : IsCut (antiT (Prof.properPaddedInverse b20Partner)) s)
    (h4 : IsCut (antiT (Prof.properPaddedInverse b20Partner)) (s + k)) :
    s = 1 ∨ s = 3 ∨ s = 15 ∨ s = 18 ∨ s = 19 := by
  obtain ⟨b1, b2, b3, b4⟩ := cut_window_balance_gen b20Partner hs h1 h2 h3 h4
  rw [b20Partner_span] at b3 b4 hs
  rw [b20Partner_rows, b20Partner_cols] at b1 b2 b3 b4
  have hs' : s < 21 := by omega
  rcases hk with rfl | rfl <;> interval_cases s <;>
    first
    | omega
    | (exfalso; revert b1 b2 b3 b4; unfold Bal below; decide +kernel)

/-- **The shifted windows `[4, ·]` and `[16, ·]` of `b20Partner` have no pair argument.** -/
theorem b20Partner_no_shifted_window {s k : ℕ} (hk : k = 2 ∨ k = 3) (hs4 : s = 4 ∨ s = 5 ∨ s = 16)
    (hs : s + k ≤ Prof.span b20Partner + 1)
    (h1 : IsCut (Prof.properPaddedInverse b20Partner) s)
    (h2 : IsCut (Prof.properPaddedInverse b20Partner) (s + k))
    (h3 : IsCut (antiT (Prof.properPaddedInverse b20Partner)) s)
    (h4 : IsCut (antiT (Prof.properPaddedInverse b20Partner)) (s + k)) : False := by
  have := b20Partner_four_cuts_window hk (by omega) hs h1 h2 h3 h4
  omega

end SkewRestorationClock.Windows
