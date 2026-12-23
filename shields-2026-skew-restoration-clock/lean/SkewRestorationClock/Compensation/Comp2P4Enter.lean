/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Compensation.Comp2PairEnter
import SkewRestorationClock.Cell.PairP4W1

/-!
# No window of the `p = 4`, `w = 1` pair carries the cuts of both reads at an internal head

`lem:enter`: `Operators.lem_enter_mate` needs, at a window `s` with `1 ≤ s`, the cuts of the proper
board and of its turn at `s` and `s + (w + 1)` for each of the two boards.  At the pair `p4Src`,
`p4Mate` (`p = 4`, `w = 1`, span `17`) a cut of the turn at `t` is a cut of the board at
`18 - t`, so the four cuts give four balances of the flags (`cut_window_balance_gen`).

* `p4Src_no_enter_window`, `p4Mate_no_enter_window`: no window `3 ≤ s ≤ 13` has the four cuts, for
  either board.  The first internal window is `s = 4`; the windows with the four cuts are in
  `{1, 2, 14, 15, 16}` (generic-point cut table).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon Matrix

/-- **The cuts at `s` and `s + k` of a board and of its turn give four balances.** -/
theorem cut_window_balance_gen {n : ℕ} (P : Profile n) {s k : ℕ}
    (hs : s + k ≤ Prof.span P + 1)
    (h1 : IsCut (Prof.properPaddedInverse P) s) (h2 : IsCut (Prof.properPaddedInverse P) (s + k))
    (h3 : IsCut (antiT (Prof.properPaddedInverse P)) s)
    (h4 : IsCut (antiT (Prof.properPaddedInverse P)) (s + k)) :
    Bal (profRows P) (profCols P) s ∧ Bal (profRows P) (profCols P) (s + k) ∧
      Bal (profRows P) (profCols P) (Prof.span P + 1 - s) ∧
      Bal (profRows P) (profCols P) (Prof.span P + 1 - (s + k)) := by
  have back : ∀ {t : ℕ}, t ≤ Prof.span P + 1 → IsCut (antiT (Prof.properPaddedInverse P)) t →
      IsCut (Prof.properPaddedInverse P) (Prof.span P + 1 - t) := by
    intro t ht h
    have := isCut_antiT_of (antiT (Prof.properPaddedInverse P)) (d := Prof.span P + 1 - t)
      (by rw [show Prof.span P + 1 - (Prof.span P + 1 - t) = t by omega]; exact h)
    rwa [antiT_antiT] at this
  exact ⟨bal_of_isCut_profile P h1, bal_of_isCut_profile P h2,
    bal_of_isCut_profile P (back (by omega) h3), bal_of_isCut_profile P (back (by omega) h4)⟩

theorem p4Src_no_enter_window {s : ℕ} (hs1 : 3 ≤ s) (hs : s ≤ 13)
    (h1 : IsCut (Prof.properPaddedInverse p4Src) s)
    (h2 : IsCut (Prof.properPaddedInverse p4Src) (s + 2))
    (h3 : IsCut (antiT (Prof.properPaddedInverse p4Src)) s)
    (h4 : IsCut (antiT (Prof.properPaddedInverse p4Src)) (s + 2)) : False := by
  have hsp : Prof.span p4Src = 17 := p4Src_span
  obtain ⟨b1, b2, b3, b4⟩ := cut_window_balance_gen p4Src (k := 2) (by omega) h1 h2 h3 h4
  rw [hsp] at b3 b4
  have key : ∀ t ∈ Finset.range 14, 3 ≤ t → ¬ (Bal (profRows p4Src) (profCols p4Src) t ∧
      Bal (profRows p4Src) (profCols p4Src) (t + 2) ∧
      Bal (profRows p4Src) (profCols p4Src) (17 + 1 - t) ∧
      Bal (profRows p4Src) (profCols p4Src) (17 + 1 - (t + 2))) := by
    rw [p4Src_rows, p4Src_cols]; unfold Bal below; decide +kernel
  exact key s (Finset.mem_range.2 (by omega)) hs1 ⟨b1, b2, b3, b4⟩

theorem p4Mate_no_enter_window {s : ℕ} (hs1 : 3 ≤ s) (hs : s ≤ 13)
    (h1 : IsCut (Prof.properPaddedInverse p4Mate) s)
    (h2 : IsCut (Prof.properPaddedInverse p4Mate) (s + 2))
    (h3 : IsCut (antiT (Prof.properPaddedInverse p4Mate)) s)
    (h4 : IsCut (antiT (Prof.properPaddedInverse p4Mate)) (s + 2)) : False := by
  have hsp : Prof.span p4Mate = 17 := p4Mate_span
  obtain ⟨b1, b2, b3, b4⟩ := cut_window_balance_gen p4Mate (k := 2) (by omega) h1 h2 h3 h4
  rw [hsp] at b3 b4
  have key : ∀ t ∈ Finset.range 14, 3 ≤ t → ¬ (Bal (profRows p4Mate) (profCols p4Mate) t ∧
      Bal (profRows p4Mate) (profCols p4Mate) (t + 2) ∧
      Bal (profRows p4Mate) (profCols p4Mate) (17 + 1 - t) ∧
      Bal (profRows p4Mate) (profCols p4Mate) (17 + 1 - (t + 2))) := by
    rw [p4Mate_rows, p4Mate_cols]; unfold Bal below; decide +kernel
  exact key s (Finset.mem_range.2 (by omega)) hs1 ⟨b1, b2, b3, b4⟩

end SkewRestorationClock.Cell
