/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairEnter.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2PairHfree
import SkewRestorationClock.Cell.Pair20Cells
import SkewRestorationClock.Cell.CopyCuts
import SkewRestorationClock.Windows.BordersWinIsCut

/-!
# The first internal head of the `N = 20` mate spans, and no window carries both reads' cuts

`lem:enter`, `prop:spanning`, `lem:include`: `Operators.lem_enter_mate` and the nonspanning
single-signature chain (`Cell.firstHeadBetween_single`) need, at a window `s` with `1 ≤ s`, the cuts
of the proper board at `s` and `s + (w + 1)` in both reads (the board and its turn).

* `pairMate_comp_head`: the flags of `pairMate` have the positive component `[3, 5]`: the first
  internal head (window `p = 3`) of the mate spans, its component opening at local position `0` and
  closing at `w = 2`.  This is the case `prop:spanning` treats, not the nonspanning one.
* `cut_window_balance`: the four cuts at `s`, `s + 3` of the board and its turn give the balance of
  the flags at `s`, `s + 3`, `21 - s`, `18 - s`.
* `pairMate_no_enter_window`, `pairSrc_no_enter_window`: no `s` with `1 ≤ s ≤ 17` has those four
  cuts, for the proper board of `pairMate` and of `pairSrc`.  The window `s = 18` (the terminal
  window `M p`, with `s + 3 = 21` the top cut) does carry them.  (At a generic point the cut sets of
  both boards are exactly the balanced positions.)

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon Matrix

/-- **The first internal head of the mate spans**: `[3, 5]` is a positive component of the flags. -/
theorem pairMate_comp_head : IsPosComp (profRows pairMate, profCols pairMate) 3 5 := by
  rw [pairMate_rows, pairMate_cols, isPosComp_iff_bdd]; decide +kernel

/-- **The cuts at `s` and `s + 3` of a board and of its turn give four balances.** -/
theorem cut_window_balance {n : ℕ} (P : Profile n) {s : ℕ} (hs : s + 3 ≤ Prof.span P + 1)
    (h1 : IsCut (Prof.properPaddedInverse P) s) (h2 : IsCut (Prof.properPaddedInverse P) (s + 3))
    (h3 : IsCut (antiT (Prof.properPaddedInverse P)) s)
    (h4 : IsCut (antiT (Prof.properPaddedInverse P)) (s + 3)) :
    Bal (profRows P) (profCols P) s ∧ Bal (profRows P) (profCols P) (s + 3) ∧
      Bal (profRows P) (profCols P) (Prof.span P + 1 - s) ∧
      Bal (profRows P) (profCols P) (Prof.span P + 1 - (s + 3)) := by
  have back : ∀ {t : ℕ}, t ≤ Prof.span P + 1 → IsCut (antiT (Prof.properPaddedInverse P)) t →
      IsCut (Prof.properPaddedInverse P) (Prof.span P + 1 - t) := by
    intro t ht h
    have := isCut_antiT_of (antiT (Prof.properPaddedInverse P)) (d := Prof.span P + 1 - t)
      (by rw [show Prof.span P + 1 - (Prof.span P + 1 - t) = t by omega]; exact h)
    rwa [antiT_antiT] at this
  exact ⟨bal_of_isCut_profile P h1, bal_of_isCut_profile P h2,
    bal_of_isCut_profile P (back (by omega) h3), bal_of_isCut_profile P (back (by omega) h4)⟩

/-- **No window `1 ≤ s ≤ 17` of the mate carries the cuts of both reads at `s` and `s + 3`.** -/
theorem pairMate_no_enter_window {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ 17)
    (h1 : IsCut (Prof.properPaddedInverse pairMate) s)
    (h2 : IsCut (Prof.properPaddedInverse pairMate) (s + 3))
    (h3 : IsCut (antiT (Prof.properPaddedInverse pairMate)) s)
    (h4 : IsCut (antiT (Prof.properPaddedInverse pairMate)) (s + 3)) : False := by
  have hsp : Prof.span pairMate = 20 := pairMate_span
  obtain ⟨b1, b2, b3, b4⟩ := cut_window_balance pairMate (by omega) h1 h2 h3 h4
  rw [hsp] at b3 b4
  have key : ∀ t ∈ Finset.range 18, 1 ≤ t → ¬ (Bal (profRows pairMate) (profCols pairMate) t ∧
      Bal (profRows pairMate) (profCols pairMate) (t + 3) ∧
      Bal (profRows pairMate) (profCols pairMate) (20 + 1 - t) ∧
      Bal (profRows pairMate) (profCols pairMate) (20 + 1 - (t + 3))) := by
    rw [pairMate_rows, pairMate_cols]; unfold Bal below; decide +kernel
  exact key s (Finset.mem_range.2 (by omega)) hs1 ⟨b1, b2, b3, b4⟩

/-- **The same for the source.** -/
theorem pairSrc_no_enter_window {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ 17)
    (h1 : IsCut (Prof.properPaddedInverse pairSrc) s)
    (h2 : IsCut (Prof.properPaddedInverse pairSrc) (s + 3))
    (h3 : IsCut (antiT (Prof.properPaddedInverse pairSrc)) s)
    (h4 : IsCut (antiT (Prof.properPaddedInverse pairSrc)) (s + 3)) : False := by
  have hsp : Prof.span pairSrc = 20 := pairSrc_span
  obtain ⟨b1, b2, b3, b4⟩ := cut_window_balance pairSrc (by omega) h1 h2 h3 h4
  rw [hsp] at b3 b4
  have key : ∀ t ∈ Finset.range 18, 1 ≤ t → ¬ (Bal (profRows pairSrc) (profCols pairSrc) t ∧
      Bal (profRows pairSrc) (profCols pairSrc) (t + 3) ∧
      Bal (profRows pairSrc) (profCols pairSrc) (20 + 1 - t) ∧
      Bal (profRows pairSrc) (profCols pairSrc) (20 + 1 - (t + 3))) := by
    rw [pairSrc_rows, pairSrc_cols]; unfold Bal below; decide +kernel
  exact key s (Finset.mem_range.2 (by omega)) hs1 ⟨b1, b2, b3, b4⟩

end SkewRestorationClock.Cell
