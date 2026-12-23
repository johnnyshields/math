/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/RotateCuts.lean (dependency closure of the cell admission)
import SkewRestorationClock.Grid.PosCompReflect
import SkewRestorationClock.Domino.WordCut

/-!
# The turned reading: large intervals, cuts, and the failure of a common layout

For the turned board `antiT (properPaddedInverse P)` the large intervals are those of the turned
profile `P.rotate`.

* `largeExtremes_projOp_antiT_rotate`: `LargeOnGrid P.rotate p w` gives `LargeExtremes` of the
  turned reading with the intervals `compLarge P.rotate p w`;
* `compLarge_cuts_antiT`: the ends `a p` and `a p + (l p + w + 1)` of an interval of
  `compLarge P.rotate p w` are cuts of `antiT (properPaddedInverse P)`
  (`isCut_antiT_of_hAt` at the reflected positions);
* `not_layoutSymmetric`: the two readings do not share their intervals in general: the profile of
  two rows of lengths `5, 3` overlapping in `3` cells has the positive component `[1, 3]` of the
  flags and span `6`, and its reflection `[3, 5]` is not a component.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Windows

section Rotate

variable {n : ℕ} (P : Profile n)

/-- **`LargeExtremes` of the turned reading** from the grid positions of the turned components. -/
theorem largeExtremes_projOp_antiT_rotate {p w : ℕ} (hp : 0 < p) (h : LargeOnGrid P.rotate p w) :
    LargeExtremes (projOp (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries)
      (compLarge P.rotate p w) p w := by
  intro a₀ b₀ hne hreach
  have hab : (a₀ : ℕ) < b₀ := by omega
  obtain ⟨A, B, hAB, h1, h2⟩ := posComp_of_projOp_antiT_ne_zero P a₀ b₀ hab hne
  have hrefl := isPosComp_reflect P hAB
  have hBs : B ≤ Prof.span P := (rows_lt_span P (posComp_b hAB).1).le
  have ha0 := a₀.2
  have hb0 := b₀.2
  obtain ⟨a, l, ha, hb⟩ := h _ _ hrefl (by omega)
  refine ⟨a, l, ?_, by omega, by omega⟩
  unfold compLarge
  rw [← ha, ← hb]; exact hrefl

/-- **The cuts of the turned board at the ends of the turned intervals.** -/
theorem compLarge_cuts_antiT {p w a l : ℕ} (h : compLarge P.rotate p w a l) :
    IsCut (antiT (Prof.properPaddedInverse P)) (a * p) ∧
      IsCut (antiT (Prof.properPaddedInverse P)) (a * p + (l * p + w + 1)) := by
  have hsp : Prof.span P.rotate = Prof.span P := Domino.span_rotate_eq P
  have hB : (a + l) * p + w < Prof.span P := by
    have := rows_lt_span P.rotate (posComp_b h).1
    rw [hsp] at this; exact this
  have hA := h.2.1
  have hE := h.2.2.2
  have hAb : a * p ≤ Prof.span P + 1 := by have := h.1; omega
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (a * p) with h0 | h0
    · rw [h0]; intro k l hk; omega
    · refine isCut_antiT_of_hAt P h0 hAb ?_
      rw [← hAt_rotate P hAb]; exact hA
  · have hd : a * p + (l * p + w + 1) = (a + l) * p + w + 1 := by ring
    rw [hd]
    refine isCut_antiT_of_hAt P (by omega) (by omega) ?_
    rw [← hAt_rotate P (by omega)]; exact hE

end Rotate

/-- two rows of lengths 5 and 3 overlapping in 3 cells. -/
def cexP : Profile 1 := ⟨![5, 3], ![2], by decide, by decide, by decide⟩

theorem cex_rows : profRows cexP = {3} := by
  unfold profRows; decide

theorem cex_cols : profCols cexP = {1} := by
  unfold profCols; decide

theorem cex_span : Prof.span cexP = 6 := by
  unfold Prof.span; decide

theorem cex_comp : IsPosComp (profRows cexP, profCols cexP) 1 3 := by
  rw [cex_rows, cex_cols]
  refine ⟨by omega, ?_, fun j h1 h2 => ?_, ?_⟩
  · simp [hAt, step]
  · interval_cases j <;> simp [hAt, step, Finset.sum_range_succ]
  · simp [hAt, step, Finset.sum_range_succ]

theorem not_layoutSymmetric : ¬ LayoutSymmetric cexP 2 := by
  intro h
  have := h 1 3 cex_comp (by omega)
  rw [cex_span] at this
  have h0 := this.2.1
  rw [cex_rows, cex_cols] at h0
  simp [hAt, step, Finset.sum_range_succ] at h0

end SkewRestorationClock.Grid
