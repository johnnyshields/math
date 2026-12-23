/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairCorner.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2PairEnter
import SkewRestorationClock.Operators.ConjFromCorner
import SkewRestorationClock.Operators.SpanHeadIncl
import SkewRestorationClock.Operators.Tied2RotCast

/-!
# The corner of the first internal head of the `N = 20` mate is nonzero

`lem:span-head`: a cut head spans when it has a positive component from `0` to `w`; its upper
corner is then nonzero.  For the mate `pairMate` (`p = 3`, `w = 2`) the window `[3, 5]` has the
cuts of the proper board at `3` and `6`; its only selected column is `3` and its only selected row
is `5`.  The left-inverse identity at the column `3`,
`∑_{i ∈ I} L[3, i] M[i, 3] = 1`, has the terms `i < 3` killed by the lower triangular `M`, the
terms `i ≥ 6` killed by the cut at `6`, and no other row in between except `5`; hence
`L[3, 5] h_2 = 1`.

* `pairMate_corner_ne_zero`: the corner `blk L 3 3 3 0 2 = L[3, 5]` is nonzero.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon Matrix PowerSeries

theorem pairMate_corner_ne_zero :
    Operators.blk (Prof.properPaddedInverse pairMate) 3 3 (2 + 1) 0 (Fin.last 2) ≠ 0 := by
  have hsp : Prof.span pairMate = 20 := pairMate_span
  have hL := Prof.isPaddedInverse_properPaddedInverse pairMate
  have c6 : IsCut (Prof.properPaddedInverse pairMate) 6 := pairG_cut6
  have memC : ∀ k : Fin (Prof.span pairMate + 1),
      k ∈ Finset.univ.image (Prof.properCol pairMate) ↔ (k : ℕ) ∈ profCols pairMate := fun k =>
    (mem_image_col pairMate k).trans (mem_profCols_iff pairMate k).symm
  have memR : ∀ k : Fin (Prof.span pairMate + 1),
      k ∈ Finset.univ.image (Prof.properRow pairMate) ↔ (k : ℕ) ∈ profRows pairMate := fun k =>
    (mem_image_row pairMate k).trans (mem_profRows_iff pairMate k).symm
  set c3 : Fin (Prof.span pairMate + 1) := ⟨3, by omega⟩ with hc3
  set r5 : Fin (Prof.span pairMate + 1) := ⟨5, by omega⟩ with hr5
  have h3C : c3 ∈ Finset.univ.image (Prof.properCol pairMate) := by
    rw [memC]; simp [hc3, pairMate_cols]
  have h5I : r5 ∈ Finset.univ.image (Prof.properRow pairMate) := by
    rw [memR]; simp [hr5, pairMate_rows]
  have key := hL.left c3 h3C c3 h3C
  rw [if_pos rfl] at key
  rw [Finset.sum_eq_single r5] at key
  · intro hcorner
    have e : Operators.blk (Prof.properPaddedInverse pairMate) 3 3 (2 + 1) 0 (Fin.last 2) =
        Prof.properPaddedInverse pairMate c3 r5 := by
      simp only [Operators.blk, Matrix.of_apply, Operators.ext]
      rw [dif_pos ⟨by simp; omega, by simp; omega⟩]
      rfl
    rw [e] at hcorner
    rw [hcorner, zero_mul] at key
    exact zero_ne_one key
  · intro i hiI hi5
    have hiR := (memR i).1 hiI
    by_cases hlt : (i : ℕ) < 3
    · have : ¬ (c3 : ℕ) ≤ (i : ℕ) := by simp [hc3]; omega
      simp only [mulMat, Matrix.of_apply, if_neg this, mul_zero]
    · have h6 : 6 ≤ (i : ℕ) := by
        have h5 : (i : ℕ) ≠ 5 := fun h => hi5 (Fin.ext (by simpa [hr5] using h))
        rw [pairMate_rows] at hiR
        simp only [Finset.mem_insert, Finset.mem_singleton] at hiR
        omega
      have := c6 3 i (by norm_num) h6
      simp only [Operators.ext] at this
      rw [dif_pos ⟨by omega, i.2⟩] at this
      simp only [mul_eq_zero]
      left
      simpa using this
  · intro h; exact absurd h5I h

end SkewRestorationClock.Cell
