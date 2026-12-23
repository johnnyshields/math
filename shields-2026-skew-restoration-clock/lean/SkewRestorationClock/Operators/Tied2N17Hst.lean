/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Tied2N17Rows
import SkewRestorationClock.Operators.Tied2PoleBridge
import SkewRestorationClock.Operators.Tied2CapDerive
import SkewRestorationClock.Operators.Tied2UniqueChart
import SkewRestorationClock.Strip.Band

/-!
# The start indicators `hst` of the `N = 17` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`): the argument `hst` of `Cell.n17_incl_unique`.

The proper board of `n17Partner` has columns `{1, 3, 4, 6, 9, 10, 12, 13, 15}` and rows
`{2, 3, 5, 8, 9, 11, 12, 14, 15}`.  Its window `[3, 5]` is the unit block `[3, 3]` (column `3`, row `3`)
followed by the component `[4, 5]` (column `4`, row `5`); its window `[0, 2]` is the component `[1, 2]`
(column `1`, row `2`).  So for every irreducible `s` the start indicators at the local positions `0, 1, 2`
agree: no color but the unit starts at `3`, `5` is not a column, `0` and `2` are not columns, and the
components `[4, 5]` and `[1, 2]` have equal local flags and cuts at both ends (`startsColor_shift_y` on
the windows `[4, 5]`, `[1, 2]`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Windows
  SkewRestorationClock.Strip SkewRestorationClock.Grid SkewRestorationClock.Words

theorem n17_cast_natSel {n : ℕ} (P : Profile n) {m' : ℕ} (hm' : Prof.span P = m')
    {CH IH : Finset (Fin (m' + 1))}
    (h : IsPaddedInverse (mulMat m' jtSeries) (castBoard P hm') CH IH) :
    natSet CH = natC P ∧ natSet IH = natR P := by
  subst hm'
  obtain ⟨h1, h2⟩ := padded_sel_unique h (Prof.isPaddedInverse_properPaddedInverse P)
  subst h1 h2
  exact ⟨natSet_image_properCol P, natSet_image_properRow P⟩

theorem n17Partner_natC : natC n17Partner = {1, 3, 4, 6, 9, 10, 12, 13, 15} := by decide +kernel

theorem n17Partner_natR : natR n17Partner = {2, 3, 5, 8, 9, 11, 12, 14, 15} := by decide +kernel

theorem n17Partner_hAt'' : hAt (profRows n17Partner, profCols n17Partner) 1 = 0 ∧
    hAt (profRows n17Partner, profCols n17Partner) 4 = 0 := by
  rw [n17Partner_rows, n17Partner_cols]
  exact ⟨by decide +kernel, by decide +kernel⟩

theorem n17Partner_cut_of_hAt {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ 17)
    (h : hAt (profRows n17Partner, profCols n17Partner) d = 0) :
    IsCut (Prof.properPaddedInverse n17Partner) d := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  refine isCut_properPadded_generic n17Partner hd1 (by rw [n17Partner_span]; omega) ?_
  have := hAt_eq_heightB n17Partner (fun h => by have := cols_pos _ h; omega)
    (profRows_zero_notMem _) (k := k) (by rw [n17Partner_span]; omega)
  show heightB n17Partner.cells k = 1
  omega

theorem n17_hst (hm : Prof.span n17Partner = Prof.span n17Mate)
    {CH IH : Finset (Fin (Prof.span n17Mate + 1))}
    (hH : IsPaddedInverse (mulMat (Prof.span n17Mate) jtSeries) (n17LH hm) CH IH)
    {e : CH ≃ IH}
    (he : ∀ c d : CH, ((c : Fin (Prof.span n17Mate + 1)) : ℕ) < (d : Fin (Prof.span n17Mate + 1)) →
      ((e c : Fin (Prof.span n17Mate + 1)) : ℕ) < ((e d : Fin (Prof.span n17Mate + 1)) : ℕ))
    (hweak : ∀ c : CH, ((c : Fin (Prof.span n17Mate + 1)) : ℕ) ≤
      ((e c : Fin (Prof.span n17Mate + 1)) : ℕ))
    (E : PoleExp) :
    ∀ l,
      (HeadBoard.ofWindow he hweak hH n17_hws
        (n17LH_cuts hm).1 (n17LH_cuts hm).2.1).start E.s l =
        (HeadBoard.ofWindow he hweak hH n17_hw0 (isCut_zero (n17LH hm))
          (by simpa using (n17LH_cuts hm).1)).start E.s l := by
  intro l
  have hirr := E.hirr
  by_cases hl : l ≤ 2
  swap
  · rw [HeadBoard.start_eq_zero _ _ (by omega : 2 < l), HeadBoard.start_eq_zero _ _ (by omega : 2 < l)]
  rw [head_start_eq_startInd he hweak hH _ (n17LH_cuts hm).1 (n17LH_cuts hm).2.1 hirr
      (i := 1) (p := 3) rfl hl,
    head_start_eq_startInd he hweak hH _ (isCut_zero _) (by simpa using (n17LH_cuts hm).1) hirr
      (i := 0) (p := 3) (by simp) hl]
  -- the selections of the board
  obtain ⟨hc, hi⟩ := n17_cast_natSel n17Partner hm hH
  have hnC : natSet CH = {1, 3, 4, 6, 9, 10, 12, 13, 15} := by rw [hc, n17Partner_natC]
  have hnI : natSet IH = {2, 3, 5, 8, 9, 11, 12, 14, 15} := by rw [hi, n17Partner_natR]
  -- a start is a column
  have hcol : ∀ x, x ∈ startsColor e E.s → x ∈ natSet CH := by
    intro x hx
    obtain ⟨c, -, hcx⟩ := (mem_startsColor e E.s x).mp hx
    exact (mem_natSet _ _).mpr ⟨c.1, c.2, hcx⟩
  -- the unit start at `3`
  have hfl : boardFlags e = (({2, 3, 5, 8, 9, 11, 12, 14, 15} : Finset ℕ),
      ({1, 3, 4, 6, 9, 10, 12, 13, 15} : Finset ℕ)) := Prod.ext hnI hnC
  have h3 : 3 ∈ startsColor e 1 := by
    rw [Homog.mem_startsUnit_flags he hweak, hfl]
    refine ⟨by rw [n17Mate_span]; omega, by decide, by decide, by decide +kernel⟩
  have h3' : 3 ∉ startsColor e E.s := by
    intro h
    have := startsColor_assoc_of_mem e h h3
    exact hirr.not_isUnit (associated_one_iff_isUnit.mp this)
  have h0 : 0 ∉ startsColor e E.s := fun h => by
    have := hcol 0 h; rw [hnC] at this; revert this; decide
  have h2 : 2 ∉ startsColor e E.s := fun h => by
    have := hcol 2 h; rw [hnC] at this; revert this; decide
  have h5 : 5 ∉ startsColor e E.s := fun h => by
    have := hcol 5 h; rw [hnC] at this; revert this; decide
  -- the components `[4, 5]` and `[1, 2]`
  have hm17 : Prof.span n17Mate = 17 := n17Mate_span
  have c1 := n17_cast_cut n17Partner hm (n17Partner_cut_of_hAt (by norm_num) (by norm_num)
    n17Partner_hAt''.1)
  have c4 := n17_cast_cut n17Partner hm (n17Partner_cut_of_hAt (by norm_num) (by norm_num)
    n17Partner_hAt''.2)
  have c3 := (n17LH_cuts hm).1
  have c6 := (n17LH_cuts hm).2.1
  have hw4 : 4 + (1 + 1) ≤ Prof.span n17Mate + 1 := by omega
  have hw1 : 1 + (1 + 1) ≤ Prof.span n17Mate + 1 := by omega
  have hsel : ∀ S : Finset (Fin (Prof.span n17Mate + 1)),
      (∀ x : Fin (1 + 1), (4 + (x : ℕ) ∈ natSet S ↔ 1 + (x : ℕ) ∈ natSet S)) →
      winSel 4 1 hw4 S = winSel 1 1 hw1 S := by
    intro S hS
    ext x
    rw [Operators.mem_winSel_iff, Operators.mem_winSel_iff]
    exact hS x
  have hC := hsel CH (fun x => by
    rw [hnC]
    have hx : (x : ℕ) < 2 := x.2
    generalize (x : ℕ) = k at hx ⊢
    interval_cases k <;> decide)
  have hI := hsel IH (fun x => by
    rw [hnI]
    have hx : (x : ℕ) < 2 := x.2
    generalize (x : ℕ) = k at hx ⊢
    interval_cases k <;> decide)
  have h41 := startsColor_shift_y he hweak hH hw4 hw1 c4 (by simpa using c6) c1 (by simpa using c3)
    hC hI E.s (y := 0) (by omega)
  simp only [add_zero] at h41
  interval_cases l
  · simp [startInd, h3', h0]
  · simp only [startInd, show 1 * 3 + 1 = 4 from rfl, show 0 * 3 + 1 = 1 from rfl]
    exact if_congr h41 rfl rfl
  · simp [startInd, h5, h2]

end SkewRestorationClock.Cell
