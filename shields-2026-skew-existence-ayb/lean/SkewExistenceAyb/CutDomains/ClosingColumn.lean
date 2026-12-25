/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CutDomains.Identity

/-!
# Entries in a closing column, without privacy of the column

* `kernel_closing_column`: the word's entry at the closing column of an item, from a row of the
  item,
  is `-ν / χ`.
* `dom_closing_column`: the entry of the smallest domain there vanishes, for a wide item.
* `kernel_eq_dom_of_inside`: the word's entry is that of the smallest domain, with a column of
  any class which is not the closing of a wide item around the interval.
* `moving_entry_of_open`: the first moving entry of a placement, with `x + T` of any class.
-/

namespace SkewExistenceAyb.CutDomains

open Finset Function SkewExistenceAyb SkewGluing SkewRestorationClock.Words
  SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Boxes
open PowerSeries (coeff)

variable {F G D D' : Diagram} {N a l b c x y j h₀ T : ℕ} {B : ZMod b → HField}
  {h : Coequal F G N} {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0}

/-- **The word's entry in the closing column of an item** is the gauge coefficient at the row. -/
theorem kernel_closing_column (M : Matched (D := D) (D' := D') h a l) (yl : y ≤ l) :
    SkewExistenceAyb.ent (cM h.left h.span_left) (a + y) (N - (a + l))
      = -(coeff y (M.left.nu h.left) * (chi M.left.connected)⁻¹) := by
  have block := M.left.local_block h.left h.span_left (x := y) (y := 0) yl (Nat.zero_le _)
  have μ0 : coeff 0 (M.left.mu h.left) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, (constantCoeff_nu M.left h.left).2]
  rw [Nat.sub_zero] at block
  rw [block, sum_eq_single_of_mem 0 (mem_range.2 (Nat.succ_pos _))]
  · rw [range_one, sum_singleton, Nat.sub_zero, μ0, mul_one,
      ent_cM_col_zero M.left.connected M.left.span_eq, ite_eq_left ⟨rfl, rfl⟩, zero_sub, mul_neg]
  · intro p _ p0
    rw [range_one, sum_singleton, ent_cM_col_zero M.left.connected M.left.span_eq,
      ite_eq_right (fun e => p0 e.1), sub_zero, mul_zero]

/-- The entry of the smallest domain in the closing column of a wide item vanishes. -/
theorem dom_closing_column (hpos : IsPositiveItem (wordX F) (wordY F) a (a + l))
    (alF : a + l < span F) (wide : b + c < l) (yl : y < l) :
    domEntry (b + c) F h.left (a + y) (a + l) = 0 := by
  have W : Wide F (b + c) (a + y) (a + l) a l := ⟨hpos, alF, wide, by omega, le_rfl⟩
  have s := itemWord_spec h.left hpos alF
  rw [domEntry_item h.left (by omega) W, show a + y - a = y by omega,
    show a + l - a = (span (itemWord h.left hpos alF)) by rw [s.span_eq]; omega]
  exact domEntry_closing _ _

/-- **With a column of any class**: the word's entry is that of the smallest domain, if every wide
item around the interval closes strictly after the column and ends within `b` of one end. -/
theorem kernel_eq_dom_of_inside (L : LowerFacts (h.board 0 hreach) b c B) (cb : c < b)
    (N2 : 2 * b ≤ N) (least : ∀ p, Periodic B p → p = 0) (x1 : (x : ZMod b) ≠ 0) (xj : x < j)
    (near : ∀ a l, IsPositiveItem (wordX F) (wordY F) a (a + l) → a + l < N → b + c < l →
      a < x → j ≤ a + l → j < a + l ∧ (x < a + b ∨ a + l < j + b)) :
    SkewExistenceAyb.ent (cM h.left h.span_left) x (N - j) = domEntry (b + c) F h.left x j := by
  by_cases wide : ∃ al : ℕ × ℕ, Wide F (b + c) x j al.1 al.2
  swap
  · exact (domEntry_root h.left h.span_left fun a l w => wide ⟨(a, l), w⟩).symm
  obtain ⟨⟨a, l⟩, w⟩ := wide
  have alN : a + l < N := h.span_left ▸ w.2.1
  have long := w.2.2.1
  have ax := w.2.2.2.1
  have ja := w.2.2.2.2
  dsimp only at ax ja long alN
  obtain ⟨E, hE⟩ := exists_itemWord h.left w.1 w.2.1
  obtain ⟨d, -⟩ := wide_alignment L cb least hE w.1 (by omega)
  have az : (a : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 d
  have ax' : a < x := lt_of_le_of_ne ax fun ae => x1 (by rw [← ae, az])
  obtain ⟨ja', nr⟩ := near a l w.1 alN long ax' ja
  have := kernel_eq_domEntry (h := h) (hreach := hreach) (a := a) (l := l) (x := x - a)
    (j := j - a) L cb N2 least w.1 alN long (by omega) (by omega) (by omega) (by omega)
  rwa [show a + (x - a) = x by omega, show a + (j - a) = j by omega] at this

/-- **The first moving entry with `x + T` of any class**: a private row `y ≤ x`, in a domain where
no wide item contains `[x, x + h₀ + T]` strictly and none closes at `x + T` around the row. -/
theorem moving_entry_of_open (L : LowerFacts (h.board 0 hreach) b c B) (cb : c < b)
    (N2 : 2 * b ≤ N) (least : ∀ p, Periodic B p → p = 0) (hb : h₀ < b)
    (outer : ∀ a l, IsPositiveItem (wordX F) (wordY F) a (a + l) → a + l < N → b + c < l →
      ¬(a < x ∧ x + h₀ + T < a + l))
    (open_ : ∀ a l, IsPositiveItem (wordX F) (wordY F) a (a + l) → a + l < N → b + c < l →
      a < y → a + l ≠ x + T)
    (yx : y ≤ x) (yj : y < x + T) (y1 : (y : ZMod b) ≠ 0) :
    SkewExistenceAyb.ent (cM h.left h.span_left) y (N - (x + T))
      = domEntry (b + c) F h.left y (x + T) := by
  refine kernel_eq_dom_of_inside L cb N2 least y1 yj fun a l pos alN long ay ja => ?_
  have ne := open_ a l pos alN long ay
  have out : a + l ≤ x + h₀ + T := by
    by_contra n
    exact outer a l pos alN long ⟨by omega, by omega⟩
  exact ⟨lt_of_le_of_ne ja (Ne.symm ne), Or.inr (by omega)⟩

end SkewExistenceAyb.CutDomains
