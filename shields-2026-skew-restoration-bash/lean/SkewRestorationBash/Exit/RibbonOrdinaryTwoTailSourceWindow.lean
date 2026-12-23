/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymSourceBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailCase

/-!
# Source windows of an ordinary two-tail mark

The grid cuts, the flag words of a pin window and the live-pin corner of the source do not use
the tail count.  This file records them for a mark with both a lower and an upper tail, with
phases \(s<w\) and \(0<t\).  In this regime the zero-pin window has the column flag at its
start present, so its top corner is not forced to vanish.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing

/-- The pin window flags of the forward source at a pin of bit `b`, for any phases. -/
theorem two_tail_source_pin_flags {F : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F)
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    {c : ℤ} (hc : 0 ≤ c) (hcw : c ≤ χ.ω.widthZ) :
    Xw F (j * χ.period + c) =
        Xw χ.ω.W c - (if c = s then 1 - Xw χ.D j else 0) ∧
      Yw F (j * χ.period + c) =
        Yw χ.ω.W c - (if c = t then 1 - Xw χ.D j else 0) :=
  ordinary_source_interior_driver_words hχ hW hHH hI hph (j := (j : ℤ)) (c := c)
    (by exact_mod_cast hj) (by exact_mod_cast hjM) hc hcw

/-- At a zero-bit pin of a two-tail mark, the column flag at the window start is present. -/
theorem two_tail_zero_pin_col_start {F : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F)
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht : 0 < t) {j : ℕ} (hj : 0 < j)
    (hjM : j < span χ.D) :
    Yw F (j * χ.period) = 1 := by
  have h := two_tail_source_pin_flags hχ hW hHH hI hph hj hjM (c := 0) le_rfl
    (by change (0 : ℤ) ≤ (χ.ω.width : ℤ); positivity)
  rw [add_zero] at h
  rw [h.2, ite_eq_right (by omega), sub_zero]
  exact Yw_zero _

end SkewRestorationBash
