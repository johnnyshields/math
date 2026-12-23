/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Probes.CoveredWindowTrace
import SkewRestorationClock.Grid.Gridded

/-!
# `covered_window_trace` from a gridded gauge ratio

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:calibration`: "both ratios equal 1 below `p`", the ratios gridded through `S`).

`covered_window_trace_gridded`: the gauge hypotheses of `covered_window_trace` for `S = R⁻¹` follow
from `GriddedBelow p D R` and the constant term `1`, which is the form of the conclusion of
`Grid.lem_calibration_of_composites` (`GriddedBelow p (t p + 1) (ratioP ...)`).  The degree needed is
`D = l p` for a component of coarse span `l` (the shifts of a window of index below `l` are below
`l p`), so a component with `l ≤ t` is covered by `D = t p + 1`.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewRestorationClock.Operators SkewRestorationClock.Ribbon PowerSeries Matrix

variable {K : Type*} [Field K] {m : ℕ}

theorem covered_window_trace_gridded (L LT : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (H U UT : K⟦X⟧) {a i p w Wd D : ℕ} (hp2 : w + 2 ≤ p) (hw : a * p + (Wd + 1) ≤ m + 1)
    (hc1 : IsCut L (a * p)) (hc2 : IsCut L (a * p + (Wd + 1)))
    (hd1 : IsCut LT (a * p)) (hd2 : IsCut LT (a * p + (Wd + 1)))
    (hL : blk L (a * p) (a * p) (Wd + 1) = blk LT (a * p) (a * p) (Wd + 1))
    (hUT : constantCoeff UT ≠ 0) (hwin : (w + 1) + i * p + (p - w - 2 + 1) ≤ Wd + 1)
    (hR0 : coeff 0 (U * UT⁻¹) = 1) (hgr : Grid.GriddedBelow p D (U * UT⁻¹))
    (hD1 : (i + 1) * p ≤ D) (hD2 : Wd + 1 ≤ D + (w + 1) + i * p)
    (hcross : ∀ i' i'' x y, i' < i'' → x ≤ Wd → y ≤ Wd →
      InWindow (w + 1) (p - w - 2 + 1) p i' x → InWindow (w + 1) (p - w - 2 + 1) p i'' y →
      ext (projOpOf LT H UT) (a * p + x) (a * p + y) = 0)
    (hstp : blk (projOpOf LT H UT) ((w + 1) + (a + i) * p) ((w + 1) + (a + i) * p)
        (p - w - 2 + 1) = blk (projOpOf LT H UT) (w + 1) (w + 1) (p - w - 2 + 1))
    (v : ℕ) :
    Matrix.trace (shiftMat (p - w - 2 + 1) v *
        blk (projOpOf L H U) ((w + 1) + (a + i) * p) ((w + 1) + (a + i) * p) (p - w - 2 + 1)) =
      Matrix.trace (shiftMat (p - w - 2 + 1) v *
        blk (projOpOf LT H UT) (w + 1) (w + 1) (p - w - 2 + 1)) := by
  have hp0 : p ≠ 0 := by omega
  have hc : constantCoeff (U * UT⁻¹) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hR0]; exact one_ne_zero
  have hS0 : coeff 0 (U * UT⁻¹)⁻¹ = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
      ← coeff_zero_eq_constantCoeff_apply, hR0]; simp
  exact covered_window_trace L LT H U UT hp2 hw hc1 hc2 hd1 hd2 hL hUT hwin hS0 hR0 hD1 hD2
    (fun d hd hnd => (hgr.inv hp0 hc) d hd hnd) (fun d hd hnd => hgr d hd hnd) hcross hstp v

end SkewRestorationClock.Probes
