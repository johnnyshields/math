/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2D2mEntry.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2D2mBlock
import SkewRestorationClock.Compensation.Comp2RotatedSolve
import SkewRestorationClock.Domino.StripSquare
import SkewRestorationClock.Domino.HorizonMotion

/-!
# The first entries of a cyclic projection

For a cyclic projection `Q = M_{1/û} L M_{𝓗 û}` the entry `Q(k, j) = [z^k] Q z^j` with `j, k < p` is
the `(k, j)` entry of the `t = 0` matrix, the product of the `t = 0` gauges `M_{1/û}`, `M_{𝓗 û}`
(lower triangular, with nonzero diagonal when `û(0) ≠ 0`, `𝓗(0) ≠ 0`) and the constant padded
inverse.

* `entry_const`: the entry formula;
* `cut_counts`: the first `μ` sites of the rotated, rise-suppressed selection balance when
  the rises in `[r, r + μ)` number the height gained.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewRestorationClock.Domino SkewRestorationClock.Operators SkewGluing PowerSeries Matrix

open Classical

variable {p : ℕ}

theorem entry_const (L : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (H û : LambdaField⟦X⟧)
    (k j : Fin p) :
    coeff (k : ℕ) (cycApply (cycProj L H û) (X ^ (j : ℕ))) =
      (constM (phaseMat p û⁻¹) * constM L * constM (phaseMat p (H * û))) k j := by
  have h := coeff_cycApply_X_pow (cycProj L H û) j k 0
  simp only [zero_mul, zero_add] at h
  rw [h]
  unfold cycProj
  rw [← constM_mul, ← constM_mul]
  unfold constM
  rw [Matrix.map_apply, coeff_zero_eq_constantCoeff_apply]

theorem lowerUnit_gauge {g : LambdaField⟦X⟧} (hg : constantCoeff g ≠ 0) :
    LowerUnit (constM (phaseMat p g)) := lowerUnit_phaseMat_map hg

end SkewRestorationClock.Compensation
