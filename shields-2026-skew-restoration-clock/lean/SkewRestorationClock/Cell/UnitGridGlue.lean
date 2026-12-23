/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.FreeStopStartFinal

/-!
# A gridded ratio of two units is a grid series times the denominator

Formalizes `shields-2026-skew-restoration-clock.tex`, «Heads on a grid» (`lem:calibration`): the
ratio of the unit of the mate to that of the source is gridded below a degree.

`unit_agree_of_gridded`: if `U_H / U_F` has no coefficient of degree `k < N` with `p ∤ k`, and both
units have constant coefficient `1`, then below `N` the unit `U_H` is `U_F` times a series in `z^p` with
constant coefficient `1`, the form `hU` of `lem_free_stop_chart_start_calibrated` takes.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewRestorationClock.Operators PowerSeries SkewRestorationClock.Strip SkewRestorationClock.Grid

theorem unit_agree_of_gridded {p N : ℕ} (hp : 0 < p) {UH UF : LambdaField⟦X⟧}
    (hF0 : constantCoeff UF = 1) (hH0 : constantCoeff UH = 1)
    (hg : GriddedBelow p N (UH * UF⁻¹)) :
    ∃ l : LambdaField⟦X⟧, coeff 0 l = 1 ∧
      ∀ n, n < N → coeff n UH = coeff n (UF * gridExpand p l) := by
  set R := UH * UF⁻¹ with hR
  have hUF : UF * UF⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [hF0]; exact one_ne_zero)
  have hUH : UH = UF * R := by
    rw [hR, mul_left_comm, hUF, mul_one]
  have h0 : constantCoeff R = 1 := by
    rw [hR, map_mul, PowerSeries.constantCoeff_inv, hF0, hH0]; simp
  refine ⟨PowerSeries.mk fun n => coeff (n * p) R, ?_, fun n hn => ?_⟩
  · simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using h0
  · rw [hUH]
    refine Strip.coeff_mul_congr_right UF (fun k hk => ?_)
    by_cases hd : p ∣ k
    · obtain ⟨q, rfl⟩ := hd
      simp [gridExpand, hp.ne', Nat.mul_div_cancel_left _ hp, mul_comm]
    · simp [gridExpand, hd, hg k (by omega) hd]

end SkewRestorationClock.Cell
