/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Clocks.ClockLag
import SkewExistenceAyb.Tests.Witness

/-!
# A consistency instance of the lag data

`LagData` on a row of twelve cells compared with itself, with lag `D = 2K`.  All differences are
zero, so the conclusion is trivial on it, and the hypothesis `marker` (the lag `D = K`) is not
exercised: that case needs two words which differ at the lag.
-/

namespace SkewExistenceAyb

open SkewGluing

example : ∃ (F : Diagram) (h : Coequal F F 12),
    LagData h PowerSeries.X 12 0 2 2 4 0 0 1 := by
  have hF : IsConnectedSkew (rowCells 0 12) := isConnectedSkew_rowCells (by omega)
  have hs : span (rowCells 0 12) = 12 := by rw [span_rowCells]; omega
  set h : Coequal (rowCells 0 12) (rowCells 0 12) 12 := ⟨hF, hF, rfl, hs⟩ with hh
  have zx : h.xM = 0 := by
    unfold Coequal.xM
    exact sub_self _
  have ze : ∀ i j, ent h.xM i j = 0 := fun i j => by
    rw [zx]
    unfold ent
    split_ifs <;> rfl
  have zt : ∀ u w : ℤ,
      chronTab (boxTab (substXY PowerSeries.X (ent h.xM)) 12) 12 u w = 0 := by
    intro u w
    have zs : ∀ i j, substXY PowerSeries.X (ent h.xM) i j = 0 := fun i j => by
      unfold substXY
      exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by rw [ze, mul_zero]
    unfold chronTab zent boxTab
    split_ifs
    · exact zs _ _
    · rfl
    · rfl
  refine ⟨_, h,
    { unit := PowerSeries.constantCoeff_X
      tangent := PowerSeries.coeff_one_X
      base_le := le_rfl
      through := by omega
      step_gt := by omega
      step_divisor := by omega
      step_base := by omega
      divisor_pos := by omega
      divisor_lag := by omega
      lag_le := by omega
      lag_base := by omega
      first_le := le_rfl
      post_span := by omega
      before := by omega
      earlier := fun _ _ w _ _ hne => absurd (zt _ w) hne
      low := fun _ _ => rfl
      flat := fun t t2 _ => ?_
      marker := fun e => by omega }⟩
  rw [PowerSeries.coeff_X, ite_eq_right (by omega)]

end SkewExistenceAyb
