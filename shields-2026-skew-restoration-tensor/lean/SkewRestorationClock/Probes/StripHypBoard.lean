/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/StripHypBoard.lean (spanning ribbon head inclusions: clock import closure)
import SkewRestorationClock.Probes.PrivateReturnFinal
import SkewRestorationClock.Probes.StripTransport

/-!
# `StripHyp` of a board from the geometric restrictions

`Probes.StripHyp P n p w M` bundles the row bound, the band periodicity, the private-column bound of
`K = P M_n`, the vanishing first row, a unit `n` and `P P = P`.  For the projection of a padded
inverse `L` of `M_H` with `0 ∉ C`, `H = jtSeries`, and the compensation `n = (H U U')⁻¹`, the last
three are consequences of the board: `projOp_row_zero`, `constantCoeff_wOf`, `projOp_idem`.
`stripHyp_of_board` leaves only the three restrictions of `lem:strip`: `StripRows`, `StripPeriodic`,
`StripColsPriv`.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Domino
  PowerSeries Matrix

/-- The compensation `M_{1/W}`, `W = H U U'`, of a board. -/
noncomputable def compN {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) :
    LambdaField⟦X⟧ :=
  (wOf jtSeries (unitU m L jtSeries) (unitU m (antiT L) jtSeries))⁻¹

/-- **`StripHyp` of a board** from the three restrictions of `lem:strip`. -/
theorem stripHyp_of_board {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : 0 ∉ C)
    (hlast : Fin.last m ∉ I) {p w M : ℕ}
    (H1 : StripRows (projOp m L jtSeries) p M)
    (H2 : StripPeriodicFrom (projOp m L jtSeries) p M p)
    (HK : StripColsPriv (projOp m L jtSeries * mulMat m (compN L)) p w M) :
    StripHyp (projOp m L jtSeries) (compN L) p w M := by
  obtain ⟨hL', h0', -⟩ := board_antiT hL h0 hlast
  have hH : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hU : constantCoeff (unitU m L jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL.row_eq_zero 0 h0)]; exact one_ne_zero
  have hU' : constantCoeff (unitU m (antiT L) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL'.row_eq_zero 0 h0')]; exact one_ne_zero
  refine ⟨H1, H2, projOp_row_zero hL h0, HK, ?_, projOp_idem hL h0⟩
  unfold compN
  rw [PowerSeries.constantCoeff_inv]
  exact inv_ne_zero (constantCoeff_wOf hH hU hU')

end SkewRestorationClock.Probes
