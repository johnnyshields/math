/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/MateStrip.lean (spanning ribbon head inclusions: clock import closure)
import SkewRestorationClock.Probes.StripHypBoard
import SkewRestorationClock.Operators.SpanHeadAbs

/-!
# The strip restrictions of the mate: the exact input

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof): "A grid shift preserves the nongrid row and nonpivot column restrictions
of `lem:strip`.  On a principal band a positive grid shift of a tested row or column gives zero by these
restrictions." and "Both `f` and `g` start at or after `p`. ... Canceling `C` now gives `eq:edge`."

`MateStrip L p M` is the whole-matrix statement about the mate's nongrid rows that the compensated
chain consumes (`StripHyp` of the mate readings): in both readings the nongrid rows below `M p` see no
input beyond their band (`StripRows`) and are periodic in the band for the columns `y ≥ p`
(`StripPeriodicFrom`).  `stripHyp_of_mateStrip` shows that this is the only input: the first row, the
unit, the idempotence and the private-column bound of `𝒦` (the row bound of the other reading) follow
from the padded inverse.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Domino
  PowerSeries Matrix

variable {m : ℕ}

/-- **The nongrid rows of the mate agree with the strip rows**, in both readings: the row bound and the
band periodicity for the columns `y ≥ p`. -/
def MateStrip (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (p M : ℕ) : Prop :=
  StripRows (projOp m L jtSeries) p M ∧ StripRows (projOp m (antiT L) jtSeries) p M ∧
    StripPeriodicFrom (projOp m L jtSeries) p M p ∧
    StripPeriodicFrom (projOp m (antiT L) jtSeries) p M p

/-- The private-column bound of `𝒦 = P M_{1/W}` from the row bound of the other reading. -/
theorem colsPriv_of_other {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {p w M : ℕ}
    (hH : constantCoeff jtSeries ≠ 0) (hU : constantCoeff (unitU m L jtSeries) ≠ 0)
    (hU' : constantCoeff (unitU m (antiT L) jtSeries) ≠ 0) (hp : 0 < p) (hw : w < p)
    (hm : m = M * p + w) (H : StripRows (projOp m (antiT L) jtSeries) p M) :
    StripColsPriv (projOp m L jtSeries * mulMat m (compN L)) p w M := by
  have e : projOp m L jtSeries * mulMat m (compN L) = kOp L (unitU m L jtSeries)
      (unitU m (antiT L) jtSeries) := projOpOf_mul_inv_wOf L hH hU hU'
  rw [e]
  refine stripColsPriv_of_antiT _ hp hm hw ?_
  rw [antiT_kOp]
  have e2 : projOp m (antiT L) jtSeries *
      mulMat m (wOf jtSeries (unitU m (antiT L) jtSeries) (unitU m L jtSeries))⁻¹ =
      kOp (antiT L) (unitU m (antiT L) jtSeries) (unitU m L jtSeries) :=
    projOpOf_mul_inv_wOf (antiT L) hH hU' hU
  rw [← e2]
  exact stripRows_right _ _ H

/-- **`StripHyp` of both readings of the mate from `MateStrip`.** -/
theorem stripHyp_of_mateStrip {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : 0 ∉ C)
    (hlast : Fin.last m ∉ I) {p w M : ℕ} (hp : 0 < p) (hw : w < p) (hm : m = M * p + w)
    (hMS : MateStrip L p M) :
    StripHyp (projOp m L jtSeries) (compN L) p w M ∧
      StripHyp (projOp m (antiT L) jtSeries) (compN (antiT L)) p w M := by
  obtain ⟨hL', h0', hlast'⟩ := board_antiT hL h0 hlast
  obtain ⟨R1, R2, P1, P2⟩ := hMS
  have hH : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hU : constantCoeff (unitU m L jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL.row_eq_zero 0 h0)]; exact one_ne_zero
  have hU' : constantCoeff (unitU m (antiT L) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL'.row_eq_zero 0 h0')]; exact one_ne_zero
  refine ⟨stripHyp_of_board hL h0 hlast R1 P1 (colsPriv_of_other hH hU hU' hp hw hm R2),
    stripHyp_of_board hL' h0' hlast' R2 P2 ?_⟩
  have := colsPriv_of_other (L := antiT L) (p := p) (w := w) (M := M) hH hU'
    (by rw [antiT_antiT]; exact hU) hp hw hm (by rw [antiT_antiT]; exact R1)
  exact this

end SkewRestorationClock.Probes
