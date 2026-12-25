/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/CanonicalRiseReadout.lean (cited tensor)
import SkewRestorationTensor.DominoRiseReduction
import SkewRestorationTensor.PlacedSupport

/-!
# Rise promotion from the placed reads

The finite-to-bilateral original projection, Hall log response, covered mask union, unit signal,
and ambient period are actual properties of the canonical strip. Only the rotated placed reads
are supplied to `lem:rise` here.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Domino SkewRestorationClock.Operators
  SkewRestorationClock.Words PowerSeries PeriodPromotion CanonicalUnionMasks

/-- A producer of the actual placed reads at a least admissible period for a canonical strip. -/
def CanonicalPlacedReadouts : Prop :=
  ∀ (B : Diagram) (χ : Chart) (k g c : ℕ) (S : AnyStrip LambdaField (k + 1) jtSeries),
    IsConnectedSkew B → χ.IsProperLegal → χ.IsChartOf B → χ.period = k + 1 → span χ.D = 2 →
    IsPaddedInverse (phaseMat (k + 1) jtSeries) S.L
      (neutralC (cellProfile B).2 (k + 1)) (neutralI (cellProfile B).2 (k + 1)) →
    S.U = (properReading (cellProfile B).2).signal →
    c ∣ k + 1 → ∀ hc : 0 < c,
      RiseJoin.LeastAdmissibleWithin
        (matrixEntry (k + 1) (PlacedSupport.projection (by omega) S)) g c →
      Nonempty (RiseJoin.UnionReadouts
        (matrixEntry (k + 1) (PlacedSupport.projection (by omega) S))
        (unionX hc S) (unionY hc S) jtSeries (PlacedSupport.signal S) g (k + 1) (c + (k + 1)))

/-- On one canonical reading, actual union coverage and the original Hall data discharge the
unique-rise theorem’s unrotated inputs. Its remaining readouts all concern the placed solves. -/
theorem canonical_rise_of_placed_readouts {B : Diagram} {χ : Chart} {k q d : ℕ}
    (producer : CanonicalPlacedReadouts)
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hp : χ.period = k + 1) (hD : span χ.D = 2) (hdp : d ∣ k + 1)
    (S T : AnyStrip LambdaField (k + 1) jtSeries)
    (hL : IsPaddedInverse (phaseMat (k + 1) jtSeries) S.L
      (neutralC (cellProfile B).2 (k + 1)) (neutralI (cellProfile B).2 (k + 1)))
    (hproper : S.U = (properReading (cellProfile B).2).signal) :
    RiseLaw (k + 1) q d
      (rightMul (cyclicMatrixStrip (k + 1) (by omega) (cyclicCompensatedMatrix S T))
        (cyclicReadingWeight S T)) := by
  rw [PlacedSupport.projection_eq_rightMul_compensated]
  intro g c _ _ least
  have hcp : c ∣ k + 1 := least.admissible.2.1.trans hdp
  have hc : 0 < c := Nat.pos_of_dvd_of_pos hcp (by omega)
  have hd := RiseJoin.least_admissible_of_strip hc least
  obtain ⟨reads⟩ := producer B χ k g c S hB hχ hch hp hD hL hproper hcp hc hd
  have cover := covers_reduced_period (by omega) hc hcp
    (chart_covers_first_period hB hχ hch hp hD S hL hproper)
  have hspan : span B = 2 * (k + 1) + χ.ω.width := by
    simpa only [hD] using (chart_numerics_of_isChartOf hp.symm hχ hch).1
  have hcle := Nat.le_of_dvd (by omega : 0 < k + 1) hcp
  have hall := PlacedSupport.originalHallReadout S
  have hsignal := (canonical_signal_origin (by omega : 0 < k + 1) S).1
  have hu : constantCoeff (PlacedSupport.signal S) ≠ 0 := by
    change constantCoeff (PowerSeries.C S.a * S.û) ≠ 0
    rw [hsignal]
    exact one_ne_zero
  have hresult := RiseJoin.rise_of_covered_word hB hd (by omega : c ≤ span B)
    cover.1 cover.2 (by omega) hcp constantCoeff_jtSeries reads
    (obeys_canonical_union (by omega) hc hcp S) hu hall
    (PlacedSupport.projection_ambient_period (by omega) S)
  exact RiseJoin.private_period_of_entries hresult.2.2

private theorem readingWeight_comm {k : ℕ} (S T : AnyStrip LambdaField (k + 1) jtSeries) :
    cyclicReadingWeight S T = cyclicReadingWeight T S := by
  unfold cyclicReadingWeight wOf
  rw [mul_comm (PowerSeries.C S.a * S.û) (PowerSeries.C T.a * T.û)]

/-- The four rise inputs are obtained from the same placed-readout producer on each actual
forward or turned chart. No independent period or rise hypothesis remains at the comparison. -/
theorem CanonicalPlacedReadouts.riseUpgrade (producer : CanonicalPlacedReadouts) :
    CanonicalRiseUpgrade := by
  intro B H χ θ k r P Q S S' T T' hB hH hχ hθ hch hch' hp hp' hD hC
    hP hQ hcanonical q d _ _ _ hdp _
  obtain ⟨⟨uS, uS', uT, uT'⟩, LL, LR, RL, RR⟩ := hcanonical.1
  have uF : S.U = (properReading (cellProfile B).2).signal := by rwa [hP]
  have uG : T.U = (properReading (cellProfile H).2).signal := by rwa [hQ]
  have uF' : S'.U = (properReading (cellProfile (rotate B)).2).signal := by
    rw [cellProfile_rotate hB, hP]
    change S'.U = unitU (Prof.span P.rotate) (Prof.properPaddedInverse P.rotate) jtSeries
    rwa [unitU_rotate]
  have uG' : T'.U = (properReading (cellProfile (rotate H)).2).signal := by
    rw [cellProfile_rotate hH, hQ]
    change T'.U = unitU (Prof.span Q.rotate) (Prof.properPaddedInverse Q.rotate) jtSeries
    rwa [unitU_rotate]
  have hD' : span χ.rotate.D = 2 := by change span (rotate χ.D) = 2; rwa [span_rotate]
  have hC' : span θ.rotate.D = 2 := by change span (rotate θ.D) = 2; rwa [span_rotate]
  have f := canonical_rise_of_placed_readouts (q := q) producer hB hχ hch hp hD hdp
    S S' LL uF
  have g := canonical_rise_of_placed_readouts (q := q) producer hH hθ hch' hp' hC hdp
    T T' RL uG
  have f' := canonical_rise_of_placed_readouts (q := q) producer (isConnectedSkew_rotate hB)
    hχ.rotate (TwoRoots.chart_rotate hχ hch) (chart_turn_period hp) hD' hdp S' S LR uF'
  have g' := canonical_rise_of_placed_readouts (q := q) producer (isConnectedSkew_rotate hH)
    hθ.rotate (TwoRoots.chart_rotate hθ hch') (chart_turn_period hp') hC' hdp T' T RR uG'
  rw [readingWeight_comm S' S] at f'
  rw [readingWeight_comm T' T] at g'
  exact ⟨f, g, g', f'⟩

end SkewRestorationTensor
