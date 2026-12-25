/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/DominoPeriodCriterion.lean (cited tensor)
import SkewRestorationTensor.DominoApplication
import SkewRestorationTensor.FiniteNeutralStrip

/-!
# The actual remaining period criterion for a domino pair

On the four canonical cyclic strips of a nonliteral domino comparison, a common proper divisor
period off its grid suffices. The finite readings, cut tests, smaller charts, and transfer back to
the original parents do not need additional hypotheses.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Domino SkewRestorationClock.Operators
  SkewRestorationClock.Words PeriodPromotion PowerSeries

/-- The nonnegative-reach private rows of the actual cyclic compensated reading have period `g`. -/
def CyclicPrivatePeriod {k : ℕ} (g : ℕ) (S T : AnyStrip LambdaField (k + 1) jtSeries) : Prop :=
  PrivatePeriodThrough (k + 1) g g 0
    (cyclicMatrixStrip (k + 1) (by omega) (cyclicCompensatedMatrix S T))

/-- The period premise that remains from propagation and promotion in the actual domino case. -/
def CanonicalDominoPromotion : Prop :=
  ∀ (χ θ : Chart) (k : ℕ), χ.IsProperLegal → θ.IsProperLegal →
    χ.period = k + 1 → θ.period = k + 1 → cellSchur χ.parent = cellSchur θ.parent →
    χ.D.card = 2 → ¬ SameInnerUpToTurn χ.ω.E θ.ω.E →
    ∀ (r : ℕ) (P Q : Profile (r + 1)),
      cellProfile χ.parent = ⟨r + 1, P⟩ → cellProfile θ.parent = ⟨r + 1, Q⟩ →
      ∀ S S' T T' : AnyStrip LambdaField (k + 1) jtSeries,
        CanonicalStrips χ.parent θ.parent P Q S S' T T' →
        ∃ g, g ∣ k + 1 ∧ 1 < g ∧ g < k + 1 ∧
          CyclicPrivatePeriod g S S' ∧ CyclicPrivatePeriod g S' S ∧
          CyclicPrivatePeriod g T T' ∧ CyclicPrivatePeriod g T' T

private theorem cyclic_parent_pitch {B : Diagram} {χ : Chart} {k g r : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hp : χ.period = k + 1) (hd : span χ.D = 2) (hg : 1 < g) (hgp : g < k + 1)
    (hdiv : g ∣ k + 1) {P : Profile (r + 1)} (hP : cellProfile B = ⟨r + 1, P⟩)
    (S S' : AnyStrip LambdaField (k + 1) jtSeries)
    (hs : HeadData (Prof.span P - 2 * (k + 1)) S)
    (hs' : HeadData (Prof.span P - 2 * (k + 1)) S')
    (hL : IsPaddedInverse (phaseMat (k + 1) jtSeries) S.L
      (neutralC (cellProfile B).2 (k + 1)) (neutralI (cellProfile B).2 (k + 1)))
    (hL' : IsPaddedInverse (phaseMat (k + 1) jtSeries) S'.L
      (neutralC (cellProfile (rotate B)).2 (k + 1))
      (neutralI (cellProfile (rotate B)).2 (k + 1)))
    (hu : S.U = unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
    (hu' : S'.U = unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries)
    (hper : CyclicPrivatePeriod g S S') (hper' : CyclicPrivatePeriod g S' S) :
    HasProperPitch B g := by
  have hspan := diagram_profile_operator_span B hB
  rw [hP, (chart_numerics_of_isChartOf hp.symm hχ hch).1, hd] at hspan
  have hw : Prof.span P - 2 * (k + 1) = χ.ω.width := by
    change Prof.span P = 2 * (k + 1) + χ.ω.width at hspan
    omega
  rw [hw] at hs hs'
  have hproper : S.U = (properReading (cellProfile B).2).signal := by
    rw [hP]
    exact hu
  have hproper' : S'.U = (properReading (cellProfile (rotate B)).2).signal := by
    rw [cellProfile_rotate hB, hP]
    change S'.U = unitU (Prof.span P.rotate) (Prof.properPaddedInverse P.rotate) jtSeries
    rw [unitU_rotate]
    exact hu'
  exact (divisor_charts_of_actual_cyclic_periods hB hχ hch hp hd hg hgp hdiv S S' hs hs'
    hL hL' hproper hproper' hper hper').1

/-- Canonical period promotion suffices for the actual domino comparison. No finite unrolling,
phase match, or projection-entry identity is supplied to this theorem. -/
theorem domino_comparison_of_canonical_promotion (promote : CanonicalDominoPromotion) :
    DominoComparisonStep := by
  intro χ θ p hχ hθ hp hp' hS ha hne
  have hp2 := (chart_numerics hp.symm hχ).2.1
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  obtain ⟨hD, hC, r, P, Q, hP, hQ, S, S', T, T', hcanonical⟩ :=
    canonical_strips_of_domino_mismatch hχ hθ hp hp' hS ha hne
  obtain ⟨g, hdiv, hg, hgp, hper, hper', hperT, hperT'⟩ :=
    promote χ θ k hχ hθ hp hp' hS ha hne r P Q hP hQ S S' T T' hcanonical
  obtain ⟨⟨⟨hu, hu', hv, hv'⟩, hL, hL', hR, hR'⟩, _, _, _, _, hS, hS', hT, hT'⟩ := hcanonical
  have hF := hχ.2.2.2.isConnectedSkew_compose hχ.1
  have hH := hθ.2.2.2.isConnectedSkew_compose hθ.1
  exact ⟨g, hdiv, hg, hgp,
    cyclic_parent_pitch hF hχ ⟨0, translate_zero.symm⟩ hp hD hg hgp hdiv hP S S' hS hS'
      hL hL' hu hu' hper hper',
    cyclic_parent_pitch hH hθ ⟨0, translate_zero.symm⟩ hp' hC hg hgp hdiv hQ T T' hT hT'
      hR hR' hv hv' hperT hperT'⟩

/-- The paired weight of two actual cyclic readings, in their restored signal normalization. -/
noncomputable def cyclicReadingWeight {k : ℕ}
    (S T : AnyStrip LambdaField (k + 1) jtSeries) : LambdaField⟦X⟧ :=
  wOf jtSeries (PowerSeries.C S.a * S.û) (PowerSeries.C T.a * T.û)

private theorem cyclicReadingWeight_unit {k : ℕ} (S T : AnyStrip LambdaField (k + 1) jtSeries) :
    PowerSeries.constantCoeff (cyclicReadingWeight S T) ≠ 0 := by
  apply constantCoeff_wOf (by rw [constantCoeff_jtSeries]; exact one_ne_zero)
  · simpa only [map_mul, PowerSeries.constantCoeff_C] using
      mul_ne_zero (S.a_ne (by omega)) (S.û_const_ne (by omega))
  · simpa only [map_mul, PowerSeries.constantCoeff_C] using
      mul_ne_zero (T.a_ne (by omega)) (T.û_const_ne (by omega))

/-- The comparison whose four bilateral matrices are exactly those used by the finite rank
readouts. No surrogate periodic extension enters the comparison. -/
noncomputable def actualCyclicComparison {k : ℕ}
    (S S' T T' : AnyStrip LambdaField (k + 1) jtSeries) : Comparison LambdaField where
  compensated :=
    ⟨cyclicMatrixStrip (k + 1) (by omega) (cyclicCompensatedMatrix S S'),
      cyclicMatrixStrip (k + 1) (by omega) (cyclicCompensatedMatrix T T'),
      cyclicMatrixStrip (k + 1) (by omega) (cyclicCompensatedMatrix T' T),
      cyclicMatrixStrip (k + 1) (by omega) (cyclicCompensatedMatrix S' S)⟩
  sourceWeight := cyclicReadingWeight S S'
  mateWeight := cyclicReadingWeight T T'
  sourceUnit := cyclicReadingWeight_unit S S'
  mateUnit := cyclicReadingWeight_unit T T'

/-- The signed leading, propagation, and rise inputs that remain after the two paired readings
are compared. -/
structure CyclicSignedData (A : Comparison LambdaField) (p w q d h L : ℕ) : Prop where
  /-- The leading period is nontrivial. -/
  nontrivial : 1 < q
  /-- The leading period divides the ceiling period. -/
  leadingDvd : q ∣ d
  /-- The ceiling period divides the chart pitch. -/
  ceilingDvd : d ∣ p
  /-- The ceiling period is proper. -/
  proper : d < p
  /-- The fitted comparison reaches the required depths for a promotion. -/
  bounded : q < d → (h : ℤ) + d - 1 ≤ L
  /-- The first possible difference begins at the leading depth. -/
  leading : LeadingBound p h A.diff
  /-- The leading difference has the required negative reflection through the fitted range. -/
  reflect : NegativeReflection p w h L A.diff
  /-- Both grid ends have the same phase at the ceiling period. -/
  anchor : (d : ℤ) ∣ (w : ℤ) - h
  /-- Fitted propagation on the actual compensated strips. -/
  propagate : PropagationLaw A p q d h L
  /-- The unique-rise upgrade on the actual projected strips. -/
  rise : A.projected.All (RiseLaw p q d)

/-- The signed data supplemented with the two paired comparison identities. -/
structure CyclicPromotionData (A : Comparison LambdaField) (p w q d h L : ℕ) : Prop where
  /-- The signed leading and placed-comparison data. -/
  signed : CyclicSignedData A p w q d h L
  /-- The two weights agree through the physical horizon. -/
  weights : ∀ n ≤ 2 * p + w, PowerSeries.coeff n A.sourceWeight =
    PowerSeries.coeff n A.mateWeight
  /-- The paired compensated sums agree at the depths used by the promotion loop. -/
  paired : SameThrough p (max ((d : ℤ) - 1) ((L : ℤ) - h))
    (A.compensated.sourcePlus + A.compensated.sourceTurn)
    (A.compensated.matePlus + A.compensated.mateTurn)

/-- Period promotion on the explicit comparison supplies precisely the four periods consumed
by the rank tests. -/
theorem actual_cyclic_period_of_promotion_data {k w q d h L : ℕ}
    (S S' T T' : AnyStrip LambdaField (k + 1) jtSeries)
    (data : CyclicPromotionData (actualCyclicComparison S S' T T') (k + 1) w q d h L) :
    ∃ g, g ∣ k + 1 ∧ 1 < g ∧ g < k + 1 ∧
      CyclicPrivatePeriod g S S' ∧ CyclicPrivatePeriod g S' S ∧
      CyclicPrivatePeriod g T T' ∧ CyclicPrivatePeriod g T' T := by
  let b := data.signed
  obtain ⟨g, hqg, hgd, hf, hh, hh', hf'⟩ := common_promoted_period
    (actualCyclicComparison S S' T T') (by omega) b.leadingDvd b.ceilingDvd b.bounded
    data.weights data.paired b.leading b.reflect b.anchor b.propagate b.rise
  have hd0 := Nat.pos_of_dvd_of_pos b.ceilingDvd (by omega : 0 < k + 1)
  have hg0 := Nat.pos_of_dvd_of_pos hgd hd0
  have hqg' := Nat.le_of_dvd hg0 hqg
  have hgd' := Nat.le_of_dvd hd0 hgd
  exact ⟨g, hgd.trans b.ceilingDvd, b.nontrivial.trans_le hqg',
    hgd'.trans_lt b.proper, hf, hf', hh, hh'⟩

/-- The domino comparison reduces to the signed propagation and unique-rise inputs on the
actual four cyclic strips, together with their leading data. -/
theorem domino_comparison_of_cyclic_data
    (produce : ∀ (χ θ : Chart) (k : ℕ), χ.IsProperLegal → θ.IsProperLegal →
      χ.period = k + 1 → θ.period = k + 1 → cellSchur χ.parent = cellSchur θ.parent →
      χ.D.card = 2 → ¬ SameInnerUpToTurn χ.ω.E θ.ω.E →
      ∀ (r : ℕ) (P Q : Profile (r + 1)),
        cellProfile χ.parent = ⟨r + 1, P⟩ → cellProfile θ.parent = ⟨r + 1, Q⟩ →
        ∀ S S' T T' : AnyStrip LambdaField (k + 1) jtSeries,
          CanonicalStrips χ.parent θ.parent P Q S S' T T' →
          ∃ q d h L, CyclicPromotionData (actualCyclicComparison S S' T T') (k + 1)
            χ.ω.width q d h L) :
    DominoComparisonStep := by
  apply domino_comparison_of_canonical_promotion
  intro χ θ k hχ hθ hp hp' hS ha hne r P Q hP hQ S S' T T' hcanonical
  obtain ⟨q, d, h, L, data⟩ :=
    produce χ θ k hχ hθ hp hp' hS ha hne r P Q hP hQ S S' T T' hcanonical
  exact actual_cyclic_period_of_promotion_data S S' T T' data

end SkewRestorationTensor
