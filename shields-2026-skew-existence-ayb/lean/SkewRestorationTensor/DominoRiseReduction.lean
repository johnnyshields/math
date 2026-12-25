/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/DominoRiseReduction.lean (cited tensor)
import SkewRestorationTensor.CanonicalPropagation
import SkewRestorationTensor.DivisorHeadline
import SkewRestorationTensor.RestorationExit

/-!
# The placed-rise input to the domino comparison

The leading orientation, finite response measurements, and propagation reach are proved on the
same canonical strips as the divisor rank test. In the remaining period promotion the only
extra input is the all-depth upgrade at a least admissible period (`lem:rise`).
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Domino SkewRestorationClock.Operators
  SkewRestorationClock.Words PowerSeries NeutralContinuation ShiftContraction PeriodPromotion
  PropagationJoin CanonicalPropagationMeasurements

/-- The unique-rise upgrade on the projected strips of an oriented canonical comparison.
The only periods assumed here are those in `LeastAdmissible` in the individual `RiseLaw`. -/
def CanonicalRiseUpgrade : Prop :=
  ∀ (B H : Diagram) (χ θ : Chart) (k r : ℕ) (P Q : Profile (r + 1))
    (S S' T T' : AnyStrip LambdaField (k + 1) jtSeries),
    IsConnectedSkew B → IsConnectedSkew H → χ.IsProperLegal → θ.IsProperLegal →
    χ.IsChartOf B → θ.IsChartOf H → χ.period = k + 1 → θ.period = k + 1 →
    span χ.D = 2 → span θ.D = 2 →
    cellProfile B = ⟨r + 1, P⟩ → cellProfile H = ⟨r + 1, Q⟩ →
    CanonicalStrips B H P Q S S' T T' →
    ∀ q d, 1 < q → q ∣ d → q < d → d ∣ k + 1 → d < k + 1 →
      (actualCyclicComparison S S' T T').projected.All (RiseLaw (k + 1) q d)

private theorem period_promotion_of_oriented_leading {B H : Diagram} {χ θ : Chart} {k r h b : ℕ}
    (hB : IsConnectedSkew B) (hH : IsConnectedSkew H) (hEq : cellSchur B = cellSchur H)
    (hχ : χ.IsProperLegal) (hθ : θ.IsProperLegal) (hch : χ.IsChartOf B) (hch' : θ.IsChartOf H)
    (hp : χ.period = k + 1) (hp' : θ.period = k + 1) (hD : span χ.D = 2) (hC : span θ.D = 2)
    {P Q : Profile (r + 1)} (hP : cellProfile B = ⟨r + 1, P⟩) (hQ : cellProfile H = ⟨r + 1, Q⟩)
    (S S' T T' : AnyStrip LambdaField (k + 1) jtSeries)
    (hcanonical : CanonicalStrips B H P Q S S' T T') (rise : CanonicalRiseUpgrade)
    (hh : h < k + 1) :
    let p := k + 1
    letI : NeZero p := ⟨by omega⟩
    let w := χ.ω.width
    let N := twoCopySpan p w
    let C := unrollPhaseMatrix N (by omega : 0 < p) (cyclicCompensatedMatrix S S')
    let E := unrollPhaseMatrix N (by omega : 0 < p) (cyclicCompensatedMatrix T T')
    let E' := unrollPhaseMatrix N (by omega : 0 < p) (cyclicCompensatedMatrix T' T)
    let Z := C - E
    let Y := C - E'
    ReachBound Z p h → ReachBound Y p b → ExceptionalLeadingData (reach Z p h) (reach Y p b) w h →
    ∃ g, g ∣ p ∧ 1 < g ∧ g < p ∧
      CyclicPrivatePeriod g S S' ∧ CyclicPrivatePeriod g S' S ∧
      CyclicPrivatePeriod g T T' ∧ CyclicPrivatePeriod g T' T := by
  let p := k + 1
  let _ : NeZero p := ⟨by omega⟩
  let w := χ.ω.width
  let N := twoCopySpan p w
  let A := actualCyclicComparison S S' T T'
  let C := unrollPhaseMatrix N (by omega : 0 < p) (cyclicCompensatedMatrix S S')
  let C' := unrollPhaseMatrix N (by omega : 0 < p) (cyclicCompensatedMatrix S' S)
  let E := unrollPhaseMatrix N (by omega : 0 < p) (cyclicCompensatedMatrix T T')
  let E' := unrollPhaseMatrix N (by omega : 0 < p) (cyclicCompensatedMatrix T' T)
  let Z := C - E
  let Y := C - E'
  dsimp only
  intro boundZ boundY data
  obtain ⟨q, hqp, hq, hqp', period, least, diffPeriod, anchorQ, _, _⟩ := data
  let _ : NeZero q := ⟨by omega⟩
  have notPeriodic : ¬ PitchPeriod (costList Z p h 0) q := by
    intro per
    apply diffPeriod
    intro j
    simpa only [costList, Nat.cast_zero, sub_zero] using per j
  obtain ⟨x, hx, hxp, active, leastActive⟩ := least_active_shift hqp (costList Z p h) h notPeriodic
  let d := residualDivisor hqp (costList Z p h) (h : ZMod p)
  let L := signedHorizon p w h b q x
  have partnerNZ : ∃ j, reach Y p b j ≠ 0 := by
    by_contra! he
    have per : PitchPeriod (reach Y p b) 1 := fun j => (he _).trans (he _).symm
    have h := Nat.le_of_dvd Nat.one_pos (least 1 per)
    omega
  obtain ⟨hqd, hdp, hdp', bounded, fit, propagation⟩ :=
    canonical_propagation_of_leading hB hH hEq hχ hθ hch hch' hp hp' hD hC hP hQ S S' T T'
      hcanonical hqp hh hx hxp boundZ boundY period least diffPeriod partnerNZ anchorQ active
      leastActive
  have hw : w < p := (chart_numerics hp.symm hχ).2.2.2.1
  have hmod : N % p = w := by simp [N, twoCopySpan, Nat.add_mod, Nat.mod_eq_of_lt hw]
  have hN : N = 2 * p + w := rfl
  have hN' : p ≤ N + 1 := by omega
  have pairs := canonical_paired_readouts_of_chart_pair hB hH hEq hχ hθ hch hch' hp hp' hD hC
    hP hQ S S' T T' hcanonical
  obtain ⟨hS, hS', hT, hT', _, finite⟩ := pairs
  have leading : LeadingBound p h A.diff := by
    apply canonical_leadingBound_of_physical hN' S S' T T' hS hS' hT hT' hmod
    simpa only [canonicalFiniteReading_compensated_eq_unroll] using boundZ
  have range : (L : ℤ) - h ≤ p + w + 1 := by
    have hm := le_max_right ((d : ℤ) - 1) ((L : ℤ) - h)
    change max ((d : ℤ) - 1) ((L : ℤ) - h) + p - 1 ≤ N at fit
    omega
  have reflect : NegativeReflection p w h L A.diff :=
    canonical_negativeReflection hB hH hEq hχ hθ hch hch' hp hp' hD hC hP hQ
      S S' T T' hcanonical range
  have hr (j : ZMod p) : (costList Z p h 0) ((w : ZMod p) + h - j) = -costList Z p h 0 j := by
    have hread := actual_cyclic_propagation_reads hN' (E := 0) (D := 0) (by omega) (by omega)
      S S' T T' hS hS' hT hT' hmod
    let y := (j.val : ℤ) - h
    have e := reflect 0 (Nat.zero_le L) y
    simp only [Nat.cast_zero, add_zero, zero_sub] at e
    change depthEntry p A.diff (-(h : ℤ)) ((w : ℤ) - h - y) =
      -depthEntry p A.diff (-(h : ℤ)) y at e
    have r1 := hread.1 (-(h : ℤ)) (by omega) ((w : ℤ) - h - y)
    have r2 := hread.1 (-(h : ℤ)) (by omega) y
    have e1 : (Int.cast ((w : ℤ) - h - y - -(h : ℤ)) : ZMod p) = (w : ZMod p) + h - j := by
      have he : (w : ℤ) - h - y - -(h : ℤ) = (w : ℤ) + h - j.val := by dsimp [y]; ring
      rw [he, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_natCast,
        Int.cast_natCast, ZMod.natCast_zmod_val]
    have e2 : (Int.cast (y - -(h : ℤ)) : ZMod p) = j := by
      have he : y - -(h : ℤ) = j.val := by dsimp [y]; ring
      rw [he, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [r1, r2, e1, e2, neg_neg] at e
    simpa only [costList, Nat.cast_zero, sub_zero, canonicalFiniteReading_compensated_eq_unroll]
      using e
  have anchor : (d : ℤ) ∣ (w : ℤ) - h := residualDivisor_anchor hqp hr active
  have weights := canonical_weights_eq_of_chart_pair hB hH hEq hχ hθ hch hch' hp hp' hD hC
    hP hQ S S' T T' hcanonical
  have paired := canonical_bilateral_pair_sameThrough hB hH hEq hχ hθ hch hch' hp hp' hD hC
    hP hQ S S' T T' hcanonical fit
  have hrise : A.projected.All (RiseLaw p q d) := by
    by_cases hlt : q < d
    · exact rise B H χ θ k r P Q S S' T T' hB hH hχ hθ hch hch' hp hp' hD hC
        hP hQ hcanonical q d hq hqd hlt hdp hdp'
    · have hd : 0 < d := Nat.pos_of_dvd_of_pos hdp (by omega)
      have hq' := Nat.le_of_dvd hd hqd
      have law (V : Strip LambdaField) : RiseLaw p q d V := by
        intro g c hqg hgd hc
        have hg : 0 < g := by
          have hcd := hc.admissible.2.1
          have hgc := hc.admissible.1
          exact Nat.pos_of_dvd_of_pos (hgc.trans hcd) hd
        exact (not_lt_of_ge (le_trans (by omega : d ≤ q) (Nat.le_of_dvd hg hqg)) hgd).elim
      exact ⟨law _, law _, law _, law _⟩
  exact actual_cyclic_period_of_promotion_data S S' T T'
    ⟨⟨hq, hqd, hdp, hdp', bounded, leading, reflect, anchor, propagation, hrise⟩,
      weights, paired⟩

/-- The chosen orientation supplies every premise of period promotion other than the
unique-rise upgrade. Consequently that upgrade alone suffices for the actual domino comparison. -/
theorem domino_comparison_of_rise (rise : CanonicalRiseUpgrade) : DominoComparisonStep := by
  apply domino_comparison_of_canonical_promotion
  intro χ θ k hχ hθ hp hp' hEq ha hne r P Q hP hQ S S' T T' hcanonical
  have hB := hχ.2.2.2.isConnectedSkew_compose hχ.1
  have hH := hθ.2.2.2.isConnectedSkew_compose hθ.1
  have hch : χ.IsChartOf χ.parent := ⟨0, translate_zero.symm⟩
  have hch' : θ.IsChartOf θ.parent := ⟨0, translate_zero.symm⟩
  have hD : span χ.D = 2 := by
    have h₁ := SkewGluing.two_le_span_of_two_le_card hχ.1 hχ.2.1
    have h₂ : span χ.D ≤ χ.D.card := Finset.card_image_le
    omega
  have hsp := span_eq_of_cellSchur_eq hB hH hEq
  have hC : span θ.D = 2 :=
    (chart_numerics hp'.symm hθ).2.2.2.2.2.1.trans
      ((congrArg (· / (k + 1)) hsp.symm).trans
        ((chart_numerics hp.symm hχ).2.2.2.2.2.1.symm.trans hD))
  obtain ⟨h, b, hh, hb, boundZ, boundY, leading | leading⟩ :=
    canonical_exceptional_leading hB hH hEq hχ hθ hch hch' hp hp' hD hC hP hQ
      S S' T T' hcanonical hne
  · exact period_promotion_of_oriented_leading hB hH hEq hχ hθ hch hch' hp hp' hD hC hP hQ
      S S' T T' hcanonical rise hh boundZ boundY leading
  · have hHr := isConnectedSkew_rotate hH
    have hEqR : cellSchur χ.parent = cellSchur (rotate θ.parent) := by rwa [cellSchur_rotate]
    have hQR : cellProfile (rotate θ.parent) = ⟨r + 1, Q.rotate⟩ := by
      have e := cellProfile_rotate (show IsConnectedSkew θ.parent from hH)
      rwa [hQ] at e
    have hCR : span θ.rotate.D = 2 := by change span (rotate θ.D) = 2; rwa [span_rotate]
    obtain ⟨g, hg, h₁, h₂, hF, hF', hG', hG⟩ :=
      period_promotion_of_oriented_leading hB hHr hEqR hχ hθ.rotate hch
        (TwoRoots.chart_rotate hθ hch') hp (chart_turn_period hp') hD hCR hP hQR S S' T' T
        (canonicalStrips_turn_mate S S' T T' hcanonical) rise hb boundY boundZ leading
    exact ⟨g, hg, h₁, h₂, hF, hF', hG, hG'⟩

/-- The only remaining comparison input to the common-divisor theorem is the actual rise upgrade
on the canonical two-copy strips. -/
theorem normal_common_divisor_alternative_of_rise (rise : CanonicalRiseUpgrade)
    {B H E K : NormalDiagram} {p : ℕ} (hB : NormalChart B p E) (hH : NormalChart H p K)
    (hs : cellSchur B.val = cellSchur H.val) :
    cellSchur E.val = cellSchur K.val ∧
      (K ≠ E → K ≠ normalTurn E →
        ∃ g T, g ∣ p ∧ 1 < g ∧ g < p ∧ DivisorFree NormalChart T g ∧
          ∀ X ∈ [B, H, E, K], NormalChart X g T ∨ NormalChart X g (normalTurn T)) :=
  normal_common_divisor_alternative_of_domino (domino_comparison_of_rise rise) hB hH hs

/-- For the prescribed fiber, the two remaining geometric inputs are the rise upgrade on the
canonical strips and the two-slot bound on the specified Schur mates. -/
theorem fiber_class_eq_of_divisor_free_and_rise {χ : Chart} {p : ℕ}
    (hχ : χ.IsProperLegal) (hp : χ.period = p)
    (free : ∀ g, g ∣ p → 1 < g → g < p → ¬ HasProperPitch χ.ω.E g)
    (variation : ∀ H, connectedClass (cellSchur χ.parent) H →
      (diagramVariesSet H p).card ≤ 2) (rise : CanonicalRiseUpgrade) :
    {H | connectedClass (cellSchur χ.parent) H} = fiberClass cellSchur χ.ω (cellSchur χ.D) := by
  apply fiber_class_eq_of_divisor_free_and_domino hχ hp free _ (domino_comparison_of_rise rise)
  intro H hH
  obtain ⟨_, ψ, hψ, hψH, hψp, _⟩ :=
    restore_of_at_most_two_slots hχ hp ⟨0, translate_zero.symm⟩ hH.1 hH.2 (variation H hH)
  exact ⟨ψ, hψ, hψH, hψp⟩

end SkewRestorationTensor
