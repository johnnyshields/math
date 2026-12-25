/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/CanonicalPropagation.lean (cited tensor)
import SkewRestorationTensor.PrivateExtrema
import SkewRestorationTensor.TopReachFit

/-!
# Propagation on the oriented canonical comparison

The greatest midpoint reach fits by the top-step period and the two reflected opening
bounds. The two measured descents then give `lem:propagation` on the bilateral strips
of the same comparison.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Domino SkewRestorationClock.Operators
  SkewRestorationClock.Words PowerSeries NeutralContinuation
  ShiftContraction LeadingAverages PrivateLiftIndependence PropagationJoin PeriodPromotion
  CanonicalPropagationMeasurements

private theorem reach_eq_zero_of_val_lt {N p : ℕ} (C : Block LambdaField N)
    {t : ℤ} {j : ZMod p} (hj : (j.val : ℤ) < t) : reach C p t j = 0 := by
  rw [reach, entry, dite_eq_right (by omega)]

/-- Take the greatest nonnegative midpoint reach, or the larger of the two leading
reaches if no midpoint coefficient occurs above that threshold. -/
private theorem midpoint_reach_bound {N p h b : ℕ} [NeZero p] (M : Block LambdaField N)
    (hh : h < p) (hb : b < p) :
    ∃ U : ℕ, h ≤ U ∧ b ≤ U ∧ U < p ∧ ReachBound M p U ∧
      (max h b < U → ∃ j, reach M p U j ≠ 0) := by
  classical
  let P (n : ℕ) := max h b ≤ n ∧ (n = max h b ∨ ∃ j, reach M p n j ≠ 0)
  let U := Nat.findGreatest P (p - 1)
  have hbase : max h b ≤ p - 1 := by omega
  have hUP : P U := Nat.findGreatest_spec hbase ⟨le_rfl, Or.inl rfl⟩
  have hUp : U ≤ p - 1 := Nat.findGreatest_le _
  refine ⟨U, (le_max_left ..).trans hUP.1, (le_max_right ..).trans hUP.1, by omega, ?_,
    fun hl ↦ hUP.2.resolve_left (ne_of_gt hl)⟩
  intro t ht j
  by_cases hp : t < (p : ℤ)
  · by_contra hz
    let n := t.toNat
    have hn : (n : ℤ) = t := Int.toNat_of_nonneg (by omega)
    have hgreater : U < n := by omega
    have hnp : n ≤ p - 1 := by omega
    exact (Nat.findGreatest_is_greatest (P := P) hgreater hnp)
      ⟨hUP.1.trans hgreater.le, Or.inr ⟨j, by rwa [hn]⟩⟩
  · exact reach_eq_zero_of_val_lt M (by have := j.val_lt; omega)

/-- The given orientation and least active leading shift determine the exact ceiling divisor
and signed cost horizon. On the actual cyclic comparison, both the propagation law and the
numerical bounds for period promotion follow from the canonical chart-pair data. -/
theorem canonical_propagation_of_leading {B H : Diagram} {χ θ : Chart} {k r q h b x : ℕ}
    [NeZero q] (hB : IsConnectedSkew B) (hH : IsConnectedSkew H) (hEq : cellSchur B = cellSchur H)
    (hχ : χ.IsProperLegal) (hθ : θ.IsProperLegal) (hch : χ.IsChartOf B) (hch' : θ.IsChartOf H)
    (hp : χ.period = k + 1) (hp' : θ.period = k + 1) (hD : span χ.D = 2) (hC : span θ.D = 2)
    {P Q : Profile (r + 1)} (hP : cellProfile B = ⟨r + 1, P⟩) (hQ : cellProfile H = ⟨r + 1, Q⟩)
    (S S' T T' : AnyStrip LambdaField (k + 1) jtSeries)
    (hcanonical : CanonicalStrips B H P Q S S' T T') (hqp : q ∣ k + 1)
    (hh : h < k + 1) (hx : 0 < x) (hxp : x < k + 1) :
    let p := k + 1
    letI : NeZero p := ⟨by omega⟩
    let w := χ.ω.width
    let N := twoCopySpan p w
    let C := unrollPhaseMatrix N (by omega : 0 < p) (cyclicCompensatedMatrix S S')
    let E := unrollPhaseMatrix N (by omega : 0 < p) (cyclicCompensatedMatrix T T')
    let E' := unrollPhaseMatrix N (by omega : 0 < p) (cyclicCompensatedMatrix T' T)
    let Z := C - E
    let Y := C - E'
    let d := residualDivisor hqp (costList Z p h) (h : ZMod p)
    let L := signedHorizon p w h b q x
    ReachBound Z p h → ReachBound Y p b →
    PitchPeriod (reach Y p b) q → (∀ m, PitchPeriod (reach Y p b) m → q ∣ m) →
    (¬ PitchPeriod (reach Z p h) q) → (∃ j, reach Y p b j ≠ 0) →
    reduction hqp (w : ZMod p) = reduction hqp (h : ZMod p) →
    remainder hqp (costList Z p h) 0 ((h : ZMod p) + x) ≠ 0 →
    (∀ n, 0 < n → n < p → remainder hqp (costList Z p h) 0 ((h : ZMod p) + n) ≠ 0 → x ≤ n) →
    q ∣ d ∧ d ∣ p ∧ d < p ∧ (q < d → (h : ℤ) + d - 1 ≤ L) ∧
      max ((d : ℤ) - 1) ((L : ℤ) - h) + p - 1 ≤ N ∧
      PropagationLaw (actualCyclicComparison S S' T T') p q d h L := by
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
  let M := (2 : LambdaField)⁻¹ • (C + C')
  let d := residualDivisor hqp (costList Z p h) (h : ZMod p)
  let L := signedHorizon p w h b q x
  have hN : N = 2 * p + w := rfl
  have hw : w < p := (chart_numerics hp.symm hχ).2.2.2.1
  have hmod : N % p = w := by simp [N, twoCopySpan, Nat.add_mod, Nat.mod_eq_of_lt hw]
  have hspan := span_eq_of_cellSchur_eq hB hH hEq
  have hnF := (chart_numerics_of_isChartOf hp.symm hχ hch).1
  have hnG := (chart_numerics_of_isChartOf hp'.symm hθ hch').1
  rw [hD] at hnF
  rw [hC] at hnG
  have hwidth : θ.ω.width = w := by omega
  obtain ⟨hS, hS', hT, hT', pulses⟩ :=
    canonical_pulseReadouts_of_chart_pair hB hH hEq hχ hθ hch hch' hp hp' hD hC hP hQ
      S S' T T' hcanonical
  dsimp only at pulses
  have obs : PulseReadouts (cyclicReadingWeight S S') C C' E E' := by
    simpa only [Bool.false_eq_true, ite_false, canonicalFiniteReading_compensated_eq_unroll]
      using pulses
  obtain ⟨⟨uS, uS', _, _⟩, LL, LR, RL, RR⟩ := hcanonical.1
  have ts := canonical_finite_compensated_turn hB hχ hch hp hD S S' hS hS' LL LR hmod
  have tm := canonical_finite_compensated_turn hH hθ hch' hp' hC T T'
    (hwidth.symm ▸ hT) (hwidth.symm ▸ hT') RL RR (hwidth.symm ▸ hmod)
  dsimp only at ts tm
  simp only [canonicalFiniteReading_compensated_eq_unroll] at ts tm
  have tC : turn C = C' := ts
  have tE : turn E = E' := tm
  have rulesC : StripRules C p w := by
    simpa only [canonicalFiniteReading_compensated_eq_unroll] using
      canonical_compensated_stripRules S S' hS hS' hmod
  have rulesC' : StripRules C' p w := by
    simpa only [canonicalFiniteReading_compensated_eq_unroll] using
      canonical_compensated_stripRules S' S hS' hS hmod
  have rulesE : StripRules E p w := by
    simpa only [canonicalFiniteReading_compensated_eq_unroll] using
      canonical_compensated_stripRules T T' hT hT' hmod
  have rulesE' : StripRules E' p w := by
    simpa only [canonicalFiniteReading_compensated_eq_unroll] using
      canonical_compensated_stripRules T' T hT' hT hmod
  change ReachBound Z p h → ReachBound Y p b → _
  intro leadZ leadY period least notPeriodic nonzero anchorQ active minimum
  have costZero (W : Block LambdaField N) (a : ℕ) : costList W p a 0 = reach W p a := by
    funext j
    simp only [costList, Nat.cast_zero, sub_zero]
  have period₀ : PitchPeriod (costList Y p b 0) q := by simpa only [costZero] using period
  have least₀ : ∀ m, PitchPeriod (costList Y p b 0) m → q ∣ m := by
    simpa only [costZero] using least
  have notPeriodic₀ : ¬ PitchPeriod (costList Z p h 0) q := by
    simpa only [costZero] using notPeriodic
  have hb := leading_partner_reach_lt hqp Y period₀ (by
    simpa only [costList, Nat.cast_zero, sub_zero] using nonzero)
  have hbp := hb.trans_le (Nat.le_of_dvd (NeZero.pos p) hqp)
  have rulesZ := rulesC.sub rulesE
  have rulesY := rulesC.sub rulesE'
  obtain ⟨signZ, signY⟩ := paired_differences_sign tC tE obs.pairedSum
  have leading : CostZeroCyclic (costList Z p h 0) (costList Y p b 0) ((w : ZMod p) + h + b) := by
    simpa only [costZero] using
      cost_zero_cyclic_of_mixedAt rulesZ rulesY hN hw hh hbp leadZ leadY signZ signY
        (fun i j hi hj ↦ obs.mixedAt (by omega) (by omega))
  obtain ⟨hqd, hdp, hdx, hdproper, hℓ, ends⟩ := leading_active_ends hqp hN hh hbp rulesZ rulesY
    signZ signY leading period₀ least₀ notPeriodic₀ hx hxp active minimum
  change q ∣ d at hqd
  change d ∣ p at hdp
  change d ∣ x at hdx
  change d < p at hdproper
  obtain ⟨U, hhU, hbU, hUp, leadM, topNonzero⟩ := midpoint_reach_bound M hh hbp
  have greatest : U ≤ max w (h + x) ∨ U + 2 * x ≤ p + w := by
    by_cases hu : U ≤ max w (h + x)
    · exact Or.inl hu
    right
    have hlarge := Nat.lt_of_not_ge hu
    have hwU := (le_max_left w (h + x)).trans_lt hlarge
    have hℓU := (le_max_right w (h + x)).trans_lt hlarge
    have qx := dvd_trans hqd hdx
    have hqX := Nat.le_of_dvd hx qx
    have hbU' : b < U := by omega
    have hhU' : h < U := by omega
    have nzM := topNonzero (max_lt hhU' hbU')
    have grid := (obs.midpoint_top_fit hqp hN hw hh hUp hx hxp rulesC rulesC' rulesE rulesE'
      tC tE leadZ leadY leadM period least notPeriodic nonzero active minimum).2 hlarge
    have outputGrid (j : ZMod p) (hj : reach M p U j ≠ 0) : q ∣ j.val - U := by
      have hjU : U ≤ j.val := by
        by_contra! hneg
        exact hj (reach_eq_zero_of_val_lt M (by omega))
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [← reduction_natCast hqp, Nat.cast_sub hjU, ZMod.natCast_zmod_val,
        map_sub, (grid j hj).2, sub_self]
    have sourceBound : ReachBound C p U := by
      intro t ht j
      rw [← midpoint_reach_eq_source obs.pairedSum leadZ leadY (t := t) (by omega) (by omega) j]
      exact leadM t ht j
    have leadingReflect (j : ZMod p) : costList Z p h 0 ((w : ZMod p) + h - j) =
        -costList Z p h 0 j := by
      simpa only [costZero, Int.cast_natCast, neg_one_mul] using
        reach_reflection rulesZ hN signZ (t := (h : ℤ)) (by omega) (by omega) j
    have mean0 : means hqp (costList Z p h) 0 (reduction hqp (h : ZMod p)) = 0 := by
      have he := quotient_means_reflect hqp _ _ leadingReflect (reduction hqp (h : ZMod p))
      rw [map_add, add_sub_cancel_right, anchorQ] at he
      exact CharZero.eq_neg_self_iff.mp he
    have smallZero (n : ℕ) (hn : 0 < n) (hnx : n < x) :
        remainder hqp (costList Z p h) 0 ((h : ZMod p) + n) = 0 := by
      by_contra he
      exact (not_le_of_gt hnx) (minimum n hn (hnx.trans hxp) he)
    have sourceProper : S.U = (properReading (cellProfile B).2).signal := by
      rw [hP]
      exact uS
    have restoredConst (F : AnyStrip LambdaField p jtSeries) :
        constantCoeff (PowerSeries.C F.a * F.û) = constantCoeff F.U := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_C_mul,
        ← F.U_eq (by omega) 0 (by omega), coeff_zero_eq_constantCoeff_apply]
    have hW : constantCoeff (cyclicReadingWeight S S') = 1 := by
      rw [cyclicReadingWeight, wOf, map_mul, map_mul, restoredConst, restoredConst, uS, uS',
        ← unitU_rotate, constantCoeff_jtSeries, Prof.unitU_zero, Prof.unitU_zero, mul_one, mul_one]
    have extreme := canonical_greatest_reach_bound hB hχ hch hp hD S S' hS hS' LL sourceProper
      hW hqp qx hxp hbU' hwU hℓU hUp
    dsimp only at extreme
    simp only [canonicalFiniteReading_compensated_eq_unroll] at extreme
    rw [domino_chart_profile_span hB hχ hch hp hD] at extreme
    exact extreme E E' obs tC tE rulesE sourceBound leadZ leadY mean0 active smallZero nzM
      outputGrid
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hdp (NeZero.pos p)
  have hqProper : q < p := (Nat.le_of_dvd hd hqd).trans_lt hdproper
  obtain ⟨fits, costFit, periodFit⟩ := familyFits_of_extrema (NeZero.pos q) hqProper hqd hdp hdx
    hx hℓ hw hb hhU hbU hUp ends greatest
  change (L : ℤ) - h + p - 1 ≤ N at costFit
  change propagationDepth q d + p - 1 ≤ N at periodFit
  have largeFit : q < d → (h : ℤ) + d - 1 ≤ L := by
    intro hq
    have e := fits.orderedDepth
    have e' := fits.orderedCost
    change (U : ℤ) + propagationDepth q d ≤ (U + orderedDepth q d : ℕ) at e
    change U + orderedDepth q d ≤ L at e'
    rw [propagationDepth, ite_eq_right (ne_of_gt hq)] at e
    omega
  have promoFit : max ((d : ℤ) - 1) ((L : ℤ) - h) + p - 1 ≤ N := by
    have hdp' := Nat.le_of_dvd (NeZero.pos p) hdp
    rw [max_def]
    split <;> omega
  have pN : p ≤ N + 1 := by omega
  obtain ⟨readZ, readY, readM⟩ := actual_cyclic_propagation_reads pN costFit periodFit
    S S' T T' hS hS' hT hT' hmod
  simp only [canonicalFiniteReading_compensated_eq_unroll] at readZ readY readM
  have paired := actual_cyclic_pair_sameThrough pN periodFit S S' T T' hS hS' hT hT' hmod (by
    simpa only [canonicalFiniteReading_compensated_eq_unroll] using obs.pairedSum)
  refine ⟨hqd, hdp, hdproper, largeFit, promoFit, ?_⟩
  exact obs.propagate hqp (signedPulses p q h x) (orderedPulses p h x) A period₀ least₀
    notPeriodic₀ active hxp fits rulesC rulesC' rulesE rulesE' tC tE leadZ leadY leadM
    readZ readY readM paired

end SkewRestorationTensor
