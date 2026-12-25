/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/CanonicalPhysicalStrips.lean (cited tensor)
import SkewRestorationTensor.CanonicalMismatch
import SkewRestorationTensor.CanonicalPropagationMeasurements
import SkewRestorationTensor.CanonicalReflection
import SkewRestorationTensor.LeadingSeparation

/-!
# Actual physical strip rules and leading reaches

The finite compensations inherit the physical cuts and backwards reading from cyclic unrolling.
Nonliteral agreement of the inner cannot occur with either upper comparison empty; each actual
difference therefore has a greatest nonnegative reach in the first period.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Domino SkewRestorationClock.Operators
  SkewRestorationClock.Words PowerSeries NeutralContinuation PeriodPromotion ShiftContraction
  PropagationJoin CanonicalPropagationMeasurements

variable {K : Type*} [Field K]

private theorem entry_unroll_eq_bilateral {N p : ℕ} (hp : 0 < p)
    (A : Matrix (Fin p) (Fin p) K⟦X⟧) {r c : ℤ} (hr : r ≤ N) (hc : 0 ≤ c) (hcN : c ≤ N) :
    entry (unrollPhaseMatrix N hp A) r c = bilateralPhaseEntry p hp A r c := by
  by_cases hr0 : 0 ≤ r
  · let ri : Fin (N + 1) := ⟨r.toNat, by omega⟩
    let ci : Fin (N + 1) := ⟨c.toNat, by omega⟩
    have he := bilateralPhaseEntry_eq_unroll hp A ri ci
    have ee : (ri.val : ℤ) = r := Int.toNat_of_nonneg hr0
    have ef : (ci.val : ℤ) = c := Int.toNat_of_nonneg hc
    rw [ee, ef] at he
    simpa only [entry, dite_eq_left (And.intro hr0 hr), dite_eq_left (And.intro hc hcN), ri, ci]
      using he.symm
  · have hp' : (0 : ℤ) < p := by omega
    have hpos : 0 ≤ c / (p : ℤ) := Int.ediv_nonneg hc hp'.le
    have hn : ¬ c / (p : ℤ) ≤ r / (p : ℤ) := by
      intro h
      have hmul := mul_nonneg hp'.le (hpos.trans h)
      have hm := Int.emod_nonneg r hp'.ne'
      have he := Int.emod_add_mul_ediv r (p : ℤ)
      omega
    rw [entry, dite_eq_right (fun h => hr0 h.1), bilateralPhaseEntry, ite_eq_right hn]

/-- A cyclic matrix with a constant-coefficient head cut gives the two finite strip rules. -/
theorem stripRules_unrollPhaseMatrix {N p w : ℕ} (hp : 0 < p)
    (A : Matrix (Fin p) (Fin p) K⟦X⟧)
    (hcut : ∀ i j : Fin p, i.val ≤ w → w < j.val → coeff 0 (A i j) = 0) :
    StripRules (unrollPhaseMatrix N hp A) p w := by
  refine ⟨?_, ?_⟩
  · intro r c hr hcp hcN
    rw [entry_unroll_eq_bilateral hp A hr (by omega) hcN,
      entry_unroll_eq_bilateral hp A (by omega) (by omega) (by omega)]
    have he := bilateralPhaseEntry_shift hp A r c (-1)
    simp only [neg_mul, one_mul, ← sub_eq_add_neg] at he
    exact he.symm
  · intro r c hr0 hrw hwc hcp
    by_cases hr : r ≤ N
    swap
    · rw [entry, dite_eq_right (by omega)]
    have hc0 : 0 ≤ c := by omega
    by_cases hcN : c ≤ N
    swap
    · rw [entry, dite_eq_left ⟨hr0, hr⟩, dite_eq_right (by omega)]
    have hrp : r < p := by omega
    rw [entry_unroll_eq_bilateral hp A hr hc0 hcN, bilateralPhaseEntry,
      Int.ediv_eq_zero_of_lt hr0 hrp, Int.ediv_eq_zero_of_lt hc0 hcp, ite_eq_left le_rfl,
      sub_self, Int.toNat_zero]
    apply hcut
    · change (r % (p : ℤ)).toNat ≤ w
      rw [Int.emod_eq_of_lt hr0 hrp]
      omega
    · change w < (c % (p : ℤ)).toNat
      rw [Int.emod_eq_of_lt hc0 hcp]
      omega

/-- The actual canonical finite compensation has both strip rules via its cyclic cut. -/
theorem canonical_compensated_stripRules {N k w : ℕ}
    (S T : AnyStrip LambdaField (k + 1) jtSeries) (hS : HeadData w S) (hT : HeadData w T)
    (hmod : N % (k + 1) = w) :
    StripRules ((canonicalFiniteReading S hS hmod).compensated (canonicalFiniteReading T hT hmod))
      (k + 1) w := by
  rw [canonicalFiniteReading_compensated_eq_unroll]
  apply stripRules_unrollPhaseMatrix
  unfold cyclicCompensatedMatrix
  intro i j hi hj
  have hL (a b : Fin (k + 1)) (ha : a.val ≤ N % (k + 1)) (hb : N % (k + 1) < b.val) :
      coeff 0 (S.L a b) = 0 := by
    rw [hmod] at ha hb
    exact canonical_cyclic_inverse_head_cut S hS ha hb
  apply phaseMatrix_mul_constant_cut
  · exact phaseMatrix_mul_constant_cut _ _ (phaseMat_constant_cut _) hL
  · exact phaseMat_constant_cut _
  · rwa [hmod]
  · rwa [hmod]

private theorem leading_reach_of_nonzero {N p : ℕ} [NeZero p] (Z : Block K N)
    (h : ∃ v : ℤ, v ≤ 0 ∧ ∃ i : ZMod p, reach Z p (-v) i ≠ 0) :
    ∃ t : ℕ, t < p ∧ ReachBound Z p t ∧ (∃ i : ZMod p, reach Z p t i ≠ 0) ∧
      ∀ i : ZMod p, i.val < t → reach Z p t i = 0 := by
  classical
  obtain ⟨v, hv, i, hi⟩ := h
  have hp := NeZero.pos p
  have hz (t : ℤ) (j : ZMod p) (hj : (j.val : ℤ) < t) : reach Z p t j = 0 := by
    unfold reach entry
    rw [dite_eq_right (by omega)]
  have hi' : (i.val : ℤ) ≥ -v := by by_contra! h; exact hi (hz _ _ h)
  have hip := i.val_lt
  have he : ∃ a : ℕ, a < p ∧ ∃ j : ZMod p, reach Z p ((p : ℤ) - 1 - a) j ≠ 0 := by
    refine ⟨((p : ℤ) - 1 + v).toNat, by omega, i, ?_⟩
    rwa [show (p : ℤ) - 1 - (((p : ℤ) - 1 + v).toNat : ℤ) = -v by omega]
  let a := Nat.find he
  obtain ⟨ha, j, hj⟩ := Nat.find_spec he
  let t := p - 1 - a
  have ht : (t : ℤ) = (p : ℤ) - 1 - a := by dsimp [t]; omega
  refine ⟨t, by omega, ?_, ⟨j, by rwa [ht]⟩, fun i hi => hz _ _ (by omega)⟩
  intro s hs i
  by_cases hsp : (p : ℤ) ≤ s
  · exact hz _ _ (by have := i.val_lt; omega)
  · by_contra hn
    let a' := ((p : ℤ) - 1 - s).toNat
    have ha' : a' < a := by dsimp [a']; omega
    have hh : (p : ℤ) - 1 - a' = s := by dsimp [a']; omega
    exact not_lt_of_ge (Nat.find_min' he ⟨(ha'.trans ha), i, hh.symm ▸ hn⟩) ha'

/-- The genuine finite difference has a leading nonnegative reach when its upper comparison is
nonempty. Its leading list vanishes before the reach, from physical row padding alone. -/
theorem canonical_leading_reach {N k w : ℕ} (span : k + 1 ≤ N + 1)
    (S S' T T' : AnyStrip LambdaField (k + 1) jtSeries)
    (hS : HeadData w S) (hS' : HeadData w S') (hT : HeadData w T) (hT' : HeadData w T')
    (hmod : N % (k + 1) = w)
    (hne : ¬ SameThrough (k + 1) 0
      (cyclicMatrixStrip (k + 1) (by omega) (cyclicCompensatedMatrix S S'))
      (cyclicMatrixStrip (k + 1) (by omega) (cyclicCompensatedMatrix T T'))) :
    let Z := (canonicalFiniteReading S hS hmod).compensated (canonicalFiniteReading S' hS' hmod) -
      (canonicalFiniteReading T hT hmod).compensated (canonicalFiniteReading T' hT' hmod)
    ∃ t : ℕ, t < k + 1 ∧ ReachBound Z (k + 1) t ∧
      (∃ i : ZMod (k + 1), reach Z (k + 1) t i ≠ 0) ∧
      ∀ i : ZMod (k + 1), i.val < t → reach Z (k + 1) t i = 0 := by
  let p := k + 1
  let _ : NeZero p := ⟨by omega⟩
  let A := cyclicCompensatedMatrix S S'
  let B := cyclicCompensatedMatrix T T'
  let Z := unrollPhaseMatrix N (by omega : 0 < p) A - unrollPhaseMatrix N (by omega : 0 < p) B
  have hRead : ReadsThrough p 0 (cyclicMatrixStrip p (by omega) A -
      cyclicMatrixStrip p (by omega) B) Z :=
    (readsThrough_cyclicMatrixStrip (by omega) span A (by omega)).sub
      (readsThrough_cyclicMatrixStrip (by omega) span B (by omega))
  have facts : ∃ v : ℤ, v ≤ 0 ∧ ∃ i : ZMod p, reach Z p (-v) i ≠ 0 := by
    by_contra! hall
    apply hne
    intro v hv y
    have he := hRead v hv y
    rw [hall v hv] at he
    change depthEntry p (cyclicMatrixStrip p (by omega) A) v y =
      depthEntry p (cyclicMatrixStrip p (by omega) B) v y
    by_cases hband : (1 : ℤ) - p ≤ v
    · apply sub_eq_zero.mp
      simpa [depthEntry, hband] using he
    · simp [depthEntry, hband]
  dsimp only
  rw [canonicalFiniteReading_compensated_eq_unroll, canonicalFiniteReading_compensated_eq_unroll]
  exact leading_reach_of_nonzero Z facts

/-- Physical matrices from a nonliteral canonical comparison have the two genuine leading
reaches, actual antidiagonal turns, and every strip rule needed by the measured contractions. -/
theorem canonical_physical_front {B H : Diagram} {χ θ : Chart} {k r : ℕ}
    (hB : IsConnectedSkew B) (hH : IsConnectedSkew H) (hEq : cellSchur B = cellSchur H)
    (hχ : χ.IsProperLegal) (hθ : θ.IsProperLegal) (hch : χ.IsChartOf B) (hch' : θ.IsChartOf H)
    (hp : χ.period = k + 1) (hp' : θ.period = k + 1) (hD : span χ.D = 2) (hC : span θ.D = 2)
    {P Q : Profile (r + 1)} (hP : cellProfile B = ⟨r + 1, P⟩) (hQ : cellProfile H = ⟨r + 1, Q⟩)
    (S S' T T' : AnyStrip LambdaField (k + 1) jtSeries)
    (hcanonical : CanonicalStrips B H P Q S S' T T')
    (hne : ¬ SameInnerUpToTurn χ.ω.E θ.ω.E) :
    let p := k + 1
    let w := χ.ω.width
    let N := twoCopySpan p w
    let C := unrollPhaseMatrix N (by omega : 0 < p) (cyclicCompensatedMatrix S S')
    let C' := unrollPhaseMatrix N (by omega : 0 < p) (cyclicCompensatedMatrix S' S)
    let E := unrollPhaseMatrix N (by omega : 0 < p) (cyclicCompensatedMatrix T T')
    let E' := unrollPhaseMatrix N (by omega : 0 < p) (cyclicCompensatedMatrix T' T)
    let Z := C - E
    let Y := C - E'
    turn C = C' ∧ turn E = E' ∧ C + C' = E + E' ∧
      StripRules C p w ∧ StripRules C' p w ∧ StripRules E p w ∧ StripRules E' p w ∧
      ∃ h b : ℕ, h < p ∧ b < p ∧ ReachBound Z p h ∧ ReachBound Y p b ∧
        (∃ i, reach Z p h i ≠ 0) ∧ (∃ i, reach Y p b i ≠ 0) ∧
        (∀ i : ZMod p, i.val < h → reach Z p h i = 0) ∧
        (∀ i : ZMod p, i.val < b → reach Y p b i = 0) := by
  let p := k + 1
  let w := χ.ω.width
  let N := twoCopySpan p w
  have hw : w < p := (chart_numerics hp.symm hχ).2.2.2.1
  have hmod : N % p = w := by simp [N, twoCopySpan, Nat.add_mod, Nat.mod_eq_of_lt hw]
  have hspan := span_eq_of_cellSchur_eq hB hH hEq
  have hnF := (chart_numerics_of_isChartOf hp.symm hχ hch).1
  have hnG := (chart_numerics_of_isChartOf hp'.symm hθ hch').1
  rw [hD] at hnF
  rw [hC] at hnG
  have hwidth : θ.ω.width = w := by omega
  obtain ⟨noSame, noTurnSame⟩ := canonical_mismatch_nonempty_upper hB hH hEq hχ hθ hch hch'
    hp hp' hD hC hP hQ S S' T T' hcanonical hne
  obtain ⟨hS, hS', hT, hT', _, hsum⟩ :=
    canonical_paired_readouts_of_chart_pair hB hH hEq hχ hθ hch hch' hp hp' hD hC hP hQ
      S S' T T' hcanonical
  obtain ⟨_, LL, LR, RL, RR⟩ := hcanonical.1
  have hF := canonical_finite_compensated_turn hB hχ hch hp hD S S' hS hS' LL LR hmod
  have hG := canonical_finite_compensated_turn hH hθ hch' hp' hC T T'
    (hwidth.symm ▸ hT) (hwidth.symm ▸ hT') RL RR (hwidth.symm ▸ hmod)
  have hN : p ≤ N + 1 := by dsimp [N, twoCopySpan]; omega
  obtain ⟨h, hh, hz, hz0, hzz⟩ :=
    canonical_leading_reach hN S S' T T' hS hS' hT hT' hmod noSame
  obtain ⟨b, hb, hy, hy0, hyy⟩ :=
    canonical_leading_reach hN S S' T' T hS hS' hT' hT hmod noTurnSame
  have sC := canonical_compensated_stripRules S S' hS hS' hmod
  have sC' := canonical_compensated_stripRules S' S hS' hS hmod
  have sE := canonical_compensated_stripRules T T' hT hT' hmod
  have sE' := canonical_compensated_stripRules T' T hT' hT hmod
  dsimp only at hF hG hsum hz hz0 hzz hy hy0 hyy
  simp only [canonicalFiniteReading_compensated_eq_unroll] at hF hG hsum hz hz0 hzz hy hy0 hyy
  simp only [canonicalFiniteReading_compensated_eq_unroll] at sC sC' sE sE'
  exact ⟨hF, hG, hsum, sC, sC', sE, sE', h, b, hh, hb, hz, hy, hz0, hy0, hzz, hyy⟩

/-- The fitted cost-zero mixed measurement and the two actual reflection signs supply the
leading period and residual, in one of the two orientations of the mate. -/
theorem exceptional_leading_of_mixedAt {N p w h b : ℕ} [NeZero p] [CharZero K]
    {Z Y : Block K N} (hZ : StripRules Z p w) (hY : StripRules Y p w)
    (hN : N = 2 * p + w) (hw : w < p) (hh : h < p) (hb : b < p)
    (leadZ : ReachBound Z p h) (leadY : ReachBound Y p b)
    (signZ : AntidiagonalSign Z (-1)) (signY : AntidiagonalSign Y (-1))
    (hz : ∃ i, reach Z p h i ≠ 0) (hy : ∃ i, reach Y p b i ≠ 0)
    (zeroZ : ∀ i : ZMod p, i.val < h → reach Z p h i = 0)
    (zeroY : ∀ i : ZMod p, i.val < b → reach Y p b i = 0)
    (mixed : ∀ i j, i < p → j < p → MixedAt Z Y i j) :
    let Θ := fun i => reach Z p h i
    let β := fun i => reach Y p b i
    ExceptionalLeadingData Θ β w h ∨ ExceptionalLeadingData β Θ w b := by
  let Θ := fun i => reach Z p h i
  let β := fun i => reach Y p b i
  have hΘ (i : ZMod p) : Θ ((w : ZMod p) + h - i) = -Θ i := by
    simpa only [Θ, Int.cast_natCast, neg_one_mul] using
      reach_reflection hZ hN signZ (t := h) (by omega) (by omega) i
  have hβ (i : ZMod p) : β ((w : ZMod p) + b - i) = -β i := by
    simpa only [β, Int.cast_natCast, neg_one_mul] using
      reach_reflection hY hN signY (t := b) (by omega) (by omega) i
  have he := cost_zero_cyclic_of_mixedAt hZ hY hN hw hh hb leadZ leadY signZ signY mixed
  have leading : CyclicSigns.LeadingEquation Θ β h b := by
    intro i j
    have e := he i j
    change Θ i * (β j + β ((w : ZMod p) + h + b - i - j)) +
      Θ j * (β ((w : ZMod p) + h + b - i - j) + β i) +
      Θ ((w : ZMod p) + h + b - i - j) * (β i + β j) = 0 at e
    have rΘ : (w : ZMod p) + h + b - i - j = (w : ZMod p) + h - (i + j - b) := by abel
    have rβ : (w : ZMod p) + h + b - i - j = (w : ZMod p) + b - (i + j - h) := by abel
    rw [show Θ ((w : ZMod p) + h + b - i - j) = -Θ (i + j - b) by rw [rΘ, hΘ],
      show β ((w : ZMod p) + h + b - i - j) = -β (i + j - h) by rw [rβ, hβ]] at e
    linear_combination e
  exact cyclic_exceptional_leading_data leading hΘ hβ hz hy
    (fun j hj => zeroZ j (by rwa [ZMod.val_natCast_of_lt (hj.trans hh)]))
    (fun j hj => zeroY j (by rwa [ZMod.val_natCast_of_lt (hj.trans hb)]))

/-- The actual canonical comparison with distinct literal inners gives the oriented leading
period and exceptional residual. No numerical fit beyond that of cost zero is needed. -/
theorem canonical_exceptional_leading {B H : Diagram} {χ θ : Chart} {k r : ℕ}
    (hB : IsConnectedSkew B) (hH : IsConnectedSkew H) (hEq : cellSchur B = cellSchur H)
    (hχ : χ.IsProperLegal) (hθ : θ.IsProperLegal) (hch : χ.IsChartOf B) (hch' : θ.IsChartOf H)
    (hp : χ.period = k + 1) (hp' : θ.period = k + 1) (hD : span χ.D = 2) (hC : span θ.D = 2)
    {P Q : Profile (r + 1)} (hP : cellProfile B = ⟨r + 1, P⟩) (hQ : cellProfile H = ⟨r + 1, Q⟩)
    (S S' T T' : AnyStrip LambdaField (k + 1) jtSeries)
    (hcanonical : CanonicalStrips B H P Q S S' T T')
    (hne : ¬ SameInnerUpToTurn χ.ω.E θ.ω.E) :
    let p := k + 1
    let w := χ.ω.width
    let N := twoCopySpan p w
    letI : NeZero p := ⟨by omega⟩
    let C := unrollPhaseMatrix N (by omega : 0 < p) (cyclicCompensatedMatrix S S')
    let E := unrollPhaseMatrix N (by omega : 0 < p) (cyclicCompensatedMatrix T T')
    let E' := unrollPhaseMatrix N (by omega : 0 < p) (cyclicCompensatedMatrix T' T)
    let Z := C - E
    let Y := C - E'
    ∃ h b : ℕ, h < p ∧ b < p ∧ ReachBound Z p h ∧ ReachBound Y p b ∧
      (ExceptionalLeadingData (reach Z p h) (reach Y p b) w h ∨
        ExceptionalLeadingData (reach Y p b) (reach Z p h) w b) := by
  let p := k + 1
  let w := χ.ω.width
  let N := twoCopySpan p w
  let _ : NeZero p := ⟨by omega⟩
  have hw : w < p := (chart_numerics hp.symm hχ).2.2.2.1
  obtain ⟨hS, hS', hT, hT', obs⟩ :=
    canonical_pulseReadouts_of_chart_pair hB hH hEq hχ hθ hch hch' hp hp' hD hC hP hQ
      S S' T T' hcanonical
  dsimp only at obs
  simp only [canonicalFiniteReading_compensated_eq_unroll] at obs
  obtain ⟨turnC, turnE, sum, sC, _, sE, sE', h, b, hh, hb, hz, hy, nz, ny, zz, zy⟩ :=
    canonical_physical_front hB hH hEq hχ hθ hch hch' hp hp' hD hC hP hQ S S' T T' hcanonical hne
  obtain ⟨signZ, signY⟩ := paired_differences_sign turnC turnE sum
  have hN : N = 2 * p + w := rfl
  have hj (i : ℕ) (hi : i < p) : i ≤ N := by omega
  exact ⟨h, b, hh, hb, hz, hy,
    exceptional_leading_of_mixedAt (sC.sub sE) (sC.sub sE') hN hw hh hb hz hy
      signZ signY nz ny zz zy
      (fun i j hi hj' => obs.mixedAt (hj i hi) (hj j hj'))⟩

/-- Turning the mate swaps precisely its two canonical strips, with both inverse witnesses
and both head descriptions retained. -/
theorem canonicalStrips_turn_mate {B H : Diagram} {k r : ℕ}
    {P Q : Profile (r + 1)} (S S' T T' : AnyStrip LambdaField (k + 1) jtSeries)
    (hcanonical : CanonicalStrips B H P Q S S' T T') :
    CanonicalStrips B (rotate H) P Q.rotate S S' T' T := by
  obtain ⟨⟨⟨uS, uS', uT, uT'⟩, LL, LR, RL, RR⟩, kS, kS', kT, kT', hS, hS', hT, hT'⟩ :=
    hcanonical
  have hm := operator_span_rotate Q
  have hu : T.U = unitU (Prof.span Q.rotate)
      (antiT (Prof.properPaddedInverse Q.rotate)) jtSeries := by
    rw [uT]
    have h := unitU_antiT_cast hm jtSeries (Prof.properPaddedInverse Q.rotate)
    rw [proper_padded_inverse_rotate] at h
    have hi : antiT (antiT (Prof.properPaddedInverse Q)) = Prof.properPaddedInverse Q := by
      ext i j
      simp only [antiT_apply, Fin.rev_rev]
    rwa [hi] at h
  exact ⟨⟨⟨uS, uS', uT'.trans (unitU_rotate Q).symm, hu⟩, LL, LR, RR,
    by rw [rotate_rotate]; exact RL⟩, kS, kS', kT', by rw [rotate_rotate]; exact kT,
    hS, hS', by rw [hm]; exact hT', by rw [hm]; exact hT⟩

/-- If two inners differ up to both allowed readings, turning the mate cannot make them agree. -/
theorem not_sameInnerUpToTurn_turn_mate {E K : Diagram} (h : ¬ SameInnerUpToTurn E K) :
    ¬ SameInnerUpToTurn E (rotate K) := by
  rintro ⟨t, ht | ht⟩
  · have he := congrArg rotate ht
    rw [rotate_rotate, rotate_translate_eq] at he
    exact h ⟨-t, Or.inr he⟩
  · have he := congrArg rotate ht
    rw [rotate_rotate, rotate_translate_eq, rotate_rotate] at he
    exact h ⟨-t, Or.inl he⟩

end SkewRestorationTensor
