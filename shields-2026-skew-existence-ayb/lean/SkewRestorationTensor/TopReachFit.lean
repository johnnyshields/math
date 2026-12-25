/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/TopReachFit.lean (cited tensor)
import SkewRestorationTensor.CanonicalPropagationMeasurements

/-!
# The initial midpoint step in `lem:propagation`

The signed horizon already covers the differentiated costs at the greatest midpoint reach.
The fitted period at this reach does not use the bound needed to descend farther.
-/

namespace SkewRestorationTensor
namespace CanonicalPropagationMeasurements

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  ShiftContraction LeadingAverages PropagationJoin
open scoped PowerSeries

private theorem top_signed_bounds {p w h b q d x : ℕ} [NeZero p]
    (hqd : q ∣ d) (hdp : d ∣ p) (hdx : d ∣ x) (hdp' : d < p)
    (hx : 0 < x) (hℓ : h + x < p) (hb : b < q)
    (ends : h + x ≤ w ∨ 2 * x + h + d ≤ p + w) :
    let I := signedPulseEnd q h x
    let L := signedHorizon p w h b q x
    I < p ∧ I + L = p + w + 1 + h + b ∧ h + x ≤ L ∧
      L ≤ p + w + 1 + h ∧ L ≤ p + w + 1 + b := by
  let I := signedPulseEnd q h x
  let L := signedHorizon p w h b q x
  have hd := Nat.pos_of_dvd_of_pos hdp (NeZero.pos p)
  have hqd' := Nat.le_of_dvd hd hqd
  have hqx := Nat.le_of_dvd hx (dvd_trans hqd hdx)
  have hqGap := Nat.le_of_dvd (show 0 < p - q by omega)
    (Nat.dvd_sub (dvd_trans hqd hdp) (dvd_refl q))
  have hI : I < p := max_lt (by omega) hℓ
  have hlo : h + x ≤ I := le_max_right ..
  have hhi : 2 * q - 1 ≤ I := le_max_left ..
  have hsum : I + L = p + w + 1 + h + b := by
    change I + (p + w + 1 + h + b - I) = _
    omega
  refine ⟨hI, hsum, ?_, by omega, by omega⟩
  rcases ends with head | privateEnd
  · omega
  · have hmax : h + x + I ≤ p + w + 1 + h + b := by
      change h + x + max (2 * q - 1) (h + x) ≤ _
      rw [max_def]
      split <;> omega
    omega

/-- The physical signed pulses supply direct regularity through `signedHorizon`. At ordered
cost zero this is enough for the actual differentiated midpoint readout and gives the fitted
period on every nonsimultaneous phase. If the greatest reach exceeds both `w` and `h + x`,
negative-row padding forces every nonzero midpoint coefficient there onto both grid ends. -/
theorem PulseReadouts.midpoint_top_fit {N p q w h b U x : ℕ} [NeZero p] [NeZero q]
    {W : LambdaField⟦X⟧} {C C' E E' : Block LambdaField N}
    (obs : PulseReadouts W C C' E E') (hqp : q ∣ p) (hN : N = 2 * p + w) (hw : w < p)
    (hh : h < p) (hU : U < p) (hx : 0 < x) (hxp : x < p)
    (hC : StripRules C p w) (hC' : StripRules C' p w)
    (hE : StripRules E p w) (hE' : StripRules E' p w)
    (turnC : turn C = C') (turnE : turn E = E') :
    let Z := C - E
    let B := C - E'
    let S := (2 : LambdaField)⁻¹ • (C + C')
    let d := residualDivisor hqp (costList Z p h) (h : ZMod p)
    ReachBound Z p h → ReachBound B p b → ReachBound S p U →
    PitchPeriod (reach B p b) q →
    (∀ m, PitchPeriod (reach B p b) m → q ∣ m) →
    (¬ PitchPeriod (reach Z p h) q) →
    (∃ j, reach B p b j ≠ 0) →
    remainder hqp (costList Z p h) 0 ((h : ZMod p) + x) ≠ 0 →
    (∀ n, 0 < n → n < p →
      remainder hqp (costList Z p h) 0 ((h : ZMod p) + n) ≠ 0 → x ≤ n) →
    (∀ j, OffGrid (reduction hqp) (h : ZMod p) (U : ZMod p) j →
      reach S p U (j + d) = reach S p U j) ∧
    (max w (h + x) < U → ∀ j, reach S p U j ≠ 0 →
      reduction hqp j = reduction hqp (h : ZMod p) ∧
        reduction hqp j = reduction hqp (U : ZMod p)) := by
  dsimp only
  intro leadZ leadB leadS period least notPeriodic nonzero active minimum
  let Z := C - E
  let B := C - E'
  let S := (2 : LambdaField)⁻¹ • (C + C')
  let d := residualDivisor hqp (costList Z p h) (h : ZMod p)
  let I := signedPulses p q h x
  let J := orderedPulses p h x
  let L := signedHorizon p w h b q x
  let _ : IsFormallyReal LambdaField := complete_letter_field_formally_real
  have rulesZ := hC.sub hE
  have rulesB := hC.sub hE'
  have rulesS := hC.smul_add hC' ((2 : LambdaField)⁻¹)
  obtain ⟨signZ, signB⟩ := paired_differences_sign turnC turnE obs.pairedSum
  have signS : AntidiagonalSign S 1 := by
    dsimp [S]
    rw [← turnC]
    exact paired_sum_sign C _
  have mixed (i j : ℕ) (hi : i < p) (hj : j < p) : MixedAt Z B i j :=
    obs.mixedAt (by omega) (by omega)
  have costZero (A : Block LambdaField N) (a : ℕ) :
      costList A p a 0 = reach A p a := by
    funext j
    simp only [costList, Nat.cast_zero, sub_zero]
  have period₀ : PitchPeriod (costList B p b 0) q := by
    simpa only [costZero] using period
  have least₀ : ∀ m, PitchPeriod (costList B p b 0) m → q ∣ m := by
    simpa only [costZero] using least
  have notPeriodic₀ : ¬ PitchPeriod (costList Z p h 0) q := by
    simpa only [costZero] using notPeriodic
  have hb := leading_partner_reach_lt hqp B period₀ (by simpa only [costZero] using nonzero)
  have hbp := hb.trans_le (Nat.le_of_dvd (NeZero.pos p) hqp)
  have leading : CostZeroCyclic (costList Z p h 0) (costList B p b 0) ((w : ZMod p) + h + b) := by
    simpa only [costZero] using
      cost_zero_cyclic_of_mixedAt rulesZ rulesB hN hw hh hbp leadZ leadB signZ signB mixed
  obtain ⟨hqd, hdp, hdx, hdp', hℓ, ends⟩ := leading_active_ends hqp hN hh hbp rulesZ rulesB
    signZ signB leading period₀ least₀ notPeriodic₀ hx hxp active minimum
  have leadingReflection {A : Block LambdaField N} {a : ℕ} (ha : a < p)
      (rules : StripRules A p w) (sign : AntidiagonalSign A (-1)) (j : ZMod p) :
      costList A p a 0 ((w : ZMod p) + a - j) = -costList A p a 0 j := by
    simpa only [costList, Nat.cast_zero, sub_zero, Int.cast_natCast, neg_one_mul] using
      reach_reflection rules hN sign (t := (a : ℤ)) (by omega) (by omega) j
  have anchor : reduction hqp (w : ZMod p) = reduction hqp (h : ZMod p) :=
    leading_anchor_cast hqp _ _ _ _ _ period₀ least₀ (leadingReflection hbp rulesB signB)
      (leadingReflection hh rulesZ signZ) leading notPeriodic₀
  obtain ⟨hI, hsum, hℓL, hLh, hLb⟩ := top_signed_bounds hqd hdp hdx hdp' hx hℓ hb ends
  have fits {a : ℕ} (ha : a < p) (hLa : L ≤ p + w + 1 + a) (u : ℕ) (hu : u ≤ L) :
      ReachFits p w ((a : ℤ) - u) := ⟨by omega, by omega⟩
  have both (i : ℕ) (hi : i ≤ h + x) : (i : ZMod p) ∈ I ∩ J := by
    have hv := ZMod.val_natCast_of_lt (hi.trans_lt hℓ)
    exact ⟨show (i : ZMod p).val ≤ signedPulseEnd q h x from
      hv.symm ▸ hi.trans (le_max_right ..),
      show (i : ZMod p).val ≤ h + x from hv.symm ▸ hi⟩
  have fitted (n : ℕ) (hn : n < p.gcd x) : (h : ZMod p) + n ∈ I ∩ J := by
    have hxg := Nat.le_of_dvd hx (Nat.gcd_dvd_right p x)
    rw [← Nat.cast_add]
    exact both _ (by omega)
  have pulseX : (h : ZMod p) + x ∈ I ∩ J := by
    rw [← Nat.cast_add]
    exact both _ le_rfl
  have signedPulses_fit (i : ℕ) (hi : i < 2 * q) : (i : ZMod p) ∈ I := by
    have hle : i ≤ signedPulseEnd q h x :=
      (show i ≤ 2 * q - 1 by omega).trans (le_max_left ..)
    change (i : ZMod p).val ≤ signedPulseEnd q h x
    rwa [ZMod.val_natCast_of_lt (hle.trans_lt hI)]
  have signedOut (i : ZMod p) (hi : i ∈ I) (j : ZMod p) :
      (i.val : ℤ) + j.val - h - b + L ≤ N := by
    change i.val ≤ signedPulseEnd q h x at hi
    have hj := j.val_lt
    change signedPulseEnd q h x + L = p + w + 1 + h + b at hsum
    omega
  have signed := signed_descent_of_mixedAt hqp I rulesZ rulesB hN hw leadZ leadB signZ signB
    (fits hh hLh) (fits hbp hLb) period₀ least₀ notPeriodic₀ active signedPulses_fit
    (fun n hn ↦ (fitted n hn).1) pulseX.1 signedOut mixed
    (fun i _ j ↦ mixed i.val j.val i.val_lt j.val_lt)
  have topOut (i : ZMod p) (hi : i ∈ J) (j : ZMod p) :
      (i.val : ℤ) + j.val - h - U + (0 : ℕ) ≤ N := by
    change i.val ≤ h + x at hi
    have hj := j.val_lt
    omega
  have topEntry (i : ZMod p) (hi : i ∈ J) : (i.val : ℤ) + (0 : ℕ) - U ≤ L := by
    change i.val ≤ h + x at hi
    omega
  have topFits (u : ℕ) (hu : u ≤ 0) : ReachFits p w ((U : ℤ) - u) := ⟨by omega, by omega⟩
  have top := (ordered_descent_of_readout hqp J rulesZ rulesS hN hw leadZ leadS signZ signS
    (one_mul 1) (fits hh hLh) topFits topOut topEntry (Nat.zero_le L)
    (fun n hn ↦ (signed n hn).1) anchor active hdx (fun n hn ↦ (fitted n hn).2) pulseX.2
    (obs.midpoint rulesZ hN hw topOut) 0 le_rfl).2
  have topPeriod (j : ZMod p) (off : OffGrid (reduction hqp) (h : ZMod p) (U : ZMod p) j) :
      reach S p U (j + d) = reach S p U j := by
    simpa only [costZero] using top j (by simpa only [Nat.cast_zero, sub_zero] using off)
  refine ⟨topPeriod, ?_⟩
  intro large j nonzeroTop
  let _ : NeZero d := ⟨(Nat.pos_of_dvd_of_pos hdp (NeZero.pos p)).ne'⟩
  have hdU : d ≤ U :=
    (Nat.le_of_dvd hx (show d ∣ x from hdx)).trans
      ((Nat.le_add_left x h).trans ((le_max_right w (h + x)).trans large.le))
  exact greatest_reach_simultaneous hqp hdp hqd hdU S topPeriod nonzeroTop

end CanonicalPropagationMeasurements
end SkewRestorationTensor
