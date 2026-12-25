/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/CanonicalPropagationMeasurements.lean (cited tensor)
import SkewRestorationTensor.CompensatedHall
import SkewRestorationTensor.FieldReality
import SkewRestorationTensor.PropagationJoin
import SkewRestorationTensor.ProperSquare

/-!
# Canonical observations for the two propagation descents

The physical Hall pulse gives the paired and unturned coefficients in `lem:paired-shifts`.
The matrix multiplication and polynomial response read the same finite convolution.
-/

namespace SkewRestorationTensor
namespace CanonicalPropagationMeasurements

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Ribbon SkewRestorationClock.Words NeutralContinuation
  ShiftContraction PropagationJoin PeriodPromotion Finset
open scoped Matrix PowerSeries Polynomial

variable {K : Type*} [Field K] {N : ℕ}

private theorem entry_fin (C : Block K N) (i j : Fin (N + 1)) : entry C i.val j.val = C i j := by
  have hi : (i.val : ℤ) ≤ N := by have := i.isLt; omega
  have hj : (j.val : ℤ) ≤ N := by have := j.isLt; omega
  simp only [entry, Int.natCast_nonneg, hi, hj, and_self, dite_true, Int.toNat_natCast]

private noncomputable def polyVec (f : Polynomial K) : Fin (N + 1) → K :=
  coeffVec N (f : K⟦X⟧)

private theorem polyVec_action (C : Block K N) (f : Polynomial K) :
    polyVec (action C f) = C *ᵥ polyVec f := by
  funext r
  simp only [polyVec, coeffVec, Polynomial.coeff_coe]
  rw [← coeffAt_nat, coeffAt_action, Matrix.mulVec, dotProduct,
    ← Fin.sum_univ_eq_sum_range (fun i ↦ entry C r.val i * f.coeff i) (N + 1)]
  apply Finset.sum_congr rfl
  intro i _
  rw [entry_fin, coeffVec_apply, Polynomial.coeff_coe]

private theorem polyVec_mul (f g : Polynomial K) :
    polyVec (N := N) (f * g) = mulMat N (ofVec N (polyVec f)) *ᵥ polyVec g := by
  have h : Through N (ofVec N (polyVec f)) (f : K⟦X⟧) :=
    fun i hi ↦ coeff_ofVec_of_lt _ (Nat.lt_succ_of_le hi)
  rw [mulMat_congr h]
  unfold polyVec
  rw [Polynomial.coe_mul, mulMat_mulVec]

private theorem polyVec_add (f g : Polynomial K) :
    polyVec (N := N) (f + g) = polyVec f + polyVec g := by
  ext r
  exact Polynomial.coeff_add ..

private theorem polyVec_sub (f g : Polynomial K) :
    polyVec (N := N) (f - g) = polyVec f - polyVec g := by
  ext r
  exact Polynomial.coeff_sub ..

private theorem polyVec_monomial (i : Fin (N + 1)) :
    polyVec ((Polynomial.X : Polynomial K) ^ i.val) =
      (Pi.single i 1 : Fin (N + 1) → K) := by
  unfold polyVec
  rw [Polynomial.coe_pow, Polynomial.coe_X, coeffVec_X_pow]

private theorem response_vec (C C' : Block K N) (i j : Fin (N + 1)) :
    polyVec (compensatedResponse (action C) (action C')
      (Polynomial.X ^ i.val) (Polynomial.X ^ j.val)) =
      hallPulseMatrix C C' (PowerSeries.X ^ i.val) *ᵥ Pi.single j 1 := by
  let f : Polynomial K := Polynomial.X ^ i.val
  let g : Polynomial K := Polynomial.X ^ j.val
  have hp : polyVec f = coeffVec N (PowerSeries.X ^ i.val) := by
    dsimp only [polyVec, f]; rw [Polynomial.coe_pow, Polynomial.coe_X]
  have hg : polyVec g = Pi.single j 1 := polyVec_monomial j
  change polyVec (compensatedResponse (action C) (action C') f g) = _
  rw [compensatedResponse, polyVec_sub, polyVec_add, polyVec_mul, polyVec_action,
    polyVec_action C (g * action C' f), polyVec_action C (f * action C g)]
  rw [mul_comm g (action C' f), polyVec_mul (action C' f) g, polyVec_mul f (action C g),
    polyVec_action C' f, polyVec_action C g, hp, hg]
  rw [show mulMat N (ofVec N (coeffVec N (PowerSeries.X ^ i.val : K⟦X⟧))) =
      mulMat N (PowerSeries.X ^ i.val) by
    apply mulMat_congr
    intro a ha
    exact coeff_ofVec_of_lt _ (Nat.lt_succ_of_le ha)]
  simp only [hallPulseMatrix, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

/-- Within the physical output horizon, the Hall matrix and the polynomial response
have the same coefficient, including the padded negative-output case. -/
theorem hallPulse_entry (C C' : Block K N) {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N)
    {r : ℤ} (hr : r ≤ N) :
    entry (hallPulseMatrix C C' (PowerSeries.X ^ i)) r j =
      coeffAt (compensatedResponse (action C) (action C')
        (Polynomial.X ^ i) (Polynomial.X ^ j)) r := by
  by_cases hr₀ : 0 ≤ r
  · let ir : Fin (N + 1) := ⟨r.toNat, by omega⟩
    let ic : Fin (N + 1) := ⟨j, by omega⟩
    let ip : Fin (N + 1) := ⟨i, by omega⟩
    have h := congrFun (response_vec C C' ip ic) ir
    rw [Matrix.mulVec_single_one] at h
    simp only [polyVec, coeffVec, Polynomial.coeff_coe, Matrix.col] at h
    change (compensatedResponse (action C) (action C')
      (Polynomial.X ^ i) (Polynomial.X ^ j)).coeff r.toNat =
        hallPulseMatrix C C' (PowerSeries.X ^ i) ir ic at h
    rw [show r = (ir.val : ℤ) from (Int.toNat_of_nonneg hr₀).symm,
      show (j : ℤ) = (ic.val : ℤ) from rfl, entry_fin, coeffAt_nat]
    exact h.symm
  · simp [entry, coeffAt, hr₀]

private theorem entry_add (C E : Block K N) (r c : ℤ) :
    entry (C + E) r c = entry C r c + entry E r c := by
  by_cases hr : 0 ≤ r ∧ r ≤ N <;> by_cases hc : 0 ≤ c ∧ c ≤ N <;> simp [entry, hr, hc]

private theorem entry_sub (C E : Block K N) (r c : ℤ) :
    entry (C - E) r c = entry C r c - entry E r c := by
  by_cases hr : 0 ≤ r ∧ r ≤ N <;> by_cases hc : 0 ≤ c ∧ c ≤ N <;> simp [entry, hr, hc]

private theorem entry_motion (D : Derivation ℤ K K) (a : K) (C : Block K N) (r c : ℤ) :
    entry (matD D C + a • C) r c = D (entry C r c) + a * entry C r c := by
  by_cases hr : 0 ≤ r ∧ r ≤ N <;> by_cases hc : 0 ≤ c ∧ c ≤ N <;>
    simp [entry, hr, hc, matD_apply, smul_eq_mul]

/-- The constant term removed from the weight-divided monomial pulse. -/
noncomputable def pulseConstant (W : LambdaField⟦X⟧) (i : ℕ) : LambdaField :=
  PowerSeries.constantCoeff (PowerSeries.X ^ i * W⁻¹)

/-- The actual degree-truncated Hall derivation for the weight-divided monomial. -/
noncomputable def pulseDerivation (N : ℕ) (W : LambdaField⟦X⟧) (i : ℕ) :
    DerOn LambdaField :=
  properDirection (N + 1) (PowerSeries.X ^ i * W⁻¹ - PowerSeries.C (pulseConstant W i))

/-- The common scalar read from the summed compensated pulse column. -/
noncomputable def pulseScalar (W : LambdaField⟦X⟧) (P : Block LambdaField N) (i : ℕ) :
    LambdaField :=
  (P *ᵥ coeffVec N (PowerSeries.X ^ i)) 0 - pulseConstant W i

/-- The physical readouts produced by the four compensated Hall equations. The direction
and scalar are their actual values, not additional data. -/
structure PulseReadouts (W : LambdaField⟦X⟧) (C C' E E' : Block LambdaField N) : Prop where
  pairedSum : C + C' = E + E'
  pairedResponse : ∀ i ≤ N, ∀ j ≤ N, ∀ r ≤ N,
    (compensatedResponse (action C) (action C') (Polynomial.X ^ i) (Polynomial.X ^ j) +
      compensatedResponse (action C') (action C) (Polynomial.X ^ i) (Polynomial.X ^ j)).coeff r =
    (compensatedResponse (action E) (action E') (Polynomial.X ^ i) (Polynomial.X ^ j) +
      compensatedResponse (action E') (action E) (Polynomial.X ^ i) (Polynomial.X ^ j)).coeff r
  unturnedResponse : ∀ i ≤ N, ∀ j ≤ N, ∀ r : ℤ, r ≤ N →
    coeffAt (responseDifference (action C) (action C') (action E) (action E') i j) r =
    pulseDerivation N W i (entry (C - E) r j) + pulseScalar W (C + C') i * entry (C - E) r j

private theorem weight_comm (F G : Reading N jtSeries) : F.weight G = G.weight F := by
  unfold Reading.weight wOf
  rw [mul_comm F.signal G.signal]

/-- Paired coefficient equality and the unturned motion equation follow from the common
weight and paired operator, using the same Hall direction even at pulse zero. -/
theorem pulseReadouts_of_readings
    (F F' G G' : Reading N jtSeries)
    (uF : PowerSeries.constantCoeff F.signal = 1)
    (uF' : PowerSeries.constantCoeff F'.signal = 1)
    (uG : PowerSeries.constantCoeff G.signal = 1)
    (uG' : PowerSeries.constantCoeff G'.signal = 1)
    (zF : ∀ i : Fin (N + 1), i ≠ 0 → F.projection i 0 = 0)
    (zF' : ∀ i : Fin (N + 1), i ≠ 0 → F'.projection i 0 = 0)
    (zG : ∀ i : Fin (N + 1), i ≠ 0 → G.projection i 0 = 0)
    (zG' : ∀ i : Fin (N + 1), i ≠ 0 → G'.projection i 0 = 0)
    (commonW : Through N (F.weight F') (G.weight G'))
    (commonP : F.compensated F' + F'.compensated F = G.compensated G' + G'.compensated G) :
    PulseReadouts (F.weight F') (F.compensated F') (F'.compensated F)
      (G.compensated G') (G'.compensated G) := by
  let W := F.weight F'
  let C := F.compensated F'
  let C' := F'.compensated F
  let E := G.compensated G'
  let E' := G'.compensated G
  have hH : PowerSeries.constantCoeff jtSeries ≠ 0 := by
    rw [constantCoeff_jtSeries]
    exact one_ne_zero
  have hW : PowerSeries.constantCoeff W ≠ 0 := constantCoeff_wOf hH F.mask.unit_ne F'.mask.unit_ne
  have hW' : PowerSeries.constantCoeff (G.weight G') ≠ 0 :=
    constantCoeff_wOf hH G.mask.unit_ne G'.mask.unit_ne
  have inv : Through N W⁻¹ (G.weight G')⁻¹ :=
    fun _ hn ↦ SkewRestorationClock.Domino.coeff_inv_congr hW hW' commonW hn
  have motions (i : ℕ) :
      let x : LambdaField⟦X⟧ := PowerSeries.X ^ i
      let D := pulseDerivation N W i
      let a := pulseScalar W (C + C') i
      matD D C + a • C = hallPulseMatrix C C' x ∧
      matD D C' + a • C' = hallPulseMatrix C' C x ∧
      matD D E + a • E = hallPulseMatrix E E' x ∧
      matD D E' + a • E' = hallPulseMatrix E' E x := by
    let x : LambdaField⟦X⟧ := PowerSeries.X ^ i
    let f := x * W⁻¹ - PowerSeries.C (pulseConstant W i)
    let D := pulseDerivation N W i
    have h₀ : PowerSeries.coeff 0 f = 0 := by
      simp only [f, x, map_sub, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.constantCoeff_C, pulseConstant, sub_self]
    have hall : Through N (serD D jtSeries) (jtSeries * f) := fun n hn ↦
      properDirection_isVariation (N + 1) h₀ n (Nat.lt_succ_of_le hn)
    have pulse : Through N (f + PowerSeries.C (pulseConstant W i)) (x * W⁻¹) :=
      Through.of_eq (sub_add_cancel ..)
    have pulse' := pulse.trans ((Through.refl x).mul inv)
    have pulseF := Reading.compensated_pulse D F F' x f _ hH uF uF' zF zF' hall pulse
    have pulseF' := Reading.compensated_pulse D F' F x f _ hH uF' uF zF' zF hall
      (by rw [weight_comm F' F]; exact pulse)
    have pulseG := Reading.compensated_pulse D G G' x f _ hH uG uG' zG zG' hall pulse'
    have pulseG' := Reading.compensated_pulse D G' G x f _ hH uG' uG zG' zG hall
      (by rw [weight_comm G' G]; exact pulse')
    dsimp only at pulseF pulseF' pulseG pulseG'
    change C + C' = E + E' at commonP
    refine ⟨pulseF, ?_, ?_, ?_⟩
    · simpa only [pulseScalar, W, C, C', x, add_comm (F.compensated F') (F'.compensated F)]
        using pulseF'
    · rw [pulseScalar, commonP]
      exact pulseG
    · rw [pulseScalar, commonP, add_comm E E']
      exact pulseG'
  have paired (i : ℕ) :
      hallPulseMatrix C C' (PowerSeries.X ^ i) + hallPulseMatrix C' C (PowerSeries.X ^ i) =
      hallPulseMatrix E E' (PowerSeries.X ^ i) + hallPulseMatrix E' E (PowerSeries.X ^ i) := by
    obtain ⟨c, c', e, e'⟩ := motions i
    rw [← c, ← c', ← e, ← e']
    let D := pulseDerivation N W i
    let a := pulseScalar W (C + C') i
    calc
      _ = matD D (C + C') + a • (C + C') := by rw [matD_add, smul_add]; abel
      _ = matD D (E + E') + a • (E + E') := by rw [commonP]
      _ = _ := by rw [matD_add, smul_add]; abel
  refine ⟨commonP, ?_, ?_⟩
  · intro i hi j hj r hr
    simp only [Polynomial.coeff_add]
    rw [← coeffAt_nat, ← coeffAt_nat, ← coeffAt_nat, ← coeffAt_nat,
      ← hallPulse_entry C C' hi hj (by omega), ← hallPulse_entry C' C hi hj (by omega),
      ← hallPulse_entry E E' hi hj (by omega), ← hallPulse_entry E' E hi hj (by omega),
      ← entry_add, ← entry_add, paired i]
  · intro i hi j hj r hr
    obtain ⟨hc, _, he, _⟩ := motions i
    unfold responseDifference
    rw [coeffAt_sub, ← hallPulse_entry C C' hi hj hr, ← hallPulse_entry E E' hi hj hr,
      ← hc, ← he, entry_motion, entry_motion, entry_sub, map_sub]
    ring

/-- The signed measurements on the physical direct and crossed differences. -/
theorem PulseReadouts.mixedAt {W : LambdaField⟦X⟧} {C C' E E' : Block LambdaField N}
    (obs : PulseReadouts W C C' E E') {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    MixedAt (C - E) (C - E') i j :=
  mixedAt_of_paired_matrix_response obs.pairedSum i j (obs.pairedResponse i hi j hj)

/-- The positive ordered measurement for the physical midpoint of the paired matrices. -/
theorem PulseReadouts.midpoint {W : LambdaField⟦X⟧} {C C' E E' : Block LambdaField N}
    (obs : PulseReadouts W C C' E E') {p w h U M : ℕ} [NeZero p] {I : Set (ZMod p)}
    (rules : StripRules (C - E) p w) (hN : N = 2 * p + w) (hw : w < p)
    (fit : ∀ i ∈ I, ∀ j : ZMod p, (i.val : ℤ) + j.val - h - U + M ≤ N) :
    OrderedReadout (C - E) ((2 : LambdaField)⁻¹ • (C + C')) p h U M 1 I
      (fun i ↦ (pulseDerivation N W i).toAddMonoidHom) (pulseScalar W (C + C')) := by
  let S : Block LambdaField N := (2 : LambdaField)⁻¹ • (C + C')
  have hS : S + S = C + C' := by
    calc
      S + S = ((2 : LambdaField)⁻¹ + 2⁻¹) • (C + C') := by rw [add_smul]
      _ = C + C' := by
        rw [show (2 : LambdaField)⁻¹ + 2⁻¹ = 1 by
          rw [← two_mul, mul_inv_cancel₀ two_ne_zero], one_smul]
  have lS : action C + action C' = action S + action S := by rw [← action_add, ← action_add, hS]
  have lE : action E + action E' = action S + action S := by
    rw [← action_add, ← action_add, hS, obs.pairedSum]
  apply orderedReadout_of_motion rules hN hw (action_sub C E).symm lS lE fit
  · intro i hi j r hr
    have hiN : i.val ≤ N := by have := i.val_lt; omega
    have hjN : j.val ≤ N := by have := j.val_lt; omega
    have hp := obs.pairedResponse i.val hiN j.val hjN r hr
    simp only [responseDifference, Polynomial.coeff_add, Polynomial.coeff_sub] at hp ⊢
    linear_combination hp
  · intro i hi j n hn
    have hiN : i.val ≤ N := by have := i.val_lt; omega
    have hjN : j.val ≤ N := by have := j.val_lt; omega
    have hf := fit i hi j
    exact obs.unturnedResponse i.val hiN j.val hjN _ (by omega)

private theorem canonical_unit {k w : ℕ} (A : AnyStrip LambdaField (k + 1) jtSeries)
    (hA : HeadData w A) (hmod : N % (k + 1) = w)
    (unit : PowerSeries.constantCoeff A.U = 1) :
    PowerSeries.constantCoeff (canonicalFiniteReading A hA hmod).signal = 1 := by
  change PowerSeries.constantCoeff (PowerSeries.C A.a * A.û) = 1
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_C_mul,
    ← A.U_eq (by omega) 0 (by omega), PowerSeries.coeff_zero_eq_constantCoeff_apply, unit]

/-- On the actual four canonical readings the only comparison input is equality of the
compensated weights through the physical horizon. The common pair sum is produced from it. -/
theorem canonical_pulseReadouts {B H : Diagram} {k w r : ℕ} (hw : w < k + 1)
    {P Q : Profile (r + 1)}
    (A A' B₁ B₁' : AnyStrip LambdaField (k + 1) jtSeries)
    (actual : ActualStrips B H P Q A A' B₁ B₁')
    (hA : HeadData w A) (hA' : HeadData w A') (hB : HeadData w B₁) (hB' : HeadData w B₁')
    (hmod : twoCopySpan (k + 1) w % (k + 1) = w)
    (hW : Through (twoCopySpan (k + 1) w) (cyclicReadingWeight A A') (cyclicReadingWeight B₁ B₁'))
    (turnMate : Bool := false) :
    let F := canonicalFiniteReading A hA hmod
    let F' := canonicalFiniteReading A' hA' hmod
    let G := canonicalFiniteReading B₁ hB hmod
    let G' := canonicalFiniteReading B₁' hB' hmod
    PulseReadouts (cyclicReadingWeight A A') (F.compensated F') (F'.compensated F)
      (if turnMate then G'.compensated G else G.compensated G')
      (if turnMate then G.compensated G' else G'.compensated G) := by
  let F := canonicalFiniteReading A hA hmod
  let F' := canonicalFiniteReading A' hA' hmod
  let G := canonicalFiniteReading B₁ hB hmod
  let G' := canonicalFiniteReading B₁' hB' hmod
  have paired : F.compensated F' + F'.compensated F = G.compensated G' + G'.compensated G :=
    (common_canonical_finite_pairs hw A A' B₁ B₁' hA hA' hB hB' hmod hW).2
  have weight : Through (twoCopySpan (k + 1) w) (F.weight F') (G.weight G') := hW
  obtain ⟨⟨u, u', v, v'⟩, _⟩ := actual
  have nF : PowerSeries.constantCoeff F.signal = 1 :=
    canonical_unit A hA hmod (by rw [u, Prof.unitU_zero])
  have nF' : PowerSeries.constantCoeff F'.signal = 1 :=
    canonical_unit A' hA' hmod (by rw [u', ← unitU_rotate, Prof.unitU_zero])
  have nG : PowerSeries.constantCoeff G.signal = 1 :=
    canonical_unit B₁ hB hmod (by rw [v, Prof.unitU_zero])
  have nG' : PowerSeries.constantCoeff G'.signal = 1 :=
    canonical_unit B₁' hB' hmod (by rw [v', ← unitU_rotate, Prof.unitU_zero])
  have zF := canonicalFiniteReading_unit_column_zero A hA hmod
  have zF' := canonicalFiniteReading_unit_column_zero A' hA' hmod
  have zG := canonicalFiniteReading_unit_column_zero B₁ hB hmod
  have zG' := canonicalFiniteReading_unit_column_zero B₁' hB' hmod
  cases turnMate
  · exact pulseReadouts_of_readings F F' G G' nF nF' nG nG' zF zF' zG zG' weight paired
  · rw [weight_comm G G'] at weight
    rw [add_comm (G.compensated G') (G'.compensated G)] at paired
    exact pulseReadouts_of_readings F F' G' G nF nF' nG' nG zF zF' zG' zG weight paired

/-- For Schur-equal proper two-copy charts, the physical pulse readouts use the canonical
finite compensations on the source and mate charts. -/
theorem canonical_pulseReadouts_of_chart_pair {B H : Diagram} {χ θ : Chart} {k r : ℕ}
    (hB : IsConnectedSkew B) (hH : IsConnectedSkew H) (hEq : cellSchur B = cellSchur H)
    (hχ : χ.IsProperLegal) (hθ : θ.IsProperLegal) (hch : χ.IsChartOf B) (hch' : θ.IsChartOf H)
    (hp : χ.period = k + 1) (hp' : θ.period = k + 1) (hD : span χ.D = 2) (hC : span θ.D = 2)
    {P Q : Profile (r + 1)} (hP : cellProfile B = ⟨r + 1, P⟩) (hQ : cellProfile H = ⟨r + 1, Q⟩)
    (A A' B₁ B₁' : AnyStrip LambdaField (k + 1) jtSeries)
    (canonical : CanonicalStrips B H P Q A A' B₁ B₁') (turnMate : Bool := false) :
    let w := χ.ω.width
    let hmod : twoCopySpan (k + 1) w % (k + 1) = w := by
      have hw : w < k + 1 := (chart_numerics hp.symm hχ).2.2.2.1
      simp [twoCopySpan, Nat.add_mod, Nat.mod_eq_of_lt hw]
    ∃ (hA : HeadData w A) (hA' : HeadData w A') (hB₁ : HeadData w B₁) (hB₁' : HeadData w B₁'),
      let F := canonicalFiniteReading A hA hmod
      let F' := canonicalFiniteReading A' hA' hmod
      let G := canonicalFiniteReading B₁ hB₁ hmod
      let G' := canonicalFiniteReading B₁' hB₁' hmod
      PulseReadouts (cyclicReadingWeight A A') (F.compensated F') (F'.compensated F)
        (if turnMate then G'.compensated G else G.compensated G')
        (if turnMate then G.compensated G' else G'.compensated G) := by
  dsimp only
  obtain ⟨hA, hA', hB₁, hB₁', _⟩ :=
    canonical_paired_readouts_of_chart_pair hB hH hEq hχ hθ hch hch' hp hp' hD hC hP hQ
      A A' B₁ B₁' canonical
  refine ⟨hA, hA', hB₁, hB₁', canonical_pulseReadouts (chart_numerics hp.symm hχ).2.2.2.1
    A A' B₁ B₁' canonical.1 hA hA' hB₁ hB₁' _ ?_ turnMate⟩
  exact canonical_weights_eq_of_chart_pair hB hH hEq hχ hθ hch hch' hp hp' hD hC hP hQ
    A A' B₁ B₁' canonical

section Fits

/-- The largest pulse in the signed family of `eq:bounds`. -/
def signedPulseEnd (q h x : ℕ) : ℕ := max (2 * q - 1) (h + x)

/-- The largest direct cost in the signed family of `eq:bounds`. -/
def signedHorizon (p w h b q x : ℕ) : ℕ := p + w + 1 + h + b - signedPulseEnd q h x

/-- The depth requested of the ordered family, in natural-number form. -/
def orderedDepth (q d : ℕ) : ℕ := if d = q then 0 else d - 1

/-- The prescribed signed pulses in their physical representatives. -/
def signedPulses (p q h x : ℕ) : Set (ZMod p) := {i | i.val ≤ signedPulseEnd q h x}

/-- Every pulse in this range fits whenever the differentiated cost at `h+x` fits. -/
def orderedPulses (p h x : ℕ) : Set (ZMod p) := {i | i.val ≤ h + x}

private theorem two_mul_le_of_dvd {a b : ℕ} (hab : a ∣ b) (hlt : a < b) : 2 * a ≤ b := by
  obtain ⟨j, rfl⟩ := hab
  have hj : 2 ≤ j := by
    by_contra! hn
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with rfl | rfl <;> simp at hlt
  rw [mul_comm 2 a]
  exact Nat.mul_le_mul_left a hj

/-- The positive representative of an active leading residual is either in the head,
or its distinct reflected representative gives `2*x+h+d ≤ p+w`.
Together with the greatest-reach bound, those inequalities imply every fit of both descents. -/
theorem familyFits_of_extrema {p w h b U q d x : ℕ} [NeZero p]
    (hq : 0 < q) (hqProper : q < p) (hqd : q ∣ d) (hdp : d ∣ p) (hdx : d ∣ x)
    (hx : 0 < x) (hℓ : h + x < p) (hw : w < p) (hb : b < q)
    (hhU : h ≤ U) (hbU : b ≤ U) (hU : U < p)
    (activeEnds : h + x ≤ w ∨ 2 * x + h + d ≤ p + w)
    (greatest : U ≤ max w (h + x) ∨ U + 2 * x ≤ p + w) :
    let L := signedHorizon p w h b q x
    let δ := orderedDepth q d
    let M := U + δ
    FamilyFits p q d (2 * p + w) w h b L U M x (signedPulses p q h x) (orderedPulses p h x) ∧
      (L : ℤ) - h + p - 1 ≤ 2 * p + w ∧ propagationDepth q d + p - 1 ≤ 2 * p + w := by
  let I := signedPulseEnd q h x
  let L := signedHorizon p w h b q x
  let ℓ := h + x
  let δ := orderedDepth q d
  let M := U + δ
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hdp (NeZero.pos p)
  have hdp' := Nat.le_of_dvd (NeZero.pos p) hdp
  have hqd' := Nat.le_of_dvd hd hqd
  have hdx' := Nat.le_of_dvd hx hdx
  have hq2 := two_mul_le_of_dvd (dvd_trans hqd hdp) hqProper
  have hI : I < p := by
    unfold I signedPulseEnd
    exact max_lt (by omega) hℓ
  have hLI : L + I = p + w + 1 + h + b := by unfold L signedHorizon I; omega
  have hIℓ : ℓ ≤ I := le_max_right ..
  have hI₂ : 2 * q - 1 ≤ I := le_max_left ..
  have hIh : h ≤ I := by dsimp [ℓ] at hIℓ; omega
  have hIb : b ≤ I := by omega
  have gap := Nat.le_of_dvd (show 0 < p - x by omega) (Nat.dvd_sub hdp hdx)
  have dδ : (δ : ℤ) = propagationDepth q d := by
    unfold δ orderedDepth propagationDepth
    split <;> omega
  have δd : δ ≤ d := by unfold δ orderedDepth; split <;> omega
  have F : M ≤ L ∧ ℓ + δ ≤ L := by
    by_cases eq : I = ℓ
    · have hL : L = p + w + 1 + b - x := by rw [eq] at hLI; dsimp [ℓ] at hLI; omega
      have boundℓ : ℓ + d + 1 ≤ L := by
        dsimp [ℓ]
        rcases activeEnds with he | he <;> omega
      have boundw : w + d + 1 ≤ L := by omega
      have boundU : U + δ ≤ L := by
        rcases greatest with he | he
        · rw [le_max_iff] at he
          omega
        · omega
      exact ⟨boundU, by omega⟩
    · have hI' : I = 2 * q - 1 := by
        change max (2 * q - 1) ℓ = 2 * q - 1
        apply max_eq_left
        by_contra! hn
        exact eq (max_eq_right hn.le)
      have qx : q ∣ x := dvd_trans hqd hdx
      have xq : x = q := by
        have hlt : x < 2 * q := by rw [hI'] at hIℓ; dsimp [ℓ] at hIℓ; omega
        apply le_antisymm _ (Nat.le_of_dvd hx qx)
        by_contra! hn
        exact (not_le_of_gt hlt) (two_mul_le_of_dvd qx hn)
      have dq : d = q := by omega
      have hδ : δ = 0 := by simp [δ, orderedDepth, dq]
      have wL : w ≤ L := by rw [hI'] at hLI; omega
      have ℓL : ℓ ≤ L := by
        by_cases hp : p = 2 * q
        · dsimp [ℓ]
          rcases activeEnds with he | he <;> omega
        · have hp3 : 3 * q ≤ p := by
            obtain ⟨j, rfl⟩ := dvd_trans hqd hdp
            have hj : 3 ≤ j := by
              by_contra! he
              have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
              rcases hj' with rfl | rfl | rfl <;> simp [Nat.mul_two] at *
              omega
            rw [mul_comm]
            exact Nat.mul_le_mul_left _ hj
          dsimp [ℓ]
          rw [hI'] at hLI
          omega
      refine ⟨?_, by omega⟩
      have uL : U ≤ L := by
        rcases greatest with he | he
        · rw [le_max_iff] at he
          omega
        · rw [hI'] at hLI
          omega
      dsimp [M]
      omega
  have hMh : (I : ℤ) + (p - 1 : ℤ) - h - b + L = 2 * p + w := by omega
  have hIcast (a : ℕ) (ha : a ≤ I) : (a : ZMod p).val = a :=
    ZMod.val_natCast_of_lt (ha.trans_lt hI)
  have hℓcast (a : ℕ) (ha : a ≤ ℓ) : (a : ZMod p).val = a :=
    ZMod.val_natCast_of_lt (ha.trans_lt hℓ)
  have both (a : ℕ) (ha : a ≤ ℓ) :
      (a : ZMod p) ∈ signedPulses p q h x ∩ orderedPulses p h x := by
    exact ⟨show (a : ZMod p).val ≤ I by rw [hIcast a (ha.trans hIℓ)]; exact ha.trans hIℓ,
      show (a : ZMod p).val ≤ ℓ by rwa [hℓcast a ha]⟩
  have hM : (M : ℤ) = U + δ := by dsimp [M]
  have d₀x : p.gcd x ≤ x := Nat.le_of_dvd hx (Nat.gcd_dvd_right ..)
  change FamilyFits p q d (2 * p + w) w h b L U M x _ _ ∧ _ ∧ _
  refine ⟨⟨rfl, hw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, F.1, hhU, hbU, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro u hu
    constructor <;> omega
  · intro u hu
    constructor <;> omega
  · intro u hu
    constructor <;> omega
  · intro i hi j
    change i.val ≤ I at hi
    have hj := j.val_lt
    omega
  · intro i hi j
    change i.val ≤ ℓ at hi
    have hj := j.val_lt
    have he := F.2
    omega
  · intro i hi
    change i.val ≤ ℓ at hi
    have he := F.2
    omega
  · omega
  · intro i hi
    change (i : ZMod p).val ≤ I
    rw [hIcast i (by omega)]
    omega
  · intro n hn
    rw [← Nat.cast_add]
    exact both _ (by dsimp [ℓ]; omega)
  · rw [← Nat.cast_add]
    exact both ℓ le_rfl
  · omega
  · omega

open LeadingAverages in
/-- A nonzero periodic leading partner cannot have its entire first period before the leading
reach, where every row is negative. -/
theorem leading_partner_reach_lt {p q b : ℕ} [NeZero p] [NeZero q]
    (hqp : q ∣ p) (Y : Block K N)
    (period : PitchPeriod (costList Y p b 0) q)
    (nonzero : ∃ j : ZMod p, costList Y p b 0 j ≠ 0) : b < q := by
  obtain ⟨j, hj⟩ := nonzero
  by_contra! hb
  have hqle := Nat.le_of_dvd (NeZero.pos p) hqp
  let t := (reduction hqp j).val
  have ht : t < q := (reduction hqp j).val_lt
  have eq := eq_on_fiber_of_period hqp (costList Y p b 0) (fun y _ ↦ period y)
    (x := j) rfl
  apply hj
  rw [eq]
  change entry Y ((((t : ZMod p).val : ℕ) : ℤ) - ((b : ℤ) - (0 : ℕ))) (t : ZMod p).val = 0
  rw [ZMod.val_natCast_of_lt (ht.trans_le hqle)]
  have hneg : ¬ 0 ≤ (t : ℤ) - ((b : ℤ) - (0 : ℕ)) := by omega
  simp only [entry, hneg, false_and, dite_false]

open LeadingAverages PrivateLiftIndependence FittedLiftIndependence in
/-- The least positive active leading residual supplies the head/private split in
`eq:bounds`, using only the physical cut, reflection, and the leading cyclic readout. -/
theorem leading_active_ends {p q w h b x : ℕ} [NeZero p] [NeZero q] [CharZero K]
    {Z B : Block K N} (hqp : q ∣ p) (hN : N = 2 * p + w)
    (hh : h < p) (hb : b < p)
    (rulesZ : StripRules Z p w) (rulesB : StripRules B p w)
    (signZ : AntidiagonalSign Z (-1)) (signB : AntidiagonalSign B (-1))
    (leading : CostZeroCyclic (costList Z p h 0) (costList B p b 0) ((w : ZMod p) + h + b))
    (periodβ : PitchPeriod (costList B p b 0) q)
    (least : ∀ m, PitchPeriod (costList B p b 0) m → q ∣ m)
    (notPeriodic : ¬ PitchPeriod (costList Z p h 0) q)
    (hx : 0 < x) (hxp : x < p)
    (active : remainder hqp (costList Z p h) 0 ((h : ZMod p) + x) ≠ 0)
    (minimum : ∀ n, 0 < n → n < p →
      remainder hqp (costList Z p h) 0 ((h : ZMod p) + n) ≠ 0 → x ≤ n) :
    let d := residualDivisor hqp (costList Z p h) (h : ZMod p)
    q ∣ d ∧ d ∣ p ∧ d ∣ x ∧ d < p ∧ h + x < p ∧
      (h + x ≤ w ∨ 2 * x + h + d ≤ p + w) := by
  let F := costList Z p h
  let β := costList B p b 0
  let π := reduction hqp
  let d := residualDivisor hqp F (h : ZMod p)
  have rF (j : ZMod p) : F 0 ((w : ZMod p) + h - j) = -F 0 j := by
    simpa only [F, costList, Nat.cast_zero, sub_zero, Int.cast_natCast, neg_one_mul] using
      reach_reflection rulesZ hN signZ (t := (h : ℤ)) (by omega) (by omega) j
  have rβ (j : ZMod p) : β ((w : ZMod p) + b - j) = -β j := by
    simpa only [β, costList, Nat.cast_zero, sub_zero, Int.cast_natCast, neg_one_mul] using
      reach_reflection rulesB hN signB (t := (b : ℤ)) (by omega) (by omega) j
  have anchor : π (w : ZMod p) = π (h : ZMod p) :=
    leading_anchor_cast hqp (F 0) β _ _ _ periodβ least rβ rF leading notPeriodic
  have read : PrivateReads (orderedData hqp F F 1 0) π (π (h : ZMod p)) :=
    privateReads_of_quotient_means hqp _ _ (fun _ _ ↦ rfl) (fun u hu j hj ↦ by
      change u < 1 at hu
      have hu₀ : u = 0 := by omega
      subst u
      by_contra hn
      exact hj (leading_exceptional_cast hqp (F 0) β _ _ _ periodβ least rβ leading j hn))
  have hqd : q ∣ d := grid_dvd_leadingDivisor (by decide : 0 < 1) read
  have hdp : d ∣ p := Nat.gcd_dvd_left ..
  have shiftDvd (n : ℕ) (hn : n < p) (act : remainder hqp F 0 ((h : ZMod p) + n) ≠ 0) :
      d ∣ n := by
    have hs : (n : ZMod p) ∈ leadingSupport (orderedData hqp F F 1 0) π (h : ZMod p) := by
      classical
      unfold leadingSupport
      simp only [mem_filter, mem_univ, true_and]
      exact act
    have he := leadingDivisor_dvd_shift hs
    change d ∣ (n : ZMod p).val at he
    rwa [ZMod.val_natCast_of_lt hn] at he
  have dx := shiftDvd x hxp active
  have hdx := Nat.le_of_dvd hx dx
  have meanZero : means hqp F 0 (π (h : ZMod p)) = 0 := by
    have he := quotient_means_reflect hqp (F 0) _ rF (π (h : ZMod p))
    change fiberMean hqp (F 0) (π ((w : ZMod p) + h) - π (h : ZMod p)) =
      -fiberMean hqp (F 0) (π (h : ZMod p)) at he
    rw [map_add, add_sub_cancel_right, anchor] at he
    exact CharZero.eq_neg_self_iff.mp he
  have ne : F 0 ((h : ZMod p) + x) ≠ 0 := by
    have qx := dvd_trans hqd dx
    have xzero : π (x : ZMod p) = 0 :=
      (reduction_natCast hqp x).trans ((ZMod.natCast_eq_zero_iff x q).mpr qx)
    have he : π ((h : ZMod p) + x) = π (h : ZMod p) := by rw [map_add, xzero, add_zero]
    have hh₀ : fiberMean hqp (F 0) (reduction hqp ((h : ZMod p) + x)) = 0 :=
      (congrArg (fiberMean hqp (F 0)) he).trans meanZero
    change remainder hqp F 0 ((h : ZMod p) + x) ≠ 0 at active
    simpa only [remainder, fiberResidual, hh₀, sub_zero] using active
  have hℓ : h + x < p := by
    by_contra! he
    apply ne
    have hv : ((h : ZMod p) + (x : ZMod p)).val = h + x - p := by
      rw [← Nat.cast_add, ZMod.val_natCast, Nat.mod_eq_sub_mod he,
        Nat.mod_eq_of_lt (by omega : h + x - p < p)]
    -- At a wrapped input, the physical row lies before zero.
    change entry Z (((((h : ZMod p) + (x : ZMod p)).val : ℕ) : ℤ) - ((h : ℤ) - (0 : ℕ)))
      ((h : ZMod p) + (x : ZMod p)).val = 0
    rw [hv]
    have neg : ¬ 0 ≤ ((h + x - p : ℕ) : ℤ) - ((h : ℤ) - (0 : ℕ)) := by omega
    simp only [entry, neg, false_and, dite_false]
  refine ⟨hqd, hdp, dx, hdx.trans_lt hxp, hℓ, ?_⟩
  by_cases hhead : h + x ≤ w
  · exact Or.inl hhead
  right
  have xpriv : w < x := by
    by_contra! hxw
    apply ne
    have hv : ((h : ZMod p) + (x : ZMod p)).val = h + x := by
      rw [← Nat.cast_add, ZMod.val_natCast_of_lt hℓ]
    change entry Z (((((h : ZMod p) + (x : ZMod p)).val : ℕ) : ℤ) - ((h : ℤ) - (0 : ℕ)))
      ((h : ZMod p) + (x : ZMod p)).val = 0
    rw [hv]
    apply rulesZ.headCut <;> omega
  let x' := p + w - h - x
  have hxp' : 0 < x' := by dsimp [x']; omega
  have hlt' : x' < p := by dsimp [x']; omega
  have hsum : x' + h + x = p + w := by dsimp [x']; omega
  have cast : (h : ZMod p) + (x' : ZMod p) = (w : ZMod p) + h - ((h : ZMod p) + x) := by
    have e := congrArg (fun n : ℕ ↦ (n : ZMod p)) hsum
    simp only [Nat.cast_add, ZMod.natCast_self, zero_add] at e
    linear_combination e
  have ref := quotient_means_reflect hqp (F 0) _ rF (π ((h : ZMod p) + x))
  have resRef : remainder hqp F 0 ((h : ZMod p) + x') =
      -remainder hqp F 0 ((h : ZMod p) + x) := by
    unfold remainder fiberResidual
    rw [cast, rF, map_sub, ref, neg_sub_neg, neg_sub]
  have act' : remainder hqp F 0 ((h : ZMod p) + x') ≠ 0 := by rwa [resRef, neg_ne_zero]
  have xmin := minimum x' hxp' hlt' act'
  have xne : x' ≠ x := by
    intro he
    apply active
    rw [he] at resRef
    exact CharZero.eq_neg_self_iff.mp resRef
  have gap := Nat.le_of_dvd (show 0 < x' - x by omega) (Nat.dvd_sub (shiftDvd x' hlt' act') dx)
  change 2 * x + h + d ≤ p + w
  omega

open LeadingAverages in
/-- Nonperiodicity and the zero sum of the leading residual produce a least positive
active representative in the centered input coordinate. -/
theorem least_active_shift {p q : ℕ} [NeZero p] [NeZero q] [CharZero K]
    (hqp : q ∣ p) (F : ℕ → ZMod p → K) (h : ZMod p) (notPeriodic : ¬ PitchPeriod (F 0) q) :
    ∃ x : ℕ, 0 < x ∧ x < p ∧ remainder hqp F 0 (h + x) ≠ 0 ∧
      ∀ n : ℕ, 0 < n → n < p → remainder hqp F 0 (h + n) ≠ 0 → x ≤ n := by
  classical
  let R := remainder hqp F 0
  have hn : R ≠ 0 := fiberResidual_ne_zero hqp notPeriodic
  have exists_other : ∃ j, j ≠ h ∧ R j ≠ 0 := by
    by_contra! he
    have total : ∑ j : ZMod p, R j = 0 := fiberResidual_sum hqp (F 0)
    rw [Finset.sum_eq_single h (fun j _ hj ↦ he j hj) (by simp)] at total
    apply hn
    funext j
    by_cases hj : j = h
    · simpa only [hj, Pi.zero_apply] using total
    · exact he j hj
  have witness : ∃ n : ℕ, 0 < n ∧ n < p ∧ R (h + n) ≠ 0 := by
    obtain ⟨j, hj, active⟩ := exists_other
    let n := (j - h).val
    have npos : 0 < n := by
      have n0 : n ≠ 0 := by
        intro hz
        exact hj (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp hz))
      omega
    refine ⟨n, npos, (j - h).val_lt, ?_⟩
    rwa [show (n : ZMod p) = j - h from ZMod.natCast_zmod_val _,
      show h + (j - h) = j by abel]
  exact ⟨Nat.find witness, (Nat.find_spec witness).1, (Nat.find_spec witness).2.1,
    (Nat.find_spec witness).2.2, fun n hn hp active ↦ Nat.find_min' witness ⟨hn, hp, active⟩⟩

open LeadingAverages in
/-- Once the fitted period has been constructed at a greatest reach at least `d`,
every nonzero coefficient at that reach has simultaneous grid ends. An ordinary
`d`-fiber would meet the negative-row cut among its first `d` columns. -/
theorem greatest_reach_simultaneous {p q d h U : ℕ} [NeZero p] [NeZero d]
    (hqp : q ∣ p) (hdp : d ∣ p) (hqd : q ∣ d) (hdU : d ≤ U) (Y : Block K N)
    (period : ∀ j : ZMod p, OffGrid (reduction hqp) (h : ZMod p) (U : ZMod p) j →
      reach Y p U (j + d) = reach Y p U j) {j : ZMod p} (active : reach Y p U j ≠ 0) :
    reduction hqp j = reduction hqp (h : ZMod p) ∧
      reduction hqp j = reduction hqp (U : ZMod p) := by
  by_contra! off
  have comp (i : ZMod p) : reduction hqd (reduction hdp i) = reduction hqp i := by
    rw [← ZMod.natCast_zmod_val i, reduction_natCast, reduction_natCast, reduction_natCast]
  have same (i : ZMod p) (hi : reduction hdp i = reduction hdp j) :
      reach Y p U (i + d) = reach Y p U i := by
    apply period
    unfold OffGrid
    rw [← comp i, hi, comp j]
    by_cases he : reduction hqp j = reduction hqp (h : ZMod p)
    · exact Or.inr (off he)
    · exact Or.inl he
  have eq := eq_on_fiber_of_period hdp (reach Y p U) same (x := j) rfl
  apply active
  rw [eq]
  let a := (reduction hdp j).val
  have ha : a < d := (reduction hdp j).val_lt
  have hap := ha.trans_le (Nat.le_of_dvd (NeZero.pos p) hdp)
  change entry Y ((((a : ZMod p).val : ℕ) : ℤ) - (U : ℤ)) (a : ZMod p).val = 0
  rw [ZMod.val_natCast_of_lt hap]
  have neg : ¬ 0 ≤ (a : ℤ) - U := by omega
  simp only [entry, neg, false_and, dite_false]

end Fits

/-- The pulse data discharge both response hypotheses of the propagation join. This form
still takes the numerical fits and the physical-to-bilateral coefficient identities. -/
theorem PulseReadouts.propagate {W : LambdaField⟦X⟧} {C C' E E' : Block LambdaField N}
    (obs : PulseReadouts W C C' E E') {p q w h b U L M x : ℕ} [NeZero p] [NeZero q]
    (hqp : q ∣ p) (I J : Set (ZMod p)) (A : Comparison LambdaField) :
    let Z := C - E
    let Y := C - E'
    let S := (2 : LambdaField)⁻¹ • (C + C')
    let d := residualDivisor hqp (costList Z p h) (h : ZMod p)
    let D := propagationDepth q d
    PitchPeriod (costList Y p b 0) q →
    (∀ m, PitchPeriod (costList Y p b 0) m → q ∣ m) →
    (¬ PitchPeriod (costList Z p h 0) q) →
    remainder hqp (costList Z p h) 0 ((h : ZMod p) + x) ≠ 0 → x < p →
    FamilyFits p q d N w h b L U M x I J →
    StripRules C p w → StripRules C' p w → StripRules E p w → StripRules E' p w →
    turn C = C' → turn E = E' →
    ReachBound Z p h → ReachBound Y p b → ReachBound S p U →
    ReadsThrough p ((L : ℤ) - h) A.diff Z →
    ReadsThrough p D (crossedStrip A) Y →
    ReadsThrough p D (midpointStrip A) S →
    SameThrough p D (A.compensated.sourcePlus + A.compensated.sourceTurn)
      (A.compensated.matePlus + A.compensated.mateTurn) →
    PropagationLaw A p q d h L := by
  dsimp only
  intro period least notPeriodic active hx fits hC hC' hE hE' turnC turnE leadZ leadY leadS
    readZ readY readS paired
  let _ : IsFormallyReal LambdaField := complete_letter_field_formally_real
  have hN := fits.pitchFits
  have hw := fits.headFits
  have rZ := hC.sub hE
  have rY := hC.sub hE'
  have rS := hC.smul_add hC' ((2 : LambdaField)⁻¹)
  obtain ⟨sZ, sY⟩ := paired_differences_sign turnC turnE obs.pairedSum
  have hi (i : ℕ) (h : i < p) : i ≤ N := by omega
  have midpoint := obs.midpoint rZ hN hw fits.orderedOut
  exact propagationLaw_of_readouts hqp I J period least notPeriodic active hx fits rZ rY rS
    leadZ leadY leadS sZ sY (by
      rw [← turnC]
      exact paired_sum_sign C _) (fun i j hi' hj' ↦ obs.mixedAt (hi i hi') (hi j hj'))
    (fun i _ j ↦ obs.mixedAt (hi i.val i.val_lt) (hi j.val j.val_lt))
    midpoint readZ readY readS paired

end CanonicalPropagationMeasurements
end SkewRestorationTensor
