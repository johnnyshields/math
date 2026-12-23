/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/CanonicalPropagationMeasurements.lean (private `canonical_unit` and `weight_comm`, and the local `motions` of `pulseReadouts_of_readings`, restated as `canonical_unit'`, `weight_comm'`, `reading_pulse_motions`)
import SkewRestorationTensor.CanonicalPropagationMeasurements
import SkewRestorationTensor.DominoChartStrips
import SkewRestorationTensor.PairedShifts

/-!
# The manuscript contract of `lem:paired-shifts`

`eq:mixed` for arbitrary inputs `f, g` through the physical horizon `N`, read at every coefficient
`r ≤ N`, and `eq:midpoint` as an identity of `(N + 1) × (N + 1)` matrices at every pulse index
`i : ℕ`, for the canonical compensated readings of a pair of Schur-equal two-copy charts.

The mixed identity is the coefficient identity of the monomial pulses (`PulseReadouts.mixedAt`),
extended by bilinearity: both sides read their inputs only through the coefficients `≤ N`
(`mixedDefect_eq_trunc`), so a polynomial input is replaced by its truncation and expanded in the
monomial basis.  The midpoint identity is the matrix form of the common Hall motion
`matD D C + a • C = hallPulseMatrix C C' x` at the actual weight, subtracted on the two diagrams and
averaged with the common pair sum (`midpoint_motion_of_paired_motion`); no pulse range is imposed.

Sorry-free.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Words SkewRestorationClock.Ribbon NeutralContinuation ShiftContraction
  PropagationJoin PeriodPromotion CanonicalPropagationMeasurements Polynomial
open scoped Matrix PowerSeries

section Mixed

variable {K : Type*} [Field K] {N : ℕ}

/-- The two sides of `eq:mixed` for inputs `f, g`, as a difference. -/
noncomputable def mixedDefect (Z B : Block K N) (f g : K[X]) : K[X] :=
  (action Z f * action B g + action Z g * action B f) -
    (action Z (f * action B g + g * action B f) + action B (f * action Z g + g * action Z f))

/-- The mixed defect reads each input only through its coefficients of degree at most `N`. -/
theorem mixedDefect_eq_trunc (Z B : Block K N) (f g : K[X]) :
    mixedDefect Z B f g =
      mixedDefect Z B (∑ i ∈ Finset.range (N + 1), monomial i (f.coeff i))
        (∑ i ∈ Finset.range (N + 1), monomial i (g.coeff i)) := by
  have key : ∀ (M : Block K N) (a b : K[X]), (∀ i ≤ N, a.coeff i = b.coeff i) →
      action M a = action M b := by
    intro M a b h
    simp only [action, LinearMap.sum_apply, LinearMap.smulRight_apply, lcoeff_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  have tr : ∀ f : K[X], ∀ i ≤ N,
      (∑ j ∈ Finset.range (N + 1), monomial j (f.coeff j)).coeff i = f.coeff i := by
    intro f i hi
    rw [Polynomial.finsetSum_coeff]
    simp only [coeff_monomial]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) h
  have mulkey : ∀ (a b h : K[X]), (∀ i ≤ N, a.coeff i = b.coeff i) →
      ∀ i ≤ N, (a * h).coeff i = (b * h).coeff i := by
    intro a b h hab i hi
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have : x.1 ≤ N := by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx; omega
    rw [hab x.1 this]
  set f' := ∑ i ∈ Finset.range (N + 1), monomial i (f.coeff i) with hf'
  set g' := ∑ i ∈ Finset.range (N + 1), monomial i (g.coeff i) with hg'
  have hf : ∀ i ≤ N, f.coeff i = f'.coeff i := fun i hi => (tr f i hi).symm
  have hg : ∀ i ≤ N, g.coeff i = g'.coeff i := fun i hi => (tr g i hi).symm
  have hZf := key Z f f' hf
  have hBf := key B f f' hf
  have hZg := key Z g g' hg
  have hBg := key B g g' hg
  unfold mixedDefect
  rw [hZf, hBf, hZg, hBg]
  have e1 : action Z (f * action B g' + g * action B f') =
      action Z (f' * action B g' + g' * action B f') := by
    apply key
    intro i hi
    rw [coeff_add, coeff_add, mulkey f f' _ hf i hi, mulkey g g' _ hg i hi]
  have e2 : action B (f * action Z g' + g * action Z f') =
      action B (f' * action Z g' + g' * action Z f') := by
    apply key
    intro i hi
    rw [coeff_add, coeff_add, mulkey f f' _ hf i hi, mulkey g g' _ hg i hi]
  rw [e1, e2]

/-- `mixedDefect` is bilinear. -/
noncomputable def mixedDefectBilinear (Z B : Block K N) : K[X] →ₗ[K] K[X] →ₗ[K] K[X] :=
  LinearMap.mk₂ K (mixedDefect Z B)
    (fun f f' g => by
      simp only [mixedDefect, map_add, add_mul, mul_add]; ring)
    (fun c f g => by
      simp only [mixedDefect, smul_mul_assoc, mul_smul_comm, map_smul, ← smul_add, smul_sub])
    (fun f g g' => by
      simp only [mixedDefect, map_add, add_mul, mul_add]; ring)
    (fun c f g => by
      simp only [mixedDefect, smul_mul_assoc, mul_smul_comm, map_smul, ← smul_add, smul_sub])

/-- **`eq:mixed` for arbitrary inputs through the physical horizon.**  If the identity holds at
all pairs of physical monomial pulses (each coefficient `r ≤ N`), it holds for all polynomial
inputs `f, g`. -/
theorem mixed_identity_of_monomials (Z B : Block K N) (h : ∀ i ≤ N, ∀ j ≤ N, MixedAt Z B i j)
    (f g : K[X]) :
    ∀ r ≤ N, ((action Z f * action B g + action Z g * action B f)).coeff r =
      (action Z (f * action B g + g * action B f) +
        action B (f * action Z g + g * action Z f)).coeff r := by
  intro r hr
  have hz : (mixedDefect Z B f g).coeff r = 0 := by
    rw [mixedDefect_eq_trunc]
    have hmon : ∀ i ≤ N, ∀ j ≤ N, (mixedDefect Z B (X ^ i) (X ^ j)).coeff r = 0 := by
      intro i hi j hj
      have := h i hi j hj r hr
      unfold mixedDefect
      rw [coeff_sub, sub_eq_zero]
      exact this
    have expand : ∀ p : K[X], ∑ i ∈ Finset.range (N + 1), monomial i (p.coeff i) =
        ∑ i ∈ Finset.range (N + 1), p.coeff i • (X ^ i : K[X]) := by
      intro p
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← C_mul_X_pow_eq_monomial, smul_eq_C_mul]
    rw [expand f, expand g]
    have hsum : mixedDefect Z B (∑ i ∈ Finset.range (N + 1), f.coeff i • (X ^ i : K[X]))
        (∑ j ∈ Finset.range (N + 1), g.coeff j • (X ^ j : K[X])) =
        ∑ j ∈ Finset.range (N + 1), g.coeff j • ∑ i ∈ Finset.range (N + 1),
          f.coeff i • mixedDefect Z B (X ^ i) (X ^ j) := by
      change mixedDefectBilinear Z B _ _ = _
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
      rfl
    rw [hsum, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [coeff_smul, Polynomial.finsetSum_coeff]
    have hin : ∑ i ∈ Finset.range (N + 1), (f.coeff i • mixedDefect Z B (X ^ i) (X ^ j)).coeff r
        = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have := hmon i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) j
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      rw [coeff_smul, this, smul_zero]
    rw [hin, smul_zero]
  unfold mixedDefect at hz
  rw [coeff_sub, sub_eq_zero] at hz
  exact hz

end Mixed

section Midpoint

variable {N : ℕ}

/-- The multiplication matrix of the response of a matrix to the input `e`:
`A ↦ M_{A e}` in the notation of `eq:midpoint`. -/
noncomputable def pulseMultiplier (N : ℕ) (e : LambdaField⟦X⟧) :
    Block LambdaField N →+ Block LambdaField N :=
  AddMonoidHom.mk' (fun A => mulMat N (ofVec N (A *ᵥ coeffVec N e))) fun A B => by
    have hv : ofVec N ((A + B) *ᵥ coeffVec N e) =
        ofVec N (A *ᵥ coeffVec N e) + ofVec N (B *ᵥ coeffVec N e) := by
      ext n
      simp only [ofVec, map_add, PowerSeries.coeff_mk, Matrix.add_mulVec, Pi.add_apply]
      split_ifs <;> simp
    simp only [hv, mulMat_add]

/-- **`eq:midpoint` as an identity of matrices, from the four Hall motions.**  The four motions at
a common derivation and scalar, a common pair sum, and char zero give the six-term right side with
`S = (C + C')/2`. -/
theorem midpoint_matrix_of_motions (D : DerOn LambdaField) (a : LambdaField)
    (e : LambdaField⟦X⟧) (C C' E E' : Block LambdaField N) (hsum : C + C' = E + E')
    (h1 : matD D C + a • C = hallPulseMatrix C C' e)
    (h2 : matD D C' + a • C' = hallPulseMatrix C' C e)
    (h3 : matD D E + a • E = hallPulseMatrix E E' e)
    (h4 : matD D E' + a • E' = hallPulseMatrix E' E e) :
    let Z := C - E
    let S := (2 : LambdaField)⁻¹ • (C + C')
    let M := pulseMultiplier N e
    matD D Z + a • Z =
      M Z * S + M S * Z + Z * M S - S * M Z - Z * mulMat N e * S - S * mulMat N e * Z := by
  intro Z S M
  have paired : hallPulseMatrix C C' e + hallPulseMatrix C' C e =
      hallPulseMatrix E E' e + hallPulseMatrix E' E e := by
    rw [← h1, ← h2, ← h3, ← h4]
    calc
      _ = matD D (C + C') + a • (C + C') := by rw [matD_add, smul_add]; abel
      _ = matD D (E + E') + a • (E + E') := by rw [hsum]
      _ = _ := by rw [matD_add, smul_add]; abel
  have hS : C + C' = S + S := by
    calc
      C + C' = ((2 : LambdaField)⁻¹ + 2⁻¹) • (C + C') := by
        rw [show (2 : LambdaField)⁻¹ + 2⁻¹ = 1 by
          rw [← two_mul, mul_inv_cancel₀ two_ne_zero], one_smul]
      _ = S + S := by simp only [S, add_smul]
  have hSum : E + E' = S + S := by rw [← hsum, hS]
  have hTwo : Function.Injective fun x : Block LambdaField N => x + x := by
    intro x y hxy
    have : (2 : LambdaField) • x = (2 : LambdaField) • y := by
      simpa only [two_smul] using hxy
    exact smul_right_injective _ two_ne_zero this
  have key := midpoint_motion_of_paired_motion M (mulMat N e) C C' E E' S hS hSum
    paired hTwo
  have hl : matD D Z + a • Z =
      hallPulseMatrix C C' e - hallPulseMatrix E E' e := by
    rw [← h1, ← h3, matD_sub, smul_sub]
    abel
  rw [hl]
  exact key

end Midpoint

section Readings

variable {N : ℕ}

private theorem weight_comm' (F G : Reading N jtSeries) : F.weight G = G.weight F := by
  unfold Reading.weight wOf
  rw [mul_comm F.signal G.signal]

/-- **The four Hall motions at every pulse index.**  For the compensated matrices of two readings
and of the mate readings, with equal weights through the horizon, each pulse `x = z^i`, `i : ℕ`
(including `i = 0`, where the pulse is `1/W - 1`, and `i > N`), moves the compensated matrix by the
common Hall derivation and the common scalar. -/
theorem reading_pulse_motions (F F' G G' : Reading N jtSeries)
    (uF : PowerSeries.constantCoeff F.signal = 1)
    (uF' : PowerSeries.constantCoeff F'.signal = 1)
    (uG : PowerSeries.constantCoeff G.signal = 1)
    (uG' : PowerSeries.constantCoeff G'.signal = 1)
    (zF : ∀ i : Fin (N + 1), i ≠ 0 → F.projection i 0 = 0)
    (zF' : ∀ i : Fin (N + 1), i ≠ 0 → F'.projection i 0 = 0)
    (zG : ∀ i : Fin (N + 1), i ≠ 0 → G.projection i 0 = 0)
    (zG' : ∀ i : Fin (N + 1), i ≠ 0 → G'.projection i 0 = 0)
    (commonW : Through N (F.weight F') (G.weight G'))
    (commonP : F.compensated F' + F'.compensated F = G.compensated G' + G'.compensated G)
    (i : ℕ) :
    let W := F.weight F'
    let C := F.compensated F'
    let C' := F'.compensated F
    let E := G.compensated G'
    let E' := G'.compensated G
    let x : LambdaField⟦X⟧ := PowerSeries.X ^ i
    let D := pulseDerivation N W i
    let a := pulseScalar W (C + C') i
    matD D C + a • C = hallPulseMatrix C C' x ∧
      matD D C' + a • C' = hallPulseMatrix C' C x ∧
      matD D E + a • E = hallPulseMatrix E E' x ∧
      matD D E' + a • E' = hallPulseMatrix E' E x := by
  intro W C C' E E' x D a
  have hH : PowerSeries.constantCoeff jtSeries ≠ 0 := by
    rw [constantCoeff_jtSeries]
    exact one_ne_zero
  have hW : PowerSeries.constantCoeff W ≠ 0 := constantCoeff_wOf hH F.mask.unit_ne F'.mask.unit_ne
  have hW' : PowerSeries.constantCoeff (G.weight G') ≠ 0 :=
    constantCoeff_wOf hH G.mask.unit_ne G'.mask.unit_ne
  have inv : Through N W⁻¹ (G.weight G')⁻¹ :=
    fun _ hn ↦ SkewRestorationClock.Domino.coeff_inv_congr hW hW' commonW hn
  let f := x * W⁻¹ - PowerSeries.C (pulseConstant W i)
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
    (by rw [weight_comm' F' F]; exact pulse)
  have pulseG := Reading.compensated_pulse D G G' x f _ hH uG uG' zG zG' hall pulse'
  have pulseG' := Reading.compensated_pulse D G' G x f _ hH uG' uG zG' zG hall
    (by rw [weight_comm' G' G]; exact pulse')
  dsimp only at pulseF pulseF' pulseG pulseG'
  change C + C' = E + E' at commonP
  have ha1 : a = ((C + C') *ᵥ coeffVec N x) 0 - pulseConstant W i := rfl
  have ha2 : a = ((C' + C) *ᵥ coeffVec N x) 0 - pulseConstant W i := by
    rw [ha1, add_comm C C']
  have ha3 : a = ((E + E') *ᵥ coeffVec N x) 0 - pulseConstant W i := by rw [ha1, commonP]
  have ha4 : a = ((E' + E) *ᵥ coeffVec N x) 0 - pulseConstant W i := by
    rw [ha3, add_comm E E']
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ha1]; exact pulseF
  · rw [ha2]; exact pulseF'
  · rw [ha3]; exact pulseG
  · rw [ha4]; exact pulseG'

/-- **The contract of `lem:paired-shifts`** for compensated matrices `C, C', E, E'` with weight `W`
through the horizon `N`, `Z = C - E`, `B = C - E'`, `S = (C + C')/2`: `eq:mixed` for all polynomial
inputs `f, g` through the horizon (each coefficient `r ≤ N`), and `eq:midpoint` as an identity of
matrices at every pulse index `i : ℕ`, with `λ_i = [z^0](C e_i + C' e_i) - κ_i` (`pulseScalar`) and the
Hall derivation of `φ_i = e_i / W - κ_i` (`pulseDerivation`). -/
def PairedShiftsAt (N : ℕ) (W : LambdaField⟦X⟧) (C C' E E' : Block LambdaField N) : Prop :=
    (∀ f g : LambdaField[X], ∀ r ≤ N,
      (action (C - E) f * action (C - E') g + action (C - E) g * action (C - E') f).coeff r =
        (action (C - E) (f * action (C - E') g + g * action (C - E') f) +
          action (C - E') (f * action (C - E) g + g * action (C - E) f)).coeff r) ∧
    (∀ i : ℕ,
      matD (pulseDerivation N W i) (C - E) + pulseScalar W (C + C') i • (C - E) =
        pulseMultiplier N (PowerSeries.X ^ i) (C - E) * ((2 : LambdaField)⁻¹ • (C + C')) +
        pulseMultiplier N (PowerSeries.X ^ i) ((2 : LambdaField)⁻¹ • (C + C')) * (C - E) +
        (C - E) * pulseMultiplier N (PowerSeries.X ^ i) ((2 : LambdaField)⁻¹ • (C + C')) -
        ((2 : LambdaField)⁻¹ • (C + C')) * pulseMultiplier N (PowerSeries.X ^ i) (C - E) -
        (C - E) * mulMat N (PowerSeries.X ^ i) * ((2 : LambdaField)⁻¹ • (C + C')) -
        ((2 : LambdaField)⁻¹ • (C + C')) * mulMat N (PowerSeries.X ^ i) * (C - E))

/-- **`lem:paired-shifts` on two readings with equal weights and equal pair sums.**  With
`Z = C - E`, `B = C - E'`, `S = (C + C')/2`: `eq:mixed` for all polynomial inputs through the
horizon (each coefficient `r ≤ N`), and `eq:midpoint` as an identity of matrices at every pulse
index, with `λ_i = [z^0](C e_i + C' e_i) - κ_i` (`pulseScalar`) and the Hall derivation of
`φ_i = e_i / W - κ_i` (`pulseDerivation`). -/
theorem readings_paired_shifts (F F' G G' : Reading N jtSeries)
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
    PairedShiftsAt N (F.weight F') (F.compensated F') (F'.compensated F) (G.compensated G')
      (G'.compensated G) := by
  let W := F.weight F'
  let C := F.compensated F'
  let C' := F'.compensated F
  let E := G.compensated G'
  let E' := G'.compensated G
  unfold PairedShiftsAt
  constructor
  · have obs := pulseReadouts_of_readings F F' G G' uF uF' uG uG' zF zF' zG zG' commonW commonP
    exact mixed_identity_of_monomials (C - E) (C - E') fun i hi j hj => obs.mixedAt hi hj
  · intro i
    obtain ⟨h1, h2, h3, h4⟩ := reading_pulse_motions F F' G G' uF uF' uG uG' zF zF' zG zG'
      commonW commonP i
    exact midpoint_matrix_of_motions (pulseDerivation N W i) _ (PowerSeries.X ^ i) C C' E E'
      commonP h1 h2 h3 h4

end Readings

section Charts

private theorem canonical_unit' {N k w : ℕ} (A : AnyStrip LambdaField (k + 1) jtSeries)
    (hA : HeadData w A) (hmod : N % (k + 1) = w)
    (unit : PowerSeries.constantCoeff A.U = 1) :
    PowerSeries.constantCoeff (canonicalFiniteReading A hA hmod).signal = 1 := by
  change PowerSeries.constantCoeff (PowerSeries.C A.a * A.û) = 1
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_C_mul,
    ← A.U_eq (by omega) 0 (by omega), PowerSeries.coeff_zero_eq_constantCoeff_apply, unit]

set_option maxHeartbeats 800000 in
/-- **`lem:paired-shifts` for Schur-equal proper two-copy charts.**  The compensated matrices of
the four canonical finite readings on the physical horizon `N = 2 p + w` satisfy `PairedShiftsAt`:
`eq:mixed` for every pair of polynomial inputs and every coefficient `r ≤ N`, and `eq:midpoint` at
every pulse index.  The mate orientation is selected by `turnMate`; the contract holds for either
choice of `C̃`. -/
theorem canonical_paired_shifts_of_chart_pair {B H : Diagram} {χ θ : Chart} {k r : ℕ}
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
      PairedShiftsAt (twoCopySpan (k + 1) w) (cyclicReadingWeight A A')
        (F.compensated F') (F'.compensated F)
        (if turnMate then G'.compensated G else G.compensated G')
        (if turnMate then G.compensated G' else G'.compensated G) := by
  dsimp only
  obtain ⟨hA, hA', hB₁, hB₁', _⟩ :=
    canonical_paired_readouts_of_chart_pair hB hH hEq hχ hθ hch hch' hp hp' hD hC hP hQ
      A A' B₁ B₁' canonical
  refine ⟨hA, hA', hB₁, hB₁', ?_⟩
  have hw : χ.ω.width < k + 1 := (chart_numerics hp.symm hχ).2.2.2.1
  have hmod : twoCopySpan (k + 1) χ.ω.width % (k + 1) = χ.ω.width := by
    simp [twoCopySpan, Nat.add_mod, Nat.mod_eq_of_lt hw]
  have hW := canonical_weights_eq_of_chart_pair hB hH hEq hχ hθ hch hch' hp hp' hD hC hP hQ
    A A' B₁ B₁' canonical
  have paired := (common_canonical_finite_pairs hw A A' B₁ B₁' hA hA' hB₁ hB₁' hmod hW).2
  obtain ⟨⟨u, u', v, v'⟩, _⟩ := canonical.1
  have nF := canonical_unit' (N := twoCopySpan (k + 1) χ.ω.width) A hA hmod
    (by rw [u, Prof.unitU_zero])
  have nF' := canonical_unit' (N := twoCopySpan (k + 1) χ.ω.width) A' hA' hmod
    (by rw [u', ← unitU_rotate, Prof.unitU_zero])
  have nG := canonical_unit' (N := twoCopySpan (k + 1) χ.ω.width) B₁ hB₁ hmod
    (by rw [v, Prof.unitU_zero])
  have nG' := canonical_unit' (N := twoCopySpan (k + 1) χ.ω.width) B₁' hB₁' hmod
    (by rw [v', ← unitU_rotate, Prof.unitU_zero])
  have zF := canonicalFiniteReading_unit_column_zero A hA hmod
  have zF' := canonicalFiniteReading_unit_column_zero A' hA' hmod
  have zG := canonicalFiniteReading_unit_column_zero B₁ hB₁ hmod
  have zG' := canonicalFiniteReading_unit_column_zero B₁' hB₁' hmod
  have weight : Through (twoCopySpan (k + 1) χ.ω.width)
      ((canonicalFiniteReading A hA hmod).weight (canonicalFiniteReading A' hA' hmod))
      ((canonicalFiniteReading B₁ hB₁ hmod).weight (canonicalFiniteReading B₁' hB₁' hmod)) := hW
  cases turnMate
  · exact readings_paired_shifts (canonicalFiniteReading A hA hmod)
      (canonicalFiniteReading A' hA' hmod) (canonicalFiniteReading B₁ hB₁ hmod)
      (canonicalFiniteReading B₁' hB₁' hmod) nF nF' nG nG' zF zF' zG zG' weight paired
  · rw [weight_comm' (canonicalFiniteReading B₁ hB₁ hmod) (canonicalFiniteReading B₁' hB₁' hmod)]
      at weight
    rw [add_comm ((canonicalFiniteReading B₁ hB₁ hmod).compensated
      (canonicalFiniteReading B₁' hB₁' hmod))] at paired
    exact readings_paired_shifts (canonicalFiniteReading A hA hmod)
      (canonicalFiniteReading A' hA' hmod) (canonicalFiniteReading B₁' hB₁' hmod)
      (canonicalFiniteReading B₁ hB₁ hmod) nF nF' nG' nG zF zF' zG' zG weight paired

end Charts

section Final

/-- **`lem:paired-shifts` for two Schur-equal proper domino-outer charts of one pitch**, with the
canonical strips produced from the charts (`canonical_strips_of_chart_pair`): there are canonical
strips whose four finite readings satisfy `PairedShiftsAt`, for either orientation of the mate.  The
statement is for the physical horizon `N = 2 p + w`: `eq:mixed` at every coefficient `r ≤ N` for
arbitrary polynomial inputs, and `eq:midpoint` as an identity of `(N + 1) × (N + 1)` matrices at every
pulse index. -/
theorem paired_shifts_of_chart_pair {B H : Diagram} {χ θ : Chart} {k r : ℕ}
    (hB : IsConnectedSkew B) (hH : IsConnectedSkew H) (hEq : cellSchur B = cellSchur H)
    (hχ : χ.IsProperLegal) (hθ : θ.IsProperLegal) (hch : χ.IsChartOf B) (hch' : θ.IsChartOf H)
    (hp : χ.period = k + 1) (hp' : θ.period = k + 1) (hD : span χ.D = 2) (hC : span θ.D = 2)
    {P Q : Profile (r + 1)} (hP : cellProfile B = ⟨r + 1, P⟩) (hQ : cellProfile H = ⟨r + 1, Q⟩)
    (turnMate : Bool) :
    ∃ A A' B₁ B₁' : AnyStrip LambdaField (k + 1) jtSeries,
      let w := χ.ω.width
      let hmod : twoCopySpan (k + 1) w % (k + 1) = w := by
        have hw : w < k + 1 := (chart_numerics hp.symm hχ).2.2.2.1
        simp [twoCopySpan, Nat.add_mod, Nat.mod_eq_of_lt hw]
      ∃ (hA : HeadData w A) (hA' : HeadData w A') (hB₁ : HeadData w B₁) (hB₁' : HeadData w B₁'),
        let F := canonicalFiniteReading A hA hmod
        let F' := canonicalFiniteReading A' hA' hmod
        let G := canonicalFiniteReading B₁ hB₁ hmod
        let G' := canonicalFiniteReading B₁' hB₁' hmod
        PairedShiftsAt (twoCopySpan (k + 1) w) (cyclicReadingWeight A A')
          (F.compensated F') (F'.compensated F)
          (if turnMate then G'.compensated G else G.compensated G')
          (if turnMate then G.compensated G' else G'.compensated G) := by
  obtain ⟨A, A', B₁, B₁', canonical⟩ := canonical_strips_of_chart_pair hB hH hEq hχ hθ hch hch'
    hp hp' hD hP hQ
  exact ⟨A, A', B₁, B₁', canonical_paired_shifts_of_chart_pair hB hH hEq hχ hθ hch hch' hp hp'
    hD hC hP hQ A A' B₁ B₁' canonical turnMate⟩

end Final

end SkewRestorationTensor
