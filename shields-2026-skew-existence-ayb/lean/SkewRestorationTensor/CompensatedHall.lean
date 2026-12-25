/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/CompensatedHall.lean (cited tensor)
import SkewRestorationTensor.CanonicalReflection

/-!
# Hall derivatives of actual compensated readings

For the monomial pulse divided by the common unit weight, the two restored amplitude
terms are scalars. They give the same correction in each paired derivative and cancel by
the common sum. This supplies the physical measurements of `lem:paired-shifts`.
-/

namespace SkewRestorationTensor

open SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Ribbon PowerSeries NeutralContinuation ShiftContraction
open scoped Matrix

variable {K : Type*} [Field K] {N : ℕ} {H : K⟦X⟧}

private theorem matrix_weight_response (F G : Reading N H) (e : K⟦X⟧)
    {f : K⟦X⟧} {κ : K} (hH : constantCoeff H ≠ 0)
    (hf : Through N (f + PowerSeries.C κ) (e * (F.weight G)⁻¹)) :
    Through N (neutralResponse F.inverse H F.signal f)
      (ofVec N (F.compensated G *ᵥ coeffVec N e) -
        PowerSeries.C κ * neutralResponse F.inverse H F.signal 1) := by
  have hP := Reading.projection_eq_compensated_mul_weight F G hH
  have hW : constantCoeff (F.weight G) ≠ 0 :=
    constantCoeff_wOf hH F.mask.unit_ne G.mask.unit_ne
  have he : Through N ((F.weight G) * f + PowerSeries.C κ * F.weight G) e := by
    have hh := (Through.refl (F.weight G)).mul hf
    have hmul : F.weight G * (e * (F.weight G)⁻¹) = e := by
      rw [mul_comm e _, ← mul_assoc, PowerSeries.mul_inv_cancel _ hW, one_mul]
    rw [mul_add, mul_comm (F.weight G) (PowerSeries.C κ), hmul] at hh
    exact hh
  intro j hj
  let i : Fin (N + 1) := ⟨j, by omega⟩
  have hv : coeffVec N (F.weight G * f) + κ • coeffVec N (F.weight G) = coeffVec N e := by
    ext l
    have hh := he l.val (by omega)
    rw [map_add, coeff_C_mul] at hh
    exact hh
  have hv' := congrArg (fun v => F.compensated G *ᵥ v) hv
  have hm : mulMat N (F.weight G) *ᵥ coeffVec N f = coeffVec N (F.weight G * f) :=
    mulMat_mulVec _ _
  have hm' : mulMat N (F.weight G) *ᵥ coeffVec N (1 : K⟦X⟧) = coeffVec N (F.weight G) := by
    rw [mulMat_mulVec, mul_one]
  have heval := congrFun hv' i
  rw [← hm, ← hm'] at heval
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← hP] at heval
  simp only [neutralResponse, map_sub, coeff_C_mul]
  rw [coeff_ofVec_of_lt _ (Nat.lt_succ_of_le hj), coeff_ofVec_of_lt _ (Nat.lt_succ_of_le hj),
    coeff_ofVec_of_lt _ (Nat.lt_succ_of_le hj)]
  exact eq_sub_of_add_eq heval

set_option maxHeartbeats 500000 in
-- Expanding the three differentiated matrix factors uses the full common coefficient type.
/-- The finite compensated derivative for a general Hall variation before selecting the pulse. -/
theorem Reading.compensated_variation (D : Derivation ℤ K K) (F G : Reading N H)
    {f : K⟦X⟧} (hHall : Through N (serD D H) (H * f)) :
    let C := F.compensated G
    let z := neutralResponse F.inverse H F.signal f
    let z' := neutralResponse G.inverse H G.signal f
    let a := D F.amplitude / F.amplitude + D G.amplitude / G.amplitude
    matD D C + a • C = mulMat N z * C + C * mulMat N z' -
      C * mulMat N (F.weight G * f) * C := by
  let C := F.compensated G
  let z := neutralResponse F.inverse H F.signal f
  let z' := neutralResponse G.inverse H G.signal f
  let a := D F.amplitude / F.amplitude
  let b := D G.amplitude / G.amplitude
  let U := mulMat N F.signal⁻¹
  let V := mulMat N G.signal⁻¹
  have invmotion (F : Reading N H) :
      matD D (mulMat N F.signal⁻¹) =
        (mulMat N (neutralResponse F.inverse H F.signal f) -
          (D F.amplitude / F.amplitude) • 1) * mulMat N F.signal⁻¹ := by
    have log := neutral_log_derivative D F.padded F.mask hHall
    have deriv : Through N (serD D F.signal⁻¹)
        ((neutralResponse F.inverse H F.signal f -
          PowerSeries.C (D F.amplitude / F.amplitude)) * F.signal⁻¹) := by
      rw [serD_inv D F.mask.unit_ne]
      have he := (Through.refl F.signal⁻¹).mul log.neg
      exact (Through.of_eq (by ring)).trans (he.trans (Through.of_eq (by ring)))
    rw [matD_mulMat, mulMat_congr deriv, mulMat_mul, mulMat_sub, mulMat_C']
  have hL : matD D F.inverse = -(F.inverse * mulMat N (H * f) * F.inverse) := by
    refine F.padded.matD_eq_of_agree D fun i _ j _ ↦ ?_
    rw [matD_mulMat, mulMat_apply, mulMat_apply]
    split_ifs
    · simpa only [coeff_serD] using hHall ((i : ℕ) - (j : ℕ)) (by omega)
    · rfl
  have hW : V * mulMat N (F.weight G * f) * U = mulMat N (H * f) := by
    change mulMat N G.signal⁻¹ * mulMat N (wOf H F.signal G.signal * f) *
      mulMat N F.signal⁻¹ = _
    rw [← mulMat_mul, ← mulMat_mul]
    congr 1
    change G.signal⁻¹ * (H * (F.signal * G.signal) * f) * F.signal⁻¹ = H * f
    calc
      _ = (G.signal * G.signal⁻¹) * (F.signal * F.signal⁻¹) * (H * f) := by ring
      _ = _ := by rw [PowerSeries.mul_inv_cancel _ G.mask.unit_ne,
        PowerSeries.mul_inv_cancel _ F.mask.unit_ne, one_mul, one_mul]
  change matD D (U * F.inverse * V) + (a + b) • C = _
  rw [matD_mul D, matD_mul D, invmotion F, invmotion G, hL]
  change (((mulMat N z - a • 1) * U * F.inverse +
      U * -(F.inverse * mulMat N (H * f) * F.inverse)) * V +
      U * F.inverse * ((mulMat N z' - b • 1) * V)) + (a + b) • C = _
  rw [← hW]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, add_smul, Matrix.mul_assoc, C,
    Reading.compensated, kOp, U, V]
  rw [mulMat_comm z' G.signal⁻¹]
  change _ = mulMat N z * (U * (F.inverse * V)) +
    U * (F.inverse * (V * mulMat N z')) -
      U * (F.inverse * (V * (mulMat N (F.weight G * f) * (U * (F.inverse * V)))))
  abel

/-- The actual matrix of a compensated response on a finite board. -/
noncomputable def hallPulseMatrix (C C' : Block K N) (e : K⟦X⟧) : Block K N :=
  mulMat N (ofVec N (C *ᵥ coeffVec N e)) * C +
    C * mulMat N (ofVec N (C' *ᵥ coeffVec N e)) - C * mulMat N e * C

private theorem response_one_constant (F : Reading N H)
    (hzero : ∀ i : Fin (N + 1), i ≠ 0 → F.projection i 0 = 0) :
    Through N (neutralResponse F.inverse H F.signal 1) (PowerSeries.C (F.projection 0 0)) := by
  intro n hn
  have hi : n < N + 1 := by omega
  let i : Fin (N + 1) := ⟨n, hi⟩
  unfold neutralResponse
  rw [coeff_ofVec_of_lt _ hi, coeffVec_one_eq_single, Matrix.mulVec_single_one]
  change F.projection i 0 = coeff n (PowerSeries.C (F.projection 0 0))
  by_cases h : n = 0
  · subst n
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_C]
    rfl
  · rw [hzero i (fun e => h (congrArg Fin.val e)), coeff_C_of_ne_zero h]

private theorem amplitude_eq_response_zero (D : Derivation ℤ K K) (F : Reading N H)
    (hunit : constantCoeff F.signal = 1) {f : K⟦X⟧}
    (hall : Through N (serD D H) (H * f)) :
    D F.amplitude / F.amplitude = coeff 0 (neutralResponse F.inverse H F.signal f) := by
  have he := neutral_log_derivative D F.padded F.mask hall 0 (Nat.zero_le _)
  rw [coeff_zero_eq_constantCoeff_apply, map_mul, ← coeff_zero_eq_constantCoeff_apply (serD D _),
    coeff_serD, coeff_zero_eq_constantCoeff_apply, hunit, D.map_one_eq_zero, mul_zero, map_add,
    map_neg, coeff_zero_eq_constantCoeff_apply (PowerSeries.C _), constantCoeff_C] at he
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using he.symm)

private theorem pulse_weight_comm (F G : Reading N H) : F.weight G = G.weight F := by
  unfold Reading.weight wOf
  rw [mul_comm F.signal G.signal]

set_option maxHeartbeats 500000 in
-- The three matrix factors and their common scalar are normalized before `abel`.
/-- A common Hall pulse measures a compensated response with one scalar correction. Its
scalar reads the sum of the two actual compensated columns at row zero. -/
theorem Reading.compensated_pulse (D : Derivation ℤ K K) (F G : Reading N H)
    (e f : K⟦X⟧) (κ : K) (hH : constantCoeff H ≠ 0)
    (hFu : constantCoeff F.signal = 1) (hGu : constantCoeff G.signal = 1)
    (hF : ∀ i : Fin (N + 1), i ≠ 0 → F.projection i 0 = 0)
    (hG : ∀ i : Fin (N + 1), i ≠ 0 → G.projection i 0 = 0)
    (hall : Through N (serD D H) (H * f))
    (pulse : Through N (f + PowerSeries.C κ) (e * (F.weight G)⁻¹)) :
    let C := F.compensated G
    let C' := G.compensated F
    let scalar := ((C + C') *ᵥ coeffVec N e) 0 - κ
    matD D C + scalar • C = hallPulseMatrix C C' e := by
  dsimp only
  let C := F.compensated G
  let C' := G.compensated F
  let a := F.projection 0 0
  let b := G.projection 0 0
  let z := ofVec N (C *ᵥ coeffVec N e)
  let z' := ofVec N (C' *ᵥ coeffVec N e)
  have hc : Through N (neutralResponse F.inverse H F.signal f) (z - PowerSeries.C (κ * a)) := by
    refine (matrix_weight_response F G e hH pulse).trans ?_
    rw [map_mul (PowerSeries.C : K →+* K⟦X⟧)]
    exact (Through.refl z).sub ((Through.refl _).mul (response_one_constant F hF))
  have hd : Through N (neutralResponse G.inverse H G.signal f) (z' - PowerSeries.C (κ * b)) := by
    have pulse' := pulse
    rw [pulse_weight_comm] at pulse'
    refine (matrix_weight_response G F e hH pulse').trans ?_
    rw [map_mul (PowerSeries.C : K →+* K⟦X⟧)]
    exact (Through.refl z').sub ((Through.refl _).mul (response_one_constant G hG))
  have hw : constantCoeff (F.weight G) ≠ 0 :=
    constantCoeff_wOf hH F.mask.unit_ne G.mask.unit_ne
  have hwe : Through N (F.weight G * f) (e - PowerSeries.C κ * F.weight G) := by
    have he := (pulse.mul (Through.refl (F.weight G)))
    rw [add_mul, mul_assoc e, PowerSeries.inv_mul_cancel _ hw, mul_one, mul_comm f] at he
    have hh := he.sub (Through.refl (PowerSeries.C κ * F.weight G))
    simpa only [add_sub_cancel_right] using hh
  have hL := Reading.compensated_variation D F G hall
  dsimp only at hL
  rw [mulMat_congr hc, mulMat_congr hd, mulMat_congr hwe,
    amplitude_eq_response_zero D F hFu hall, amplitude_eq_response_zero D G hGu hall,
    hc 0 (Nat.zero_le _), hd 0 (Nat.zero_le _)] at hL
  have hweight : C * mulMat N (F.weight G) * C = C := by
    let U := mulMat N F.signal⁻¹
    let V := mulMat N G.signal⁻¹
    let L := F.inverse
    have hw' : V * mulMat N (F.weight G) * U = mulMat N H := by
      change mulMat N G.signal⁻¹ * mulMat N (wOf H F.signal G.signal) * mulMat N F.signal⁻¹ = _
      rw [← mulMat_mul, ← mulMat_mul]
      congr 1
      calc
        G.signal⁻¹ * wOf H F.signal G.signal * F.signal⁻¹ =
            (G.signal * G.signal⁻¹) * (F.signal * F.signal⁻¹) * H := by unfold wOf; ring
        _ = H := by rw [PowerSeries.mul_inv_cancel _ G.mask.unit_ne,
          PowerSeries.mul_inv_cancel _ F.mask.unit_ne, one_mul, one_mul]
    calc
      C * mulMat N (F.weight G) * C = U * (L * (V * mulMat N (F.weight G) * U) * L) * V := by
        change (U * L * V) * _ * (U * L * V) = _
        simp only [Matrix.mul_assoc]
      _ = C := by
        rw [hw', F.padded.mul_mul_self]
        rfl
  have hc0 : coeff 0 z = (C *ᵥ coeffVec N e) 0 :=
    coeff_ofVec_of_lt _ (Nat.succ_pos _)
  have hd0 : coeff 0 z' = (C' *ᵥ coeffVec N e) 0 :=
    coeff_ofVec_of_lt _ (Nat.succ_pos _)
  change matD D C + (((C + C') *ᵥ coeffVec N e) 0 - κ) • C = _
  let v := (C *ᵥ coeffVec N e) 0
  let v' := (C' *ᵥ coeffVec N e) 0
  have hκ : C * mulMat N (PowerSeries.C κ * F.weight G) * C = κ • C := by
    rw [mulMat_mul, mulMat_C', Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul,
      hweight]
  change matD D C + (coeff 0 (z - PowerSeries.C (κ * a)) +
    coeff 0 (z' - PowerSeries.C (κ * b))) • C =
      mulMat N (z - PowerSeries.C (κ * a)) * C + C * mulMat N (z' - PowerSeries.C (κ * b)) -
        C * mulMat N (e - PowerSeries.C κ * F.weight G) * C at hL
  rw [map_sub, map_sub, coeff_zero_eq_constantCoeff_apply (PowerSeries.C (κ * a)),
    coeff_zero_eq_constantCoeff_apply (PowerSeries.C (κ * b)), constantCoeff_C, constantCoeff_C,
    hc0, hd0] at hL
  simp only [mulMat_sub, mulMat_C', Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul] at hL
  rw [hκ] at hL
  rw [hallPulseMatrix, Matrix.add_mulVec, Pi.add_apply]
  change matD D C + (v + v' - κ) • C = mulMat N z * C + C * mulMat N z' - C * mulMat N e * C
  calc
    _ = (matD D C + ((v - κ * a) + (v' - κ * b)) • C) +
        ((κ * a) • C + (κ * b) • C - κ • C) := by simp only [sub_smul, add_smul]; abel
    _ = _ := by rw [hL]; abel

end SkewRestorationTensor
