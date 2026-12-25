/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/PlacedEuler.lean (cited tensor)
import SkewRestorationTensor.PlacedLogReadout

/-!
# Euler scaling on the actual placed readings

A finite sum of Hall directions differentiates the heat series by its degree operator.
On each restored reading the only possible defect is the rescaling of its restored seat;
the unit constant coefficient removes that defect.
-/

namespace SkewRestorationTensor.PlacedLogReadout

open PowerSeries Matrix Finset SkewRestorationClock.Domino SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon NeutralContinuation CanonicalUnionMasks PeriodPromotion
open scoped Matrix

variable {N k c r : ℕ} {hc : 0 < c} {X₀ Y₀ : Fin c → Bool}

private noncomputable def degreeMotion (f : LambdaField⟦X⟧) : LambdaField⟦X⟧ :=
  X * PowerSeries.derivative f

private theorem coeff_degreeMotion (f : LambdaField⟦X⟧) (n : ℕ) :
    coeff n (degreeMotion f) = coeff n f * (n : LambdaField) := by
  cases n with
  | zero => simp [degreeMotion, coeff_zero_X_mul]
  | succ n => rw [degreeMotion, coeff_succ_X_mul, coeff_derivative, Nat.cast_succ]

private noncomputable def degreeDefect (D : DerOn LambdaField) (f : LambdaField⟦X⟧) :
    LambdaField⟦X⟧ := serD D f - degreeMotion f

private theorem degreeDefect_mul (D : DerOn LambdaField) (f g : LambdaField⟦X⟧) :
    degreeDefect D (f * g) = degreeDefect D f * g + f * degreeDefect D g := by
  unfold degreeDefect degreeMotion
  rw [serD_mul, Derivation.leibniz]
  simp only [smul_eq_mul]
  ring

private theorem through_defect_zero {D : DerOn LambdaField} {f : LambdaField⟦X⟧}
    (h : Through N (serD D f) (degreeMotion f)) : Through N (degreeDefect D f) 0 := by
  simpa only [degreeDefect, sub_self] using h.sub (Through.refl (degreeMotion f))

private theorem finite_reading_euler (F : Reading N jtSeries) (D : DerOn LambdaField) (s : ℕ)
    (heat : Through N (serD D jtSeries) (degreeMotion jtSeries))
    (unit : constantCoeff F.signal = 1)
    (input : ∀ i ∉ F.cols, i.val ≠ s → coeffVec N F.signal i = 0)
    (output : ∀ i ∈ F.rows, i.val ≠ s → coeffVec N (jtSeries * F.signal) i = 0) :
    Through N (serD D F.signal) (degreeMotion F.signal) := by
  let a := F.amplitude
  let σ := D a / a - (s : LambdaField)
  let R (f : LambdaField⟦X⟧) := degreeDefect D f - PowerSeries.C σ * f
  have seat (f : LambdaField⟦X⟧) (i : Fin (N + 1))
      (binary : coeffVec N f i = 0 ∨ coeffVec N f i = a)
      (away : i.val ≠ s → coeffVec N f i = 0) : coeffVec N (R f) i = 0 := by
    simp only [coeffVec_apply] at binary away ⊢
    dsimp only [R, degreeDefect]
    rw [map_sub, map_sub, coeff_serD, coeff_degreeMotion, coeff_C_mul]
    by_cases hi : i.val = s
    · rcases binary with he | he
      · simp [he]
      · rw [he, hi, show σ * a = D a - (s : LambdaField) * a by
          dsimp only [σ]
          rw [sub_mul, div_mul_cancel₀ _ F.mask.amplitude_ne]]
        ring
    · simp [away hi]
  have heatR : Through N (R (jtSeries * F.signal)) (jtSeries * R F.signal) := by
    have e : R (jtSeries * F.signal) =
        degreeDefect D jtSeries * F.signal + jtSeries * R F.signal := by
      dsimp only [R]
      rw [degreeDefect_mul]
      ring
    rw [e]
    simpa only [zero_mul, zero_add] using
      ((through_defect_zero heat).mul (Through.refl F.signal)).add
        (Through.refl (jtSeries * R F.signal))
  have hvec := signal_unique_out (r := (0 : Fin (N + 1))) (a := (0 : LambdaField)) F.padded
    (fun i hi ↦ seat F.signal i (F.mask.input i hi) (input i hi)) (fun i hi ↦ by
      rw [mulMat_mulVec, zero_mul, coeffVec_apply, ← heatR i.val (by omega)]
      exact seat (jtSeries * F.signal) i (F.mask.output i hi) (output i hi))
  rw [zero_smul] at hvec
  have hzero := congrFun hvec (0 : Fin (N + 1))
  change coeff 0 (R F.signal) = 0 at hzero
  have hunit : coeff 0 F.signal = 1 := by rwa [coeff_zero_eq_constantCoeff]
  have hσ : σ = 0 := by
    simpa only [R, degreeDefect, map_sub, coeff_serD, coeff_degreeMotion, coeff_C_mul, hunit,
      Derivation.map_one_eq_zero, Nat.cast_zero, mul_zero, sub_zero, mul_one, zero_sub, neg_eq_zero]
      using hzero
  intro n hn
  have he := congrFun hvec (⟨n, by omega⟩ : Fin (N + 1))
  change coeff n (R F.signal) = 0 at he
  simpa only [R, hσ, map_zero, zero_mul, sub_zero, degreeDefect, map_sub, sub_eq_zero] using he

private theorem coeff_zero_of_phase_delta {p : ℕ} (hp : 0 < p) {u : LambdaField⟦X⟧}
    {n : ℕ} {s : Fin p} (hne : n ≠ s.val)
    (h : phase p u (n % p) =
      if (⟨n % p, Nat.mod_lt _ hp⟩ : Fin p) = s then 1 else 0) : coeff n u = 0 := by
  have he := congrArg (coeff (n / p))
    (h.trans (phase_X_pow (K := LambdaField) s ⟨n % p, Nat.mod_lt _ hp⟩).symm)
  have hn : n / p * p + n % p = n := by simpa only [Nat.mul_comm] using Nat.div_add_mod n p
  rw [coeff_phase, coeff_phase, hn, coeff_X_pow, ite_eq_right hne] at he
  exact he

private theorem original_reading_euler (S : AnyStrip LambdaField (k + 1) jtSeries)
    (hpN : N % (k + 1) = k) (D : DerOn LambdaField)
    (heat : Through N (serD D jtSeries) (degreeMotion jtSeries)) :
    Through N (serD D (PlacedSupport.signal S)) (degreeMotion (PlacedSupport.signal S)) := by
  have hp : 0 < k + 1 := by omega
  have unit := (canonical_signal_origin hp S).1
  cases S with
  | inp A =>
    apply finite_reading_euler (PlacedSupport.completeReading (.inp A) hpN) D A.s.val heat unit
    · intro i hi hne
      have hphase : (⟨i.val % (k + 1), Nat.mod_lt _ hp⟩ : Fin (k + 1)) ∉ A.C :=
        fun h ↦ hi (mem_filter.mpr ⟨mem_univ _, h⟩)
      have hz := coeff_zero_of_phase_delta hp hne ((cyclic_input_masks A.hL A.s).1 _ hphase)
      change coeff i.val (PowerSeries.C A.a * A.û) = 0
      rw [coeff_C_mul]
      simp only [DominoStrip.û, hz, mul_zero]
    · intro i hi _
      have hphase : (⟨i.val % (k + 1), Nat.mod_lt _ hp⟩ : Fin (k + 1)) ∈ A.I :=
        (mem_filter.mp hi).2
      have hz := coeff_eq_zero_of_phase_zero i.val ((cyclic_input_masks A.hL A.s).2 _ hphase)
      change coeff i.val (jtSeries * (PowerSeries.C A.a * A.û)) = 0
      rw [mul_left_comm, coeff_C_mul]
      simp only [DominoStrip.û, hz, mul_zero]
  | out A =>
    apply finite_reading_euler (PlacedSupport.completeReading (.out A) hpN) D A.r.val heat unit
    · intro i hi _
      have hphase : (⟨i.val % (k + 1), Nat.mod_lt _ hp⟩ : Fin (k + 1)) ∉ A.C :=
        fun h ↦ hi (mem_filter.mpr ⟨mem_univ _, h⟩)
      have hz := coeff_eq_zero_of_phase_zero i.val ((cyclic_output_masks A.hL A.r).1 _ hphase)
      change coeff i.val (PowerSeries.C A.a * A.û) = 0
      rw [coeff_C_mul]
      simp only [DominoStripOut.û, hz, mul_zero]
    · intro i hi hne
      have hphase : (⟨i.val % (k + 1), Nat.mod_lt _ hp⟩ : Fin (k + 1)) ∈ A.I :=
        (mem_filter.mp hi).2
      have hz := coeff_zero_of_phase_delta hp hne ((cyclic_output_masks A.hL A.r).2 _ hphase)
      change coeff i.val (jtSeries * (PowerSeries.C A.a * A.û)) = 0
      rw [mul_left_comm, coeff_C_mul]
      simp only [DominoStripOut.û, hz, mul_zero]

private theorem rotated_reading_euler (T : RotatedSquare hc X₀ Y₀ r) (hcN : N % c = c - 1)
    (D : DerOn LambdaField) (heat : Through N (serD D jtSeries) (degreeMotion jtSeries)) :
    Through N (serD D T.signal) (degreeMotion T.signal) := by
  apply finite_reading_euler (T.reading hcN) D 0 heat T.signal_constant
  · intro i hi hne
    have hphase : (⟨i.val % c, Nat.mod_lt _ hc⟩ : Fin c) ∉ rotatedCols hc X₀ Y₀ r :=
      fun h ↦ hi (mem_filter.mpr ⟨mem_univ _, h⟩)
    change coeff i.val T.signal = 0
    rw [T.input_delta i.val hphase, ite_eq_right hne]
  · intro i hi _
    have hphase : (⟨i.val % c, Nat.mod_lt _ hc⟩ : Fin c) ∈ rotatedRows hc X₀ r :=
      (mem_filter.mp hi).2
    have hmask := cyclic_input_masks (H := jtSeries) (L := T.inverse)
      T.padded (⟨0, hc⟩ : Fin c)
    have hz := hmask.2 (⟨i.val % c, Nat.mod_lt _ hc⟩ : Fin c) hphase
    change coeff i.val (jtSeries * T.signal) = 0
    exact coeff_eq_zero_of_phase_zero i.val hz

private theorem quotient_euler {D : DerOn LambdaField} {f u : LambdaField⟦X⟧}
    (hu : constantCoeff u ≠ 0) (hF : Through N (serD D f) (degreeMotion f))
    (hU : Through N (serD D u) (degreeMotion u)) :
    Through N (serD D (f * u⁻¹)) (degreeMotion (f * u⁻¹)) := by
  let G := f * u⁻¹
  have hg : G * u = f := by
    dsimp only [G]
    rw [mul_assoc, PowerSeries.inv_mul_cancel _ hu, mul_one]
  have e := (Through.refl (degreeDefect D G * u)).add
    ((Through.refl G).mul (through_defect_zero hU))
  rw [mul_zero, add_zero, ← degreeDefect_mul, hg] at e
  have hz := (e.symm.trans (through_defect_zero hF)).mul (Through.refl u⁻¹)
  rw [mul_assoc, PowerSeries.mul_inv_cancel _ hu, mul_one, zero_mul] at hz
  intro n hn
  simpa only [degreeDefect, map_sub, map_zero, sub_eq_zero] using hz n hn

private theorem full_cut_mul {p m : ℕ} (hp : 0 < p) (hm : 0 < m) :
    (p * m - 1) % p = p - 1 := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Nat.mul_succ, Nat.add_sub_assoc (by omega : 1 ≤ p), Nat.add_comm,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private theorem euler_common_cut {p : ℕ} (hp : 0 < p) (hc : 0 < c) (i : ℕ) :
    ∃ N ≥ i, N % p = p - 1 ∧ N % c = c - 1 := by
  let M := (i + 1) * (p * c)
  have hpc : 1 ≤ p * c := Nat.mul_pos hp hc
  have hi : i + 1 ≤ M := by simpa [M] using Nat.mul_le_mul_left (i + 1) hpc
  have ep : M = p * ((i + 1) * c) := by dsimp [M]; ring
  have ec : M = c * ((i + 1) * p) := by dsimp [M]; ring
  exact ⟨M - 1, by omega, ep.symm ▸ full_cut_mul hp (by positivity),
    ec.symm ▸ full_cut_mul hc (by positivity)⟩

private theorem serD_sum_smul {ι : Type*} [Fintype ι] (a : ι → LambdaField)
    (D : ι → DerOn LambdaField) (f : LambdaField⟦X⟧) :
    serD (∑ j, a j • D j) f = ∑ j, PowerSeries.C (a j) * serD (D j) f := by
  classical
  ext n
  rw [coeff_serD, map_sum]
  simp only [coeff_C_mul, coeff_serD]
  have eval (s : Finset ι) :
      (∑ j ∈ s, a j • D j) (coeff n f) = ∑ j ∈ s, a j * D j (coeff n f) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [sum_insert hj, sum_insert hj]
      exact congrArg (a j * D j (coeff n f) + ·) ih
  exact eval univ

private theorem through_logSlope_trunc (N : ℕ) (F : LambdaField⟦X⟧) :
    Through N (∑ j : Fin N, PowerSeries.C (coeff j.val (RiseJoin.logSlope F)) * X ^ (j.val + 1))
      (X * RiseJoin.logSlope F) := by
  intro n hn
  rw [map_sum]
  cases n with
  | zero => simp [coeff_C_mul, coeff_X_pow, coeff_zero_X_mul]
  | succ m =>
    let j₀ : Fin N := ⟨m, by omega⟩
    rw [coeff_succ_X_mul, sum_eq_single j₀]
    · simp [coeff_C_mul, coeff_X_pow, j₀]
    · intro j _ hj
      have hne : m + 1 ≠ j.val + 1 := fun h ↦ hj (Fin.ext (by dsimp [j₀]; omega))
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right hne, mul_zero]
    · simp

/-- The actual rotated/source quotient satisfies the Euler input for the placed rise,
with the finite sum taken on a common complete-period cut. -/
theorem RotatedSquare.euler (S : AnyStrip LambdaField (k + 1) jtSeries)
    (T : RotatedSquare hc X₀ Y₀ r) :
    RiseJoin.PlacedLogEuler (matrixEntry (k + 1) (PlacedSupport.projection (by omega) S))
      T.entries c jtSeries (T.signal * (PlacedSupport.signal S)⁻¹) := by
  classical
  intro i hi _
  obtain ⟨N, hiN, hpN, hcN⟩ := euler_common_cut (p := k + 1) (by omega) hc i
  have hpN' : N % (k + 1) = k := by omega
  let row : Fin (N + 1) := ⟨i, by omega⟩
  let col (j : Fin N) : Fin (N + 1) := ⟨j.val + 1, by have := j.isLt; omega⟩
  have pulse (j : Fin N) : ∃ D : DerOn LambdaField,
      Through N (serD D jtSeries) (jtSeries * X ^ (j.val + 1)) :=
    exists_full_hall_variation (col j) (fun h ↦ by have := congrArg Fin.val h; simp [col] at this)
  choose D hD using pulse
  let a (j : Fin N) := coeff j.val (RiseJoin.logSlope jtSeries)
  let E := ∑ j : Fin N, a j • D j
  have hH : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have heat : Through N (serD E jtSeries) (degreeMotion jtSeries) := by
    have hsum : Through N (serD E jtSeries) (jtSeries * ∑ j : Fin N,
        PowerSeries.C (a j) * X ^ (j.val + 1)) := by
      intro n hn
      rw [serD_sum_smul, mul_sum, map_sum, map_sum]
      apply sum_congr rfl
      intro j _
      rw [mul_left_comm, coeff_C_mul, coeff_C_mul, hD j n hn]
    have he := hsum.trans ((Through.refl jtSeries).mul (through_logSlope_trunc N jtSeries))
    have eq : jtSeries * (X * RiseJoin.logSlope jtSeries) = degreeMotion jtSeries := by
      unfold RiseJoin.logSlope degreeMotion
      calc
        _ = X * ((jtSeries * jtSeries⁻¹) * PowerSeries.derivative jtSeries) := by ring
        _ = _ := by rw [PowerSeries.mul_inv_cancel _ hH, one_mul]
    rwa [eq] at he
  let u := PlacedSupport.signal S
  let G := T.signal * u⁻¹
  have hu : constantCoeff u ≠ 0 := by
    change constantCoeff (PowerSeries.C S.a * S.û) ≠ 0
    rw [(canonical_signal_origin (by omega) S).1]
    exact one_ne_zero
  have hG := quotient_euler hu (rotated_reading_euler T hcN E heat)
    (original_reading_euler S hpN' E heat)
  have h := ((Through.refl G⁻¹).mul hG) i hiN
  have eq : G⁻¹ * degreeMotion G = X * RiseJoin.logSlope G := by
    unfold degreeMotion RiseJoin.logSlope
    ring
  rw [eq, show i = i - 1 + 1 by omega, coeff_succ_X_mul] at h
  rw [show i - 1 + 1 = i by omega, serD_sum_smul, mul_sum, map_sum] at h
  refine ⟨N, h.symm.trans ?_⟩
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  rw [mul_left_comm, coeff_C_mul,
    placed_log_on_cut S T hpN' hcN (D j) row (col j) hi (hD j)]
  rfl

end SkewRestorationTensor.PlacedLogReadout
