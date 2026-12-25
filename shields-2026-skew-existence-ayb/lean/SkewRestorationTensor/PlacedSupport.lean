/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/PlacedSupport.lean (cited tensor)
import SkewRestorationTensor.CanonicalUnionMasks
import SkewRestorationTensor.CyclicHorizon

/-!
# Support of the placed responses

For `lem:starts`, translate each occupied union seat to a supplying seat in the actual
first period. The finite cut, including the scalar response at a restored seat, is read
from the same canonical cyclic inverse as the bilateral projection.
-/

namespace SkewRestorationTensor.PlacedSupport

open PowerSeries SkewRestorationClock.Operators SkewRestorationClock.Domino
  PeriodPromotion NeutralContinuation CanonicalUnionMasks
open SkewRestorationClock.Ribbon (DerOn coeffVec_X_pow)
open scoped Matrix

variable {K : Type*} [Field K] {p g c : ℕ}

private theorem matrixEntry_cyclic_depth (hp : 0 < p)
    (A : Matrix (Fin p) (Fin p) K⟦X⟧) (v r : ℤ) :
    depthEntry p (cyclicMatrixStrip p hp A) v r = bilateralPhaseEntry p hp A r (r - v) := by
  simpa only [matrixEntry, sub_sub_cancel] using cyclicMatrixStrip_entry p hp A r (r - v)

private theorem unroll_mul_full {N : ℕ} (hp : 0 < p) (hN : N % p = p - 1)
    (A B : Matrix (Fin p) (Fin p) K⟦X⟧) :
    unrollPhaseMatrix N hp (A * B) = unrollPhaseMatrix N hp A * unrollPhaseMatrix N hp B := by
  apply unrollPhaseMatrix_mul hp A B
  intro i j _ hj
  have := j.isLt
  omega

private theorem full_cut (hp : 0 < p) (b : ℕ) :
    (b * p + (p - 1)) % p = p - 1 := by
  rw [Nat.mul_comm b p, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private theorem covering_cut (hp : 0 < p) (b : ℕ) : b ≤ b * p + (p - 1) := by
  have h : b ≤ b * p := by
    simpa using Nat.mul_le_mul_left b (show 1 ≤ p by omega)
  omega

private theorem nonnegative_block_shift (hp : 0 < p) (r j : ℤ) :
    ∃ n : ℤ, 0 ≤ r + n * p ∧ 0 ≤ j + n * p := by
  let n : ℤ := max 0 (max (-r) (-j))
  have hn : n ≤ n * (p : ℤ) := by
    simpa using mul_le_mul_of_nonneg_left (show 1 ≤ (p : ℤ) by omega)
      (show 0 ≤ n by dsimp [n]; omega)
  exact ⟨n, by dsimp [n] at *; omega, by dsimp [n] at *; omega⟩

private theorem unroll_upperBand {N : ℕ} (hp : 0 < p)
    (A : Matrix (Fin p) (Fin p) K⟦X⟧) : FiniteUpperBand p (unrollPhaseMatrix N hp A) := by
  intro i j h
  rw [← bilateralPhaseEntry_eq_unroll]
  apply bilateralPhaseEntry_upperBand
  omega

private theorem rightMul_cyclic_nat (hp : 0 < p)
    (A : Matrix (Fin p) (Fin p) K⟦X⟧) (W : K⟦X⟧) (r j : ℕ) :
    matrixEntry p (rightMul (cyclicMatrixStrip p hp A) W) r j =
      bilateralPhaseEntry p hp (A * phaseMat p W) r j := by
  let N := (r + j + 1) * p + (p - 1)
  have hNmod : N % p = p - 1 := full_cut hp _
  have hlarge : r + j + 1 ≤ (r + j + 1) * p := by
    simpa using Nat.mul_le_mul_left (r + j + 1) (show 1 ≤ p by omega)
  have hr : r ≤ N := by dsimp [N]; omega
  have hj : j ≤ N := by dsimp [N]; omega
  have hroom : r + p - 1 ≤ N := by dsimp [N]; omega
  let M := unrollPhaseMatrix N hp A
  have hband : FiniteUpperBand p M := unroll_upperBand hp A
  have he : matrixEntry p (rightMul (cyclicMatrixStrip p hp A) W) r j =
      matrixEntry p (rightMul (finiteMatrixStrip p M) W) r j := by
    by_cases h : (1 : ℤ) - p ≤ (r : ℤ) - j
    · rw [matrixEntry_rightMul p _ _ h, matrixEntry_rightMul p _ _ h]
      apply Finset.sum_congr rfl
      intro n hn
      have hn' := Finset.mem_range.mp hn
      have hjn : j + n ≤ N := by omega
      rw [← Nat.cast_add, cyclicMatrixStrip_entry, finiteMatrixStrip_entry hband r (j + n) hr hjn]
      congr 1
      exact bilateralPhaseEntry_eq_unroll hp A ⟨r, by omega⟩ ⟨j + n, by omega⟩
    · simp only [matrixEntry, depthEntry, ite_eq_right h]
  rw [he, finiteMatrixStrip_rightMul hband W r j hr hj]
  let ri : Fin (N + 1) := ⟨r, by omega⟩
  let ji : Fin (N + 1) := ⟨j, by omega⟩
  change (M * mulMat N W) ri ji = _
  rw [← unrollPhaseMat_eq_mulMat N hp, ← unroll_mul_full hp hNmod,
    ← bilateralPhaseEntry_eq_unroll hp _ ri ji]

/-- The bilateral right convolution is the actual product of the phase matrices, also
when the two signed coordinates cross zero. -/
theorem matrixEntry_rightMul_cyclic (hp : 0 < p)
    (A : Matrix (Fin p) (Fin p) K⟦X⟧) (W : K⟦X⟧) (r j : ℤ) :
    matrixEntry p (rightMul (cyclicMatrixStrip p hp A) W) r j =
      bilateralPhaseEntry p hp (A * phaseMat p W) r j := by
  obtain ⟨n, hr, hj⟩ := nonnegative_block_shift hp r j
  have he := rightMul_cyclic_nat hp A W (r + n * (p : ℤ)).toNat (j + n * (p : ℤ)).toNat
  rw [Int.toNat_of_nonneg hr, Int.toNat_of_nonneg hj, bilateralPhaseEntry_shift] at he
  rw [← he]
  have hd : (r + n * (p : ℤ)) - (j + n * (p : ℤ)) = r - j := by ring
  by_cases h : (1 : ℤ) - p ≤ r - j
  · rw [matrixEntry_rightMul p _ _ h, matrixEntry_rightMul p _ _ (hd.symm ▸ h), hd]
    apply Finset.sum_congr rfl
    intro m _
    simp only [cyclicMatrixStrip_entry, add_right_comm j (n * (p : ℤ)) (m : ℤ),
      bilateralPhaseEntry_shift]
  · simp only [matrixEntry, depthEntry, hd, ite_eq_right h]

private theorem phase_zero_one (hp : 0 < p) :
    phaseVec p (1 : K⟦X⟧) = Pi.single (⟨0, hp⟩ : Fin p) 1 := by
  classical
  funext j
  simpa [phaseVec, Pi.single_apply] using (phase_X_pow (K := K) (⟨0, hp⟩ : Fin p) j)

/-- The scaled, restored input, used as the actual gauge throughout. -/
noncomputable def signal (S : AnyStrip LambdaField p jtSeries) : LambdaField⟦X⟧ :=
  PowerSeries.C S.a * S.û

/-- The bilateral projection in the gauge of the actual restored input. -/
noncomputable def projection (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries) :
    Strip LambdaField :=
  cyclicMatrixStrip p hp (cycProj S.L jtSeries (signal S))

/-- The projection strip reads the actual canonical finite projection on a balanced cut. -/
theorem projection_readout {N k w : ℕ} (S : AnyStrip LambdaField (k + 1) jtSeries)
    (hS : HeadData w S) (hmod : N % (k + 1) = w) (i j : Fin (N + 1)) :
    matrixEntry (k + 1) (projection (by omega) S) i.val j.val =
      (canonicalFiniteReading S hS hmod).projection i j := by
  rw [projection, cyclicMatrixStrip_entry, bilateralPhaseEntry_eq_unroll]
  unfold cycProj
  apply congrArg (fun M : Matrix (Fin (N + 1)) (Fin (N + 1)) LambdaField ↦ M i j)
  change unrollPhaseMatrix N (by omega) _ =
    mulMat N (signal S)⁻¹ * unrollPhaseMatrix N (by omega) S.L * mulMat N (jtSeries * signal S)
  apply unrollPhaseMatrix_gauged
  intro a b ha hb
  rw [hmod] at ha hb
  exact canonical_cyclic_inverse_head_cut S hS ha hb

/-- A complete-period cut needs no extra head data: the two phase seat counts are
equal by the trace of the two products of the padded inverse and heat matrix. -/
noncomputable def completeReading {N k : ℕ} (S : AnyStrip LambdaField (k + 1) jtSeries)
    (hN : N % (k + 1) = k) : Reading N jtSeries := by
  classical
  have hL := stripPhase_paddedInverse S
  have htr := Matrix.trace_mul_comm S.L (phaseMat (k + 1) jtSeries)
  rw [hL.trace_mul] at htr
  have hcard : (stripPhaseCols S).card = (stripPhaseRows S).card := by
    apply Nat.cast_injective (R := LambdaField)
    have hr : Matrix.trace (phaseMat (k + 1) jtSeries * S.L) = (stripPhaseRows S).card := by
      simp [Matrix.trace, Matrix.diag, hL.flags_right]
    rw [hr] at htr
    simpa only [map_natCast] using congrArg (constantCoeff (R := LambdaField)) htr
  refine readingOfRepeatedInverse N (by omega) S (unrollPhaseMatrix N (by omega) S.L)
    (unrollPhaseMatrix_isPaddedInverse hL ?_)
  rw [hN]
  have hfull (A : Finset (Fin (k + 1))) : cnt A k = A.card := by
    unfold cnt
    congr 1
    apply Finset.filter_true_of_mem
    intro j _
    have := j.isLt
    omega
  rw [hfull, hfull, hcard]

/-- Complete-period cuts read the same bilateral projection at every physical entry. -/
theorem completeReading_projection {N k : ℕ} (S : AnyStrip LambdaField (k + 1) jtSeries)
    (hN : N % (k + 1) = k) (i j : Fin (N + 1)) :
    (completeReading S hN).projection i j =
      matrixEntry (k + 1) (projection (by omega) S) i.val j.val := by
  rw [projection, cyclicMatrixStrip_entry, bilateralPhaseEntry_eq_unroll]
  unfold cycProj
  symm
  apply congrArg (fun M : Matrix (Fin (N + 1)) (Fin (N + 1)) LambdaField ↦ M i j)
  change unrollPhaseMatrix N (by omega) _ =
    mulMat N (signal S)⁻¹ * unrollPhaseMatrix N (by omega) S.L *
      mulMat N (jtSeries * signal S)
  apply unrollPhaseMatrix_gauged
  intro a b _ hb
  rw [hN] at hb
  have := b.isLt
  omega

/-- The Hall log readout of the original reading follows from its actual projections
on complete periods of arbitrarily large length. -/
theorem originalHallReadout {k : ℕ} (S : AnyStrip LambdaField (k + 1) jtSeries) :
    RiseJoin.OriginalHallReadout (matrixEntry (k + 1) (projection (by omega) S))
      jtSeries (signal S) := by
  apply RiseJoin.original_hall_of_finite_readings
  intro N
  let M := N * (k + 1) + k
  have hM : M % (k + 1) = k := by
    simpa only [Nat.add_sub_cancel] using full_cut (p := k + 1) (by omega) N
  have hNM : N ≤ M := by
    simpa only [Nat.add_sub_cancel] using covering_cut (p := k + 1) (by omega) N
  exact ⟨M, hNM, completeReading S hM, rfl, completeReading_projection S hM⟩

private theorem signal_ne (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries) :
    constantCoeff (signal S) ≠ 0 := by
  rw [signal, (canonical_signal_origin hp S).1]
  exact one_ne_zero

/-- Uncompensating the actual strip recovers the original cyclic projection at every depth. -/
theorem projection_eq_rightMul_compensated {k : ℕ}
    (S T : AnyStrip LambdaField (k + 1) jtSeries) :
    rightMul (cyclicMatrixStrip (k + 1) (by omega) (cyclicCompensatedMatrix S T))
        (cyclicReadingWeight S T) = projection (by omega) S := by
  let W := signal T * (jtSeries * signal S)
  have he : cyclicCompensatedMatrix S T * phaseMat (k + 1) W =
      cycProj S.L jtSeries (signal S) := by
    change phaseMat _ (signal S)⁻¹ * S.L * phaseMat _ (signal T)⁻¹ * phaseMat _ W = _
    rw [Matrix.mul_assoc (phaseMat _ (signal S)⁻¹ * S.L), ← phaseMat_mul,
      show (signal T)⁻¹ * W = jtSeries * signal S by
        dsimp [W]; rw [← mul_assoc, PowerSeries.inv_mul_cancel _ (signal_ne (by omega) T), one_mul]]
    rfl
  have hW : W = cyclicReadingWeight S T := by unfold W signal cyclicReadingWeight wOf; ring
  rw [← hW]
  funext y
  ext i
  let v : ℤ := 1 - (k + 1 : ℕ) + (i : ℤ)
  have read : depthEntry (k + 1)
      (rightMul (cyclicMatrixStrip (k + 1) (by omega) (cyclicCompensatedMatrix S T)) W) v y =
      depthEntry (k + 1) (projection (by omega) S) v y := by
    rw [projection, matrixEntry_cyclic_depth, ← he]
    simpa only [matrixEntry, sub_sub_cancel] using
      matrixEntry_rightMul_cyclic (by omega) (cyclicCompensatedMatrix S T) W y (y - v)
  have hv : (1 : ℤ) - (↑(k + 1 : ℕ) : ℤ) ≤ v := by unfold v; omega
  have hindex : (v - (1 - (↑(k + 1 : ℕ) : ℤ))).toNat = i := by unfold v; omega
  simpa only [depthEntry, ite_eq_left hv, hindex] using read

/-- Uncompensation preserves the fitted private period of the actual original reading. -/
theorem projection_period_of_compensated {k : ℕ}
    (S T : AnyStrip LambdaField (k + 1) jtSeries) {D : ℤ}
    (h : PrivatePeriodThrough (k + 1) g c D
      (cyclicMatrixStrip (k + 1) (by omega) (cyclicCompensatedMatrix S T))) :
    PrivatePeriodThrough (k + 1) g c D (projection (by omega) S) := by
  rw [← projection_eq_rightMul_compensated S T]
  exact h.rightMul _

private theorem private_shift {r d : ℤ} (hr : ¬ (g : ℤ) ∣ r) (hd : (g : ℤ) ∣ d) :
    ¬ (g : ℤ) ∣ r + d := fun h ↦ hr (by simpa using dvd_sub h hd)

/-- Equality of the repeating phase places its supplying first-period seat at an integer
multiple of the fitted period, even when the required shift is negative. -/
theorem supplier_shift {i j : ℕ} (hmod : j % c = i % c) :
    ∃ q : ℤ, (j : ℤ) = i + q * (c : ℤ) := by
  have h : (c : ℤ) ∣ (j : ℤ) - i := by
    rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, ← Int.natCast_emod, ← Int.natCast_emod,
      hmod, sub_self, Int.zero_emod]
  obtain ⟨q, hq⟩ := h
  exact ⟨q, by rw [mul_comm q]; omega⟩

/-- Simultaneous signed transport with a fixed fitted depth. Grid privacy survives the
whole orbit, not just the endpoints. -/
theorem translate_entry {A : Strip K} {D : ℤ} (h : PrivatePeriodThrough p g c D A)
    (hgc : g ∣ c) {r j : ℤ} (hr : ¬ (g : ℤ) ∣ r) (hfit : r - j ≤ D) (q : ℤ) :
    matrixEntry p A (r + q * c) (j + q * c) = matrixEntry p A r j := by
  have e : Function.Periodic (fun t : ℤ ↦ depthEntry p A (r - j) (r + t * c)) 1 := by
    intro t
    dsimp only
    rw [add_mul, one_mul, ← add_assoc]
    exact h _ hfit _ (private_shift hr (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hgc) t))
  have he := e.int_mul q 0
  have hs : (r + q * (c : ℤ)) - (j + q * (c : ℤ)) = r - j := by ring
  simpa [matrixEntry, hs] using he

private theorem cyclic_neg_cut (hp : 0 < p)
    (A : Matrix (Fin p) (Fin p) K⟦X⟧) {r j : ℤ} (hr : r < 0) (hj : 0 ≤ j) :
    bilateralPhaseEntry p hp A r j = 0 := by
  have hp' : 0 < (p : ℤ) := by omega
  have h0 : 0 ≤ j / (p : ℤ) := Int.ediv_nonneg hj hp'.le
  have h1 : r / (p : ℤ) < 0 := Int.ediv_lt_of_lt_mul hp' (by simpa using hr)
  simp [bilateralPhaseEntry, show ¬ j / (p : ℤ) ≤ r / (p : ℤ) by omega]

/-- Phase matrix of `(1-P) M_(1/u)`, applied to a raw input signal. -/
noncomputable def inputMatrix (S : AnyStrip LambdaField p jtSeries) :
    Matrix (Fin p) (Fin p) LambdaField⟦X⟧ :=
  (1 - cycProj S.L jtSeries (signal S)) * phaseMat p (signal S)⁻¹

/-- Phase matrix of `P M_(1/v)`, applied to a raw heat-output signal. -/
noncomputable def outputMatrix (S : AnyStrip LambdaField p jtSeries) :
    Matrix (Fin p) (Fin p) LambdaField⟦X⟧ :=
  cycProj S.L jtSeries (signal S) * phaseMat p (jtSeries * signal S)⁻¹

private theorem inputMatrix_eq (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries) :
    inputMatrix S = phaseMat p (signal S)⁻¹ * (1 - S.L * phaseMat p jtSeries) := by
  have h : phaseMat p (jtSeries * signal S) * phaseMat p (signal S)⁻¹ =
      phaseMat p jtSeries := by
    rw [← phaseMat_mul, mul_assoc, PowerSeries.mul_inv_cancel _ (signal_ne hp S), mul_one]
  simp only [inputMatrix, cycProj, sub_mul, one_mul, mul_sub, mul_one, Matrix.mul_assoc, h]

private theorem outputMatrix_eq (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries) :
    outputMatrix S = phaseMat p (signal S)⁻¹ * S.L := by
  have hV : constantCoeff (jtSeries * signal S) ≠ 0 := by
    rw [signal, (canonical_signal_origin hp S).2]
    exact one_ne_zero
  rw [outputMatrix, cycProj, Matrix.mul_assoc, ← phaseMat_mul,
    PowerSeries.mul_inv_cancel _ hV, phaseMat_one, mul_one]

private theorem cancel_amplitude (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries) :
    (signal S)⁻¹ * S.û = PowerSeries.C S.a⁻¹ := by
  have ha : PowerSeries.C S.a⁻¹ * signal S = S.û := by
    rw [signal, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (S.a_ne hp), map_one, one_mul]
  calc
    _ = (signal S)⁻¹ * (PowerSeries.C S.a⁻¹ * signal S) := by rw [ha]
    _ = PowerSeries.C S.a⁻¹ * ((signal S)⁻¹ * signal S) := by ring
    _ = _ := by rw [PowerSeries.inv_mul_cancel _ (signal_ne hp S), mul_one]

private theorem inputMatrix_neutral (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries)
    (s : Fin p) (hs : s ∈ stripPhaseCols S) :
    inputMatrix S *ᵥ Pi.single s 1 = 0 := by
  classical
  have supp (j : Fin p) (hj : j ∉ stripPhaseCols S) :
      (Pi.single s (1 : LambdaField⟦X⟧) : Fin p → LambdaField⟦X⟧) j = 0 := by
    apply Pi.single_eq_of_ne
    intro e
    subst j
    exact hj hs
  have hL : IsPaddedInverse (phaseMat p jtSeries) S.L (stripPhaseCols S) (stripPhaseRows S) := by
    cases S with
    | inp T => exact T.hL
    | out T => exact T.hL
  rw [inputMatrix_eq hp, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec, mulVec_eq_of_supp hL supp, sub_self, Matrix.mulVec_zero]

private theorem inputMatrix_restored (hp : 0 < p) (S : DominoStrip LambdaField p jtSeries) :
    inputMatrix (.inp S) *ᵥ Pi.single S.s 1 = phaseVec p (PowerSeries.C S.a⁻¹) := by
  classical
  rw [inputMatrix_eq hp, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec]
  have hs : phaseVec p (X ^ (S.s : ℕ) : LambdaField⟦X⟧) = Pi.single S.s 1 := by
    funext j
    simpa [phaseVec, Pi.single_apply] using (phase_X_pow (K := LambdaField) S.s j)
  change phaseMat p (signal (.inp S))⁻¹ *ᵥ
      (Pi.single S.s 1 - S.L *ᵥ (phaseMat p jtSeries *ᵥ Pi.single S.s 1)) = _
  rw [← hs, ← phaseVec_cycSig, ← phaseVec_mul]
  exact congrArg (phaseVec p) (cancel_amplitude hp (.inp S))

private theorem outputMatrix_neutral (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries)
    (s : Fin p) (hs : s ∉ stripPhaseRows S) :
    outputMatrix S *ᵥ Pi.single s 1 = 0 := by
  classical
  have hcol : S.L *ᵥ Pi.single s 1 = 0 := by
    rw [Matrix.mulVec_single_one]
    funext j
    cases S with
    | inp T => exact T.hL.col_eq_zero j s hs
    | out T => exact T.hL.col_eq_zero j s hs
  rw [outputMatrix_eq hp, ← Matrix.mulVec_mulVec, hcol, Matrix.mulVec_zero]

private theorem outputMatrix_restored (hp : 0 < p) (S : DominoStripOut LambdaField p jtSeries) :
    outputMatrix (.out S) *ᵥ Pi.single S.r 1 = phaseVec p (PowerSeries.C S.a⁻¹) := by
  classical
  rw [outputMatrix_eq hp, ← Matrix.mulVec_mulVec]
  change phaseMat p (signal (.out S))⁻¹ *ᵥ (S.L *ᵥ Pi.single S.r 1) = _
  rw [← phaseVec_cycSigOut, ← phaseVec_mul]
  exact congrArg (phaseVec p) (cancel_amplitude hp (.out S))

/-- A supplied first-period column is read without a preceding block of inputs. -/
private theorem first_period_column (hp : 0 < p) (A : Matrix (Fin p) (Fin p) K⟦X⟧)
    (s : Fin p) (f : K⟦X⟧) (h : A *ᵥ Pi.single s 1 = phaseVec p f) (r : ℕ) :
    bilateralPhaseEntry p hp A r s.val = coeff r f := by
  classical
  let i : Fin p := ⟨r % p, Nat.mod_lt _ hp⟩
  have hcol : A i s = phase p f i.val := by
    have e := congrFun h i
    simpa only [Matrix.mulVec_single_one, Matrix.col_apply, phaseVec] using e
  have hi : integerPhase p hp (r : ℤ) = i := by
    apply Fin.ext
    simp only [integerPhase, i, ← Int.natCast_emod, Int.toNat_natCast]
  have hs : integerPhase p hp (s.val : ℤ) = s := by
    apply Fin.ext
    simp only [integerPhase, ← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt s.isLt]
  have hdeg : r / p * p + i.val = r := by
    dsimp [i]
    simpa only [Nat.mul_comm] using Nat.div_add_mod r p
  unfold bilateralPhaseEntry
  rw [hi, hs, ← Int.natCast_ediv, ← Int.natCast_ediv, Nat.div_eq_of_lt s.isLt, Nat.cast_zero,
    ite_eq_left (Int.natCast_nonneg _), sub_zero, Int.toNat_natCast, hcol, coeff_phase, hdeg]

private theorem phaseVec_zero : phaseVec p (0 : K⟦X⟧) = 0 := by
  funext j
  ext n
  simp only [phaseVec, coeff_phase, map_zero, Pi.zero_apply]

private theorem input_supplier (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries)
    (s : Fin p) (hs : s ∈ inputSeats S) (r : ℤ) (hr : r ≠ 0) :
    bilateralPhaseEntry p hp (inputMatrix S) r s.val = 0 := by
  by_cases hneg : r < 0
  · exact cyclic_neg_cut hp _ hneg (by omega)
  have he : (r.toNat : ℤ) = r := Int.toNat_of_nonneg (by omega)
  have hn : r.toNat ≠ 0 := by omega
  rw [← he]
  by_cases hneutral : s ∈ stripPhaseCols S
  · have e : inputMatrix S *ᵥ Pi.single s 1 = phaseVec p 0 := by
      rw [inputMatrix_neutral hp S s hneutral, phaseVec_zero]
    rw [first_period_column hp _ s _ e, map_zero]
  cases S with
  | out T => exact False.elim (hneutral hs)
  | inp T =>
    have hh : s = T.s := (Finset.mem_insert.mp hs).resolve_right hneutral
    subst s
    rw [first_period_column hp _ T.s _ (inputMatrix_restored hp T), coeff_C_of_ne_zero hn]

private theorem output_supplier (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries)
    (s : Fin p) (hs : s ∈ outputSeats S) (r : ℤ) (hr : r ≠ 0) :
    bilateralPhaseEntry p hp (outputMatrix S) r s.val = 0 := by
  by_cases hneg : r < 0
  · exact cyclic_neg_cut hp _ hneg (by omega)
  have he : (r.toNat : ℤ) = r := Int.toNat_of_nonneg (by omega)
  have hn : r.toNat ≠ 0 := by omega
  rw [← he]
  by_cases hneutral : s ∉ stripPhaseRows S
  · have e : outputMatrix S *ᵥ Pi.single s 1 = phaseVec p 0 := by
      rw [outputMatrix_neutral hp S s hneutral, phaseVec_zero]
    rw [first_period_column hp _ s _ e, map_zero]
  cases S with
  | inp T => exact False.elim (hneutral (Finset.mem_compl.mp hs))
  | out T =>
    have hh : s = T.r := (Finset.mem_insert.mp hs).resolve_right
      (fun h ↦ hneutral (Finset.mem_compl.mp h))
    subst s
    rw [first_period_column hp _ T.r _ (outputMatrix_restored hp T), coeff_C_of_ne_zero hn]

private theorem phaseMat_bilateral (hp : 0 < p) (W : K⟦X⟧) (r j : ℤ) :
    bilateralPhaseEntry p hp (phaseMat p W) r j =
      if j ≤ r then coeff (r - j).toNat W else 0 := by
  obtain ⟨n, hr, hj⟩ := nonnegative_block_shift hp r j
  let a := (r + n * (p : ℤ)).toNat
  let b := (j + n * (p : ℤ)).toNat
  let N := max a b
  let ai : Fin (N + 1) := ⟨a, by dsimp [N]; omega⟩
  let bi : Fin (N + 1) := ⟨b, by dsimp [N]; omega⟩
  have ha : (ai.val : ℤ) = r + n * (p : ℤ) := Int.toNat_of_nonneg hr
  have hb : (bi.val : ℤ) = j + n * (p : ℤ) := Int.toNat_of_nonneg hj
  have he := bilateralPhaseEntry_eq_unroll hp (phaseMat p W) ai bi
  rw [ha, hb, bilateralPhaseEntry_shift, unrollPhaseMat_eq_mulMat, mulMat_apply] at he
  rw [he]
  have horder : bi.val ≤ ai.val ↔ j ≤ r := by omega
  have hdiff : ai.val - bi.val = (r - j).toNat := by omega
  simp only [horder, hdiff]

private theorem phase_sub_entry (hp : 0 < p) (A B : Matrix (Fin p) (Fin p) K⟦X⟧) (r j : ℤ) :
    bilateralPhaseEntry p hp (A - B) r j =
      bilateralPhaseEntry p hp A r j - bilateralPhaseEntry p hp B r j := by
  unfold bilateralPhaseEntry
  split_ifs <;> simp

private theorem complement_period (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries)
    {D : ℤ} (h : PrivatePeriodThrough p g c D (projection hp S)) :
    PrivatePeriodThrough p g c D
      (cyclicMatrixStrip p hp (1 - cycProj S.L jtSeries (signal S))) := by
  intro v hv r hr
  rw [matrixEntry_cyclic_depth, matrixEntry_cyclic_depth, phase_sub_entry, phase_sub_entry,
    ← phaseMat_one (p := p), phaseMat_bilateral, phaseMat_bilateral]
  have he := h v hv r hr
  rw [projection, matrixEntry_cyclic_depth, matrixEntry_cyclic_depth] at he
  simp only [he, sub_sub_cancel, show r + (c : ℤ) - v ≤ r + (c : ℤ) ↔ r - v ≤ r by omega]

private theorem transport_supplier (hp : 0 < p) (hgc : g ∣ c)
    (A : Matrix (Fin p) (Fin p) K⟦X⟧) (W : K⟦X⟧)
    (h : PrivatePeriodThrough p g c ((c : ℤ) - 1) (cyclicMatrixStrip p hp A))
    {i k : ℕ} (hi : ¬ g ∣ i) (hfit : i < k + c)
    (s : Fin p) (hs : s.val % c = k % c)
    (supplier : ∀ r : ℤ, r ≠ 0 → bilateralPhaseEntry p hp (A * phaseMat p W) r s.val = 0) :
    bilateralPhaseEntry p hp (A * phaseMat p W) i k = 0 := by
  obtain ⟨q, hq⟩ := supplier_shift hs
  have hiZ : ¬ (g : ℤ) ∣ (i : ℤ) := fun e ↦ hi (Int.natCast_dvd_natCast.mp e)
  have hshift := translate_entry (h.rightMul W) hgc hiZ
    (show (i : ℤ) - k ≤ (c : ℤ) - 1 by omega) q
  rw [matrixEntry_rightMul_cyclic, matrixEntry_rightMul_cyclic, ← hq] at hshift
  have hpriv := private_shift hiZ
    (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hgc) q)
  exact hshift.symm.trans (supplier _ (fun hz ↦ hpriv (hz ▸ dvd_zero _)))

/-- On a private output with `i - k ≤ c - 1`, an occupied input of the repeated union
has zero complementary projected response. The first-period supplier may be restored. -/
theorem input_seat_response (hp : 0 < p) (hc : 0 < c) (hgc : g ∣ c)
    (S : AnyStrip LambdaField p jtSeries)
    (h : PrivatePeriodThrough p g c ((c : ℤ) - 1) (projection hp S))
    {i k : ℕ} (hi : ¬ g ∣ i) (hfit : i < k + c)
    (hk : unionY hc S ⟨k % c, Nat.mod_lt _ hc⟩ = true) :
    bilateralPhaseEntry p hp (inputMatrix S) i k = 0 := by
  obtain ⟨s, hs, hmod⟩ := reduceMask_eq_true.mp hk
  exact transport_supplier hp hgc _ (signal S)⁻¹ (complement_period hp S h)
    hi hfit s hmod (fun r hr ↦ input_supplier hp S s hs r hr)

/-- On the same fitted horizon an occupied heat-output seat has zero projected response. -/
theorem output_seat_response (hp : 0 < p) (hc : 0 < c) (hgc : g ∣ c)
    (S : AnyStrip LambdaField p jtSeries)
    (h : PrivatePeriodThrough p g c ((c : ℤ) - 1) (projection hp S))
    {i k : ℕ} (hi : ¬ g ∣ i) (hfit : i < k + c)
    (hk : unionX hc S ⟨k % c, Nat.mod_lt _ hc⟩ = true) :
    bilateralPhaseEntry p hp (outputMatrix S) i k = 0 := by
  obtain ⟨s, hs, hmod⟩ := reduceMask_eq_true.mp hk
  exact transport_supplier hp hgc _ (jtSeries * signal S)⁻¹ h hi hfit s hmod
    (fun r hr ↦ output_supplier hp S s hs r hr)

/-- At the physical restored input, the entire complementary response is the scalar
inverse amplitude, supported at row zero. -/
theorem input_restoration_readout (hp : 0 < p) (S : DominoStrip LambdaField p jtSeries)
    (i : ℕ) :
    bilateralPhaseEntry p hp (inputMatrix (.inp S)) i S.s.val =
      coeff i (PowerSeries.C S.a⁻¹) :=
  first_period_column hp _ S.s _ (inputMatrix_restored hp S) i

/-- At the physical restored output, the entire projected response is the scalar
inverse amplitude, supported at row zero. -/
theorem output_restoration_readout (hp : 0 < p) (S : DominoStripOut LambdaField p jtSeries)
    (i : ℕ) :
    bilateralPhaseEntry p hp (outputMatrix (.out S)) i S.r.val =
      coeff i (PowerSeries.C S.a⁻¹) :=
  first_period_column hp _ S.r _ (outputMatrix_restored hp S) i

private theorem coeff_cycApply_full {N : ℕ} (hp : 0 < p) (hN : N % p = p - 1)
    (A : Matrix (Fin p) (Fin p) K⟦X⟧) (f : K⟦X⟧) (i : Fin (N + 1)) :
    coeff i.val (cycApply A f) = (unrollPhaseMatrix N hp A *ᵥ coeffVec N f) i := by
  let s : Fin p := ⟨0, hp⟩
  have hv : (A * phaseMat p f) *ᵥ Pi.single s 1 = phaseVec p (cycApply A f) := by
    rw [← phase_zero_one hp, ← Matrix.mulVec_mulVec, ← phaseVec_mul, mul_one, phaseVec_cycApply]
  have hr := (first_period_column hp _ s (cycApply A f) hv i.val).symm
  change coeff i.val (cycApply A f) = bilateralPhaseEntry p hp (A * phaseMat p f) i.val 0 at hr
  rw [hr, show (0 : ℤ) = ((0 : Fin (N + 1)).val : ℤ) from rfl,
    bilateralPhaseEntry_eq_unroll hp _ i 0, unroll_mul_full hp hN, unrollPhaseMat_eq_mulMat,
    Matrix.mul_apply]
  simp only [mulMat_apply_zero, Matrix.mulVec, dotProduct]

private theorem response_of_supported_signal (hp : 0 < p) (hc : 0 < c)
    (A : Matrix (Fin p) (Fin p) K⟦X⟧) (Y : Fin c → Bool) (f : K⟦X⟧) {r i : ℕ}
    (hfit : i < r + c) (hstart : ∀ n < r, coeff n f = 0)
    (hmask : ∀ n, Y ⟨n % c, Nat.mod_lt _ hc⟩ = false → coeff n f = 0)
    (hseat : ∀ n, i < n + c → Y ⟨n % c, Nat.mod_lt _ hc⟩ = true →
      bilateralPhaseEntry p hp A i n = 0) :
    coeff i (cycApply A f) = 0 := by
  let N := (i + 1) * p + (p - 1)
  have hN : N % p = p - 1 := full_cut hp _
  have hi : i < N + 1 := by have := covering_cut hp (i + 1); omega
  rw [coeff_cycApply_full hp hN A f (⟨i, hi⟩ : Fin (N + 1)), Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j.val < r
  · rw [coeffVec_apply, hstart _ hj, mul_zero]
  cases hb : Y ⟨j.val % c, Nat.mod_lt _ hc⟩
  · rw [coeffVec_apply, hmask _ hb, mul_zero]
  · rw [← bilateralPhaseEntry_eq_unroll, hseat j.val (by omega) hb, zero_mul]

/-- Both responses vanish separately for an actual solution of the canonical repeated union.
The bound is measured from the solution's physical start, not from the origin. -/
theorem union_responses (hp : 0 < p) (hc : 0 < c) (hgc : g ∣ c)
    (S : AnyStrip LambdaField p jtSeries)
    (h : PrivatePeriodThrough p g c ((c : ℤ) - 1) (projection hp S))
    {f : LambdaField⟦X⟧} {r i : ℕ}
    (hunion : RiseJoin.ObeysUnion hc (unionX hc S) (unionY hc S) jtSeries f)
    (hstart : ∀ n < r, coeff n f = 0) (hi : ¬ g ∣ i) (hfit : i < r + c) :
    coeff i (cycApply (inputMatrix S) f) = 0 ∧
      coeff i (cycApply (outputMatrix S) (jtSeries * f)) = 0 := by
  have hheat (n : ℕ) (hn : n < r) : coeff n (jtSeries * f) = 0 := by
    simpa only [mul_zero, map_zero] using
      coeff_mul_congr_lt (f := jtSeries) (f' := jtSeries) (g := f) (g' := 0)
        (fun _ _ ↦ rfl) (fun m hm ↦ (hstart m hm).trans (map_zero _).symm) n hn
  exact ⟨response_of_supported_signal hp hc _ _ _ hfit hstart hunion.1
      (fun _ hk hm ↦ input_seat_response hp hc hgc S h hi hk hm),
    response_of_supported_signal hp hc _ _ _ hfit hheat hunion.2
      (fun _ hk hm ↦ output_seat_response hp hc hgc S h hi hk hm)⟩

/-- Under any coefficient derivation the two raw differentiated signals keep their
own masks and their starting bound. They need not solve the same homogeneous heat equation. -/
theorem union_derivative_responses (hp : 0 < p) (hc : 0 < c) (hgc : g ∣ c)
    (S : AnyStrip LambdaField p jtSeries)
    (h : PrivatePeriodThrough p g c ((c : ℤ) - 1) (projection hp S))
    (D : DerOn LambdaField) {f : LambdaField⟦X⟧} {r i : ℕ}
    (hunion : RiseJoin.ObeysUnion hc (unionX hc S) (unionY hc S) jtSeries f)
    (hstart : StartsAt r f) (hi : ¬ g ∣ i) (hfit : i < r + c) :
    coeff i (cycApply (inputMatrix S) (serD D f)) = 0 ∧
      coeff i (cycApply (outputMatrix S) (serD D (jtSeries * f))) = 0 := by
  have start_deriv {a : LambdaField⟦X⟧} (ha : StartsAt r a) : StartsAt r (serD D a) := by
    intro n hn
    rw [coeff_serD, ha n hn, map_zero]
  have heat_start : StartsAt r (jtSeries * f) := by
    simpa only [zero_add] using StartsAt.mul (fun n hn ↦ by omega : StartsAt 0 jtSeries) hstart
  exact ⟨response_of_supported_signal hp hc _ _ _ hfit (start_deriv hstart)
      (fun n hn ↦ by rw [coeff_serD, hunion.1 n hn, map_zero])
      (fun _ hk hm ↦ input_seat_response hp hc hgc S h hi hk hm),
    response_of_supported_signal hp hc _ _ _ hfit (start_deriv heat_start)
      (fun n hn ↦ by rw [coeff_serD, hunion.2 n hn, map_zero])
      (fun _ hk hm ↦ output_seat_response hp hc hgc S h hi hk hm)⟩

private theorem coeff_response_sum (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries)
    (f : LambdaField⟦X⟧) (i : ℕ) :
    coeff i ((signal S)⁻¹ * f) =
      coeff i (cycApply (inputMatrix S) f) +
      coeff i (cycApply (outputMatrix S) (jtSeries * f)) := by
  have hsum : inputMatrix S + outputMatrix S * phaseMat p jtSeries =
      phaseMat p (signal S)⁻¹ := by
    rw [inputMatrix_eq hp, outputMatrix_eq hp, mul_sub, mul_one, Matrix.mul_assoc, sub_add_cancel]
  have hv : phaseVec p ((signal S)⁻¹ * f) =
      phaseVec p (cycApply (inputMatrix S) f) +
      phaseVec p (cycApply (outputMatrix S) (jtSeries * f)) := by
    rw [phaseVec_mul, ← hsum, Matrix.add_mulVec, phaseVec_cycApply, phaseVec_cycApply,
      ← Matrix.mulVec_mulVec, ← phaseVec_mul]
  let j : Fin p := ⟨i % p, Nat.mod_lt _ hp⟩
  have he := congrArg (coeff (i / p)) (congrFun hv j)
  simp only [Pi.add_apply, phaseVec, map_add, coeff_phase] at he
  have hi : i / p * p + j.val = i := by
    dsimp [j]
    simpa only [Nat.mul_comm] using Nat.div_add_mod i p
  rwa [hi] at he

/-- The quotient of any solution starting at `r` by the actual input is supported on
the grid through row `r+c-1`. -/
theorem quotient_vanishes (hp : 0 < p) (hc : 0 < c) (hgc : g ∣ c)
    (S : AnyStrip LambdaField p jtSeries)
    (h : PrivatePeriodThrough p g c ((c : ℤ) - 1) (projection hp S))
    {f : LambdaField⟦X⟧} {r i : ℕ}
    (hunion : RiseJoin.ObeysUnion hc (unionX hc S) (unionY hc S) jtSeries f)
    (hstart : ∀ n < r, coeff n f = 0) (hi : ¬ g ∣ i) (hfit : i < r + c) :
    coeff i ((signal S)⁻¹ * f) = 0 := by
  obtain ⟨hI, hO⟩ := union_responses hp hc hgc S h hunion hstart hi hfit
  rw [coeff_response_sum hp S, hI, hO, add_zero]

/-- A solved start with nonzero leading coefficient is on the grid, and its unshifted
quotient has no private coefficients through the first period. -/
theorem placed_quotient_support (hp : 0 < p) (hc : 0 < c) (hgc : g ∣ c)
    (S : AnyStrip LambdaField p jtSeries)
    (h : PrivatePeriodThrough p g c ((c : ℤ) - 1) (projection hp S))
    (f : LambdaField⟦X⟧) {r : ℕ} (hf : constantCoeff f ≠ 0)
    (hunion : RiseJoin.ObeysUnion hc (unionX hc S) (unionY hc S) jtSeries (X ^ r * f)) :
    g ∣ r ∧ ∀ n < c, ¬ g ∣ n → coeff n (f * (signal S)⁻¹) = 0 := by
  have hstart (n : ℕ) (hn : n < r) : coeff n (X ^ r * f) = 0 := by
    rw [coeff_X_pow_mul', ite_eq_right (by omega)]
  have hq (i : ℕ) (hi : ¬ g ∣ i) (hfit : i < r + c) :
      coeff i (X ^ r * (f * (signal S)⁻¹)) = 0 := by
    rw [show X ^ r * (f * (signal S)⁻¹) = (signal S)⁻¹ * (X ^ r * f) by ring]
    exact quotient_vanishes hp hc hgc S h hunion hstart hi hfit
  have hr : g ∣ r := by
    by_contra hnot
    have he := hq r hnot (by omega)
    rw [coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff, map_mul]
      at he
    exact (mul_ne_zero hf (by simpa using signal_ne hp S)) he
  refine ⟨hr, fun n hn hng ↦ ?_⟩
  have he := hq (r + n) (fun hz ↦ hng (by simpa using Nat.dvd_sub hz hr)) (by omega)
  rwa [coeff_X_pow_mul', ite_eq_left (by omega), Nat.add_sub_cancel_left] at he

private theorem Through.apply_full {N : ℕ} (hp : 0 < p) (hN : N % p = p - 1)
    (A : Matrix (Fin p) (Fin p) K⟦X⟧) {f f' : K⟦X⟧} (h : Through N f f') :
    Through N (cycApply A f) (cycApply A f') := by
  intro i hi
  let ii : Fin (N + 1) := ⟨i, by omega⟩
  exact (coeff_cycApply_full hp hN A f ii).trans (by
    rw [coeffVec_ext h, ← coeff_cycApply_full hp hN A f' ii])

private theorem cycApply_phase_product (hp : 0 < p)
    (A : Matrix (Fin p) (Fin p) K⟦X⟧) (u v : K⟦X⟧) :
    cycApply (A * phaseMat p u) v = cycApply A (u * v) := by
  apply phaseVec_injective hp
  rw [phaseVec_cycApply, phaseVec_cycApply, phaseVec_mul, Matrix.mulVec_mulVec]

private theorem cycApply_add_signal (hp : 0 < p)
    (A : Matrix (Fin p) (Fin p) K⟦X⟧) (u v : K⟦X⟧) :
    cycApply A (u + v) = cycApply A u + cycApply A v := by
  have hv (a b : K⟦X⟧) : phaseVec p (a + b) = phaseVec p a + phaseVec p b := by
    funext j
    ext n
    simp only [phaseVec, Pi.add_apply, coeff_phase, map_add]
  apply phaseVec_injective hp
  rw [phaseVec_cycApply, hv u v, hv, phaseVec_cycApply, phaseVec_cycApply, Matrix.mulVec_add]

private theorem output_on_gauged (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries)
    (x : LambdaField⟦X⟧) :
    cycApply (outputMatrix S) ((jtSeries * signal S) * x) =
      cycApply (cycProj S.L jtSeries (signal S)) x := by
  have hconst : constantCoeff (jtSeries * signal S) ≠ 0 := by
    rw [signal, (canonical_signal_origin hp S).2]
    exact one_ne_zero
  rw [← cycApply_phase_product hp, outputMatrix, Matrix.mul_assoc, ← phaseMat_mul,
    PowerSeries.inv_mul_cancel _ hconst, phaseMat_one, mul_one]

private theorem log_readout_full {N k : ℕ} (S : AnyStrip LambdaField (k + 1) jtSeries)
    (hN : N % (k + 1) = k) (D : DerOn LambdaField) (f : LambdaField⟦X⟧)
    (hD : Through N (serD D jtSeries) (jtSeries * f)) :
    Through N ((signal S)⁻¹ * serD D (signal S))
      (-cycApply (cycProj S.L jtSeries (signal S)) f + PowerSeries.C (D S.a / S.a)) := by
  let F := completeReading S hN
  have hP : F.projection = unrollPhaseMatrix N (by omega) (cycProj S.L jtSeries (signal S)) := by
    ext i j
    rw [show F.projection i j = _ from completeReading_projection S hN i j,
      projection, cyclicMatrixStrip_entry, bilateralPhaseEntry_eq_unroll]
  have hl := neutral_log_derivative D F.padded F.mask hD
  intro i hi
  let ii : Fin (N + 1) := ⟨i, by omega⟩
  have hr : coeff i (neutralResponse F.inverse jtSeries F.signal f) =
      coeff i (cycApply (cycProj S.L jtSeries (signal S)) f) := by
    rw [neutralResponse, coeff_ofVec_of_lt _ ii.isLt, coeff_cycApply_full (by omega)
      (show N % (k + 1) = k + 1 - 1 by simpa only [Nat.add_sub_cancel] using hN) _ _ ii]
    change (F.projection *ᵥ coeffVec N f) ii = _
    rw [hP]
  have he := hl i hi
  change coeff i ((signal S)⁻¹ * serD D (signal S)) =
    coeff i (-neutralResponse F.inverse jtSeries F.signal f + PowerSeries.C (D S.a / S.a)) at he
  simpa only [map_add, map_neg, hr] using he

/-- The first placed commutator vanishes at fitted private rows for every positive Hall
pulse. This uses the differentiated mask responses, rather than assuming row equality
with any rotated projection. -/
theorem positive_pulse_commutator {k : ℕ} (hc : 0 < c) (hgc : g ∣ c)
    (S : AnyStrip LambdaField (k + 1) jtSeries)
    (h : PrivatePeriodThrough (k + 1) g c ((c : ℤ) - 1) (projection (by omega) S))
    {f : LambdaField⟦X⟧} {r i j : ℕ} (hj : 0 < j)
    (hunion : RiseJoin.ObeysUnion hc (unionX hc S) (unionY hc S) jtSeries f)
    (hstart : StartsAt r f) (hi : ¬ g ∣ i) (hfit : i < r + c) :
    let b := (signal S)⁻¹ * f
    let A := cycProj S.L jtSeries (signal S)
    coeff i (b * cycApply A (X ^ j)) = coeff i (cycApply A (b * X ^ j)) := by
  dsimp only
  let p := k + 1
  have hp : 0 < p := by dsimp [p]; omega
  let N := (i + j) * p + (p - 1)
  have hN : N % p = p - 1 := full_cut hp _
  have hB : i + j ≤ N := covering_cut hp (i + j)
  let jj : Fin (N + 1) := ⟨j, by omega⟩
  obtain ⟨D, hHall⟩ := exists_full_hall_variation jj (fun e ↦ hj.ne' (congrArg Fin.val e))
  let u := signal S
  let b := u⁻¹ * f
  let e : LambdaField⟦X⟧ := X ^ j
  let A := cycProj S.L jtSeries u
  let a := PowerSeries.C (D S.a / S.a)
  have hD : Through N (serD D jtSeries) (jtSeries * e) := hHall
  have hlog : Through N (u⁻¹ * serD D u) (-cycApply A e + a) :=
    log_readout_full S (by simpa only [p, Nat.add_sub_cancel] using hN) D e hD
  have hb : coeff i b = 0 := quotient_vanishes hp hc hgc S h hunion hstart hi hfit
  have hDb : coeff i (serD D b) = 0 := by rw [coeff_serD, hb, map_zero]
  obtain ⟨hI, hO⟩ := union_derivative_responses hp hc hgc S h D hunion hstart hi hfit
  have h1 : Through N (serD D b) (u⁻¹ * serD D f + b * cycApply A e - a * b) := by
    have hd : serD D b = u⁻¹ * serD D f - b * (u⁻¹ * serD D u) := by
      dsimp only [b]
      rw [serD_mul, serD_inv D (signal_ne hp S)]
      ring
    exact (Through.of_eq hd).trans (((Through.refl _).sub ((Through.refl b).mul hlog)).trans
      (Through.of_eq (by ring)))
  have h2 : Through N (serD D (jtSeries * f)) ((jtSeries * u) * (b * e) +
      jtSeries * serD D f) := by
    rw [serD_mul]
    refine ((hD.mul (Through.refl f)).add (Through.refl _)).trans (Through.of_eq ?_)
    dsimp only [b]
    rw [show jtSeries * u * (u⁻¹ * f * e) = jtSeries * e * f by
      calc
        _ = (jtSeries * e * f) * (u * u⁻¹) := by ring
        _ = _ := by rw [PowerSeries.mul_inv_cancel _ (signal_ne hp S), mul_one]]
  have he2 := Through.apply_full hp hN (outputMatrix S) h2 i (by omega)
  rw [hO, cycApply_add_signal hp, output_on_gauged hp S, map_add] at he2
  have he3 := coeff_response_sum hp S (serD D f) i
  rw [hI, zero_add] at he3
  have he1 := h1 i (by omega)
  rw [hDb, map_sub, map_add, coeff_C_mul, hb, mul_zero, sub_zero, he3] at he1
  change coeff i (b * cycApply A e) = coeff i (cycApply A (b * e))
  linear_combination he2 - he1

private theorem phase_scale_zero {i p : ℕ} {a : LambdaField} {f : LambdaField⟦X⟧}
    (h : phase p f i = 0) : phase p (PowerSeries.C a * f) i = 0 := by
  ext n
  have he := congrArg (coeff n) h
  rw [coeff_phase, map_zero] at he
  rw [coeff_phase, coeff_C_mul, he, mul_zero, map_zero]

/-- The original projection's unit column is a scalar, with the two possible values
distinguished by the actual kind of restoration. -/
theorem projection_unit_scalar (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries) :
    cycApply (cycProj S.L jtSeries (signal S)) 1 = PowerSeries.C (if S.isInp then 0 else 1) := by
  apply phaseVec_injective hp
  rw [phaseVec_cycApply, phaseMat_cycProj_one]
  cases S with
  | inp T =>
    have hz : T.L *ᵥ (phaseMat p jtSeries *ᵥ phaseVec p (signal (.inp T))) = 0 := by
      rw [← phaseVec_mul]
      calc
        _ = T.L *ᵥ 0 := by
          apply mulVec_congr_of_rows T.hL.col_eq_zero
          intro i hi
          have h := phase_scale_zero (a := T.a) ((cyclic_input_masks T.hL T.s).2 i hi)
          change phase p (jtSeries * (PowerSeries.C T.a * T.û)) i.val = 0
          rw [show jtSeries * (PowerSeries.C T.a * T.û) =
            PowerSeries.C T.a * (jtSeries * T.û) by ring]
          exact h
        _ = _ := Matrix.mulVec_zero _
    simp [AnyStrip.L, AnyStrip.isInp, hz, phaseVec_zero]
  | out T =>
    have hs (i : Fin p) (hi : i ∉ T.C) : phaseVec p (signal (.out T)) i = 0 :=
      phase_scale_zero ((cyclic_output_masks T.hL T.r).1 i hi)
    simp only [AnyStrip.L, AnyStrip.isInp, Bool.false_eq_true, ite_false, map_one]
    rw [mulVec_eq_of_supp T.hL hs, ← phaseVec_mul, PowerSeries.inv_mul_cancel _ (signal_ne hp _)]

/-- The unit pulse satisfies the same fitted commutator identity without Hall differentiation. -/
theorem unit_pulse_commutator (hp : 0 < p) (hc : 0 < c) (hgc : g ∣ c)
    (S : AnyStrip LambdaField p jtSeries)
    (h : PrivatePeriodThrough p g c ((c : ℤ) - 1) (projection hp S))
    {f : LambdaField⟦X⟧} {r i : ℕ}
    (hunion : RiseJoin.ObeysUnion hc (unionX hc S) (unionY hc S) jtSeries f)
    (hstart : StartsAt r f) (hi : ¬ g ∣ i) (hfit : i < r + c) :
    let b := (signal S)⁻¹ * f
    let A := cycProj S.L jtSeries (signal S)
    coeff i (b * cycApply A 1) = coeff i (cycApply A b) := by
  dsimp only
  have hb := quotient_vanishes hp hc hgc S h hunion hstart hi hfit
  have ho := (union_responses hp hc hgc S h hunion hstart hi hfit).2
  have he := output_on_gauged hp S ((signal S)⁻¹ * f)
  rw [mul_assoc jtSeries (signal S), ← mul_assoc (signal S),
    PowerSeries.mul_inv_cancel _ (signal_ne hp S), one_mul] at he
  rw [projection_unit_scalar hp S, mul_comm _ (PowerSeries.C _), coeff_C_mul, hb, mul_zero,
    ← he, ho]

private theorem coeff_cycApply_pow (hp : 0 < p) (A : Matrix (Fin p) (Fin p) K⟦X⟧)
    (i j : ℕ) : coeff i (cycApply A (X ^ j)) = bilateralPhaseEntry p hp A i j := by
  let N := (i + j) * p + (p - 1)
  have hN : N % p = p - 1 := full_cut hp _
  have hB : i + j ≤ N := covering_cut hp (i + j)
  let ii : Fin (N + 1) := ⟨i, by omega⟩
  let jj : Fin (N + 1) := ⟨j, by omega⟩
  change coeff ii.val (cycApply A (X ^ jj.val)) = bilateralPhaseEntry p hp A ii.val jj.val
  rw [coeff_cycApply_full hp hN A _ ii, coeffVec_X_pow, Matrix.mulVec_single_one,
    Matrix.col_apply, bilateralPhaseEntry_eq_unroll]

private theorem coeff_mul_cycApply_pow (hp : 0 < p) (A : Matrix (Fin p) (Fin p) K⟦X⟧)
    (G : K⟦X⟧) (y j B : ℕ) (hB : y < B) :
    coeff y (G * cycApply A (X ^ j)) =
      ∑ n ∈ Finset.range B, coeff n G * bilateralPhaseEntry p hp A ((y : ℤ) - n) j := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  trans (∑ n ∈ Finset.range (y + 1), coeff n G * bilateralPhaseEntry p hp A ((y : ℤ) - n) j)
  · apply Finset.sum_congr rfl
    intro n hn
    have hn' := Finset.mem_range.mp hn
    rw [coeff_cycApply_pow, Nat.cast_sub (by omega)]
  · apply Finset.sum_subset (Finset.range_mono (by omega))
    intro n _ hn
    simp only [Finset.mem_range] at hn
    rw [cyclic_neg_cut hp _ (by omega) (by omega), mul_zero]

private theorem coeff_cycApply_mul_pow (hp : 0 < p) (A : Matrix (Fin p) (Fin p) K⟦X⟧)
    (G : K⟦X⟧) (y r j B : ℕ) (hB : y + p ≤ B) :
    coeff (r + y) (cycApply A (G * X ^ (r + j))) =
      ∑ n ∈ Finset.range B, coeff n G *
        bilateralPhaseEntry p hp A (r + y : ℕ) ((r + j : ℕ) + (n : ℤ)) := by
  rw [← cycApply_phase_product hp, coeff_cycApply_pow hp, ← matrixEntry_rightMul_cyclic hp]
  by_cases hd : (1 : ℤ) - p ≤ ((r + y : ℕ) : ℤ) - (r + j : ℕ)
  · rw [matrixEntry_rightMul p _ _ hd]
    trans (∑ n ∈ Finset.range ((((r + y : ℕ) : ℤ) - (r + j : ℕ) -
        (1 - (p : ℤ))).toNat + 1), coeff n G *
        bilateralPhaseEntry p hp A (r + y : ℕ) ((r + j : ℕ) + (n : ℤ)))
    · simp only [cyclicMatrixStrip_entry, mul_comm]
    · apply Finset.sum_subset (Finset.range_mono (by omega))
      intro n _ hn
      rw [bilateralPhaseEntry_upperBand _ _ _ _ _ (by
        simp only [Finset.mem_range] at hn; omega), mul_zero]
  · rw [matrixEntry, depthEntry, ite_eq_right hd]
    symm
    apply Finset.sum_eq_zero
    intro n _
    rw [bilateralPhaseEntry_upperBand _ _ _ _ _ (by omega), mul_zero]

/-- The two actual private pulse identities give the finite `eq:rise-increment`
for any solved placed signal with nonzero leading coefficient. -/
theorem placedIncrement {k : ℕ} (hc : 0 < c) (hgc : g ∣ c)
    (S : AnyStrip LambdaField (k + 1) jtSeries)
    (h : PrivatePeriodThrough (k + 1) g c ((c : ℤ) - 1) (projection (by omega) S))
    (f : LambdaField⟦X⟧) {r : ℕ} (hf : constantCoeff f ≠ 0)
    (hunion : RiseJoin.ObeysUnion hc (unionX hc S) (unionY hc S) jtSeries (X ^ r * f)) :
    RiseJoin.PlacedIncrement (matrixEntry (k + 1) (projection (by omega) S))
      g c (c + (k + 1)) r (fun n ↦ coeff n (f * (signal S)⁻¹)) := by
  have hp : 0 < k + 1 := by omega
  let A := cycProj S.L jtSeries (signal S)
  let G := f * (signal S)⁻¹
  obtain ⟨hr, hs⟩ := placed_quotient_support hp hc hgc S h f hf hunion
  refine ⟨hr, by omega, ?_, hs, ?_⟩
  · rw [coeff_zero_eq_constantCoeff, map_mul]
    exact mul_ne_zero hf (by simpa using signal_ne hp S)
  intro v y hy hyc hv hgy
  let j := (y - v).toNat
  let i := y.toNat
  have hi : (i : ℤ) = y := Int.toNat_of_nonneg hy
  have hj : (j : ℤ) = y - v := Int.toNat_of_nonneg (by omega)
  have hir : ¬ g ∣ r + i := by
    intro he
    exact hgy (hi ▸ Int.natCast_dvd_natCast.mpr (by simpa using Nat.dvd_sub he hr))
  have hstart : StartsAt r (X ^ r * f) := by
    intro n hn
    rw [coeff_X_pow_mul', ite_eq_right (by omega)]
  have hcomm : coeff (r + i) (X ^ r * G * cycApply A (X ^ j)) =
      coeff (r + i) (cycApply A (X ^ r * G * X ^ j)) := by
    have hb : X ^ r * G = (signal S)⁻¹ * (X ^ r * f) := by dsimp [G]; ring
    rw [hb]
    by_cases h0 : j = 0
    · simpa only [h0, pow_zero, mul_one] using
        unit_pulse_commutator hp hc hgc S h hunion hstart hir (by omega)
    · exact positive_pulse_commutator hc hgc S h (Nat.pos_of_ne_zero h0) hunion hstart hir
        (by omega)
  rw [mul_assoc, coeff_X_pow_mul', ite_eq_left (by omega), Nat.add_sub_cancel_left,
    show X ^ r * G * X ^ j = G * X ^ (r + j) by rw [pow_add]; ring,
    coeff_mul_cycApply_pow hp A G i j _ (show i < c + (k + 1) by omega),
    coeff_cycApply_mul_pow hp A G i r j _ (show i + (k + 1) ≤ c + (k + 1) by omega)] at hcomm
  simp only [projection, cyclicMatrixStrip_entry, mul_sub, Finset.sum_sub_distrib]
  push_cast at hcomm
  rw [hi, hj] at hcomm
  rw [show (r : ℤ) + (y - v) = y + r - v by ring] at hcomm
  exact sub_eq_zero.mpr (by simpa only [add_comm (r : ℤ) y] using hcomm)

/-- The original projection is periodic under the ambient shift on the signed line. -/
theorem projection_ambient_period (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries)
    (i j : ℤ) :
    matrixEntry p (projection hp S) (i + p) (j + p) =
      matrixEntry p (projection hp S) i j := by
  simp only [projection, cyclicMatrixStrip_entry]
  simpa only [one_mul] using bilateralPhaseEntry_shift hp (cycProj S.L jtSeries (signal S)) i j 1

/-- The physical cuts of the original projection at zero and at the end of its first period. -/
theorem projection_cuts (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries) :
    (∀ i j : ℤ, i < 0 → 0 ≤ j → matrixEntry p (projection hp S) i j = 0) ∧
      (∀ i j : ℤ, 0 ≤ i → i < p → p ≤ j → matrixEntry p (projection hp S) i j = 0) := by
  constructor
  · intro i j hi hj
    rw [projection, cyclicMatrixStrip_entry]
    exact cyclic_neg_cut hp _ hi hj
  · intro i j hi hip hpj
    rw [projection, cyclicMatrixStrip_entry, bilateralPhaseEntry,
      Int.ediv_eq_zero_of_lt hi hip, ite_eq_right]
    have hpZ : 0 < (p : ℤ) := by omega
    have h : (1 : ℤ) ≤ j / (p : ℤ) := (Int.le_ediv_iff_mul_le hpZ).mpr (by simpa using hpj)
    omega

/-- The original unit column vanishes at every strictly positive row. -/
theorem projection_unit_column (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries)
    (i : ℕ) (hi : 0 < i) : matrixEntry p (projection hp S) i 0 = 0 := by
  rw [projection, cyclicMatrixStrip_entry]
  have e := (coeff_cycApply_pow hp (cycProj S.L jtSeries (signal S)) i 0).symm
  rw [pow_zero, projection_unit_scalar hp S, coeff_C_of_ne_zero hi.ne'] at e
  exact e

end SkewRestorationTensor.PlacedSupport
