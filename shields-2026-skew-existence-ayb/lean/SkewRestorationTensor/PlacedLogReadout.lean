/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/PlacedLogReadout.lean (cited tensor)
import SkewRestorationTensor.PlacedSupport

/-!
# Hall log readouts at a placed start

The original and rotated solves use the same finite Hall direction in `eq:placed-log`.
The fitted grid support of the quotient then gives `eq:private-zero`.
-/

namespace SkewRestorationTensor.PlacedLogReadout

open PowerSeries SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Ribbon NeutralContinuation CanonicalUnionMasks PlacedSupport PeriodPromotion
open scoped Matrix

variable {c g r N p : ℕ}

/-- The phase of the actual site `r+i` in the unrotated word. -/
def rotatePhase (hc : 0 < c) (r i : ℕ) : Fin c := ⟨(r + i) % c, Nat.mod_lt _ hc⟩

/-- A start at an absolute position is the last rise of its own height. -/
def IsStart (X Y : Fin c → Bool) (t : ℤ) : Prop :=
  LastRise (periodicHeight (unionStep X Y) c) (periodicHeight (unionStep X Y) c t) t

/-- Only the first label of each permanent rise is suppressed. -/
noncomputable def rotatedCols (hc : 0 < c) (X Y : Fin c → Bool) (r : ℕ) : Finset (Fin c) := by
  classical
  exact Finset.univ.filter fun i ↦ Y (rotatePhase hc r i.val) = true ∧
    ¬ IsStart X Y ((r : ℤ) + i.val)

/-- The output tests are the complement of the unchanged rotated output mask. -/
def rotatedRows (hc : 0 < c) (X : Fin c → Bool) (r : ℕ) : Finset (Fin c) :=
  Finset.univ.filter fun i ↦ X (rotatePhase hc r i.val) = false

/-- A cyclic inverse on exactly the rotated neutral selections. -/
structure RotatedSquare (hc : 0 < c) (X Y : Fin c → Bool) (r : ℕ) where
  start : IsStart X Y r
  /-- The inverse padded over the cyclic board with its starts suppressed. -/
  inverse : Matrix (Fin c) (Fin c) LambdaField⟦X⟧
  padded : IsPaddedInverse (phaseMat c jtSeries) inverse (rotatedCols hc X Y r)
    (rotatedRows hc X r)

variable {hc : 0 < c} {X Y : Fin c → Bool}

private theorem start_labels (h : IsStart X Y r) :
    X (rotatePhase hc r 0) = true ∧ Y (rotatePhase hc r 0) = true := by
  have e := repeated_union_rise_has_two_labels hc X Y h
  simpa only [rotatePhase, add_zero, ← Int.natCast_emod, Int.toNat_natCast] using e

private theorem RotatedSquare.origin_omitted (T : RotatedSquare hc X Y r) :
    (⟨0, hc⟩ : Fin c) ∉ rotatedCols hc X Y r := by
  classical
  intro h
  exact (Finset.mem_filter.mp h).2.2 (by simpa using T.start)

/-- The unit solution is restored only at the new origin. -/
noncomputable def RotatedSquare.signal (T : RotatedSquare hc X Y r) : LambdaField⟦X⟧ :=
  cycSig T.inverse jtSeries ⟨0, hc⟩

/-- The projection of the rotated, suppressed solve, with its own restored gauge. -/
noncomputable def RotatedSquare.entries (T : RotatedSquare hc X Y r) : ℤ → ℤ → LambdaField :=
  bilateralPhaseEntry c hc (cycProj T.inverse jtSeries T.signal)

@[simp] theorem RotatedSquare.signal_constant (T : RotatedSquare hc X Y r) :
    constantCoeff T.signal = 1 := by
  let o : Fin c := ⟨0, hc⟩
  have h := (cyclic_input_masks T.padded o).1 o T.origin_omitted
  rw [ite_eq_left rfl] at h
  have he := congrArg (coeff 0) h
  simpa only [coeff_phase, Nat.zero_mul, Nat.zero_add, show o.val = 0 from rfl,
    coeff_zero_eq_constantCoeff, map_one, RotatedSquare.signal] using he

/-- Off the suppressed selection the sole nonzero input is the unit at physical degree zero,
not a unit at every copy of phase zero. -/
theorem RotatedSquare.input_delta (T : RotatedSquare hc X Y r) (n : ℕ)
    (hn : (⟨n % c, Nat.mod_lt _ hc⟩ : Fin c) ∉ rotatedCols hc X Y r) :
    coeff n T.signal = if n = 0 then 1 else 0 := by
  let o : Fin c := ⟨0, hc⟩
  let i : Fin c := ⟨n % c, Nat.mod_lt _ hc⟩
  have h := (cyclic_input_masks T.padded o).1 i hn
  have hdeg : n / c * c + i.val = n := by
    dsimp only [i]
    simpa only [Nat.mul_comm] using Nat.div_add_mod n c
  have e := congrArg (coeff (n / c)) h
  rw [coeff_phase, hdeg] at e
  change coeff n T.signal = _ at e
  by_cases hi : i = o
  · rw [ite_eq_left hi, coeff_one] at e
    rw [e]
    have hmod : i.val = 0 := congrArg Fin.val hi
    have he : n / c = 0 ↔ n = 0 := by
      constructor
      · intro hz
        rw [hz, Nat.zero_mul, hmod, add_zero] at hdeg
        exact hdeg.symm
      · rintro rfl
        simp
    simp only [he]
  · rw [ite_eq_right hi, map_zero] at e
    have hn0 : n ≠ 0 := by
      intro hz
      apply hi
      apply Fin.ext
      change n % c = 0
      rw [hz, Nat.zero_mod]
    rwa [ite_eq_right hn0]

private theorem rotatePhase_mod (hc : 0 < c) (r n : ℕ) :
    rotatePhase hc r (n % c) = rotatePhase hc 0 (r + n) := by
  apply Fin.ext
  simp only [rotatePhase, zero_add, Nat.add_mod_mod]

/-- The shifted restored signal satisfies the actual unrotated union. -/
theorem RotatedSquare.obeys_union (T : RotatedSquare hc X Y r) :
    RiseJoin.ObeysUnion hc X Y jtSeries (PowerSeries.X ^ r * T.signal) := by
  classical
  let o : Fin c := ⟨0, hc⟩
  have hs := cyclic_input_masks T.padded o
  constructor
  · intro n hn
    rw [coeff_X_pow_mul']
    by_cases hrn : r ≤ n
    · rw [ite_eq_left hrn]
      let m := n - r
      let i : Fin c := ⟨m % c, Nat.mod_lt _ hc⟩
      have he : r + m = n := by dsimp [m]; omega
      have hy : Y (rotatePhase hc r i.val) = false := by
        dsimp [i]
        rw [rotatePhase_mod, he]
        simpa only [rotatePhase, zero_add] using hn
      have hi : i ∉ rotatedCols hc X Y r := fun h ↦ Bool.noConfusion
        (hy.symm.trans (Finset.mem_filter.mp h).2.1)
      have hio : i ≠ o := by
        intro h
        rw [h] at hy
        exact Bool.noConfusion (hy.symm.trans (start_labels T.start).2)
      exact coeff_eq_zero_of_phase_zero m (by
        simpa only [ite_eq_right hio, RotatedSquare.signal, i] using hs.1 i hi)
    · rw [ite_eq_right hrn]
  · intro n hn
    rw [show jtSeries * (PowerSeries.X ^ r * T.signal) =
      PowerSeries.X ^ r * (jtSeries * T.signal) by ring, coeff_X_pow_mul']
    by_cases hrn : r ≤ n
    · rw [ite_eq_left hrn]
      let m := n - r
      let i : Fin c := ⟨m % c, Nat.mod_lt _ hc⟩
      have he : r + m = n := by dsimp [m]; omega
      have hi : i ∈ rotatedRows hc X r := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        dsimp [i]
        rw [rotatePhase_mod, he]
        simpa only [rotatePhase, zero_add] using hn
      exact coeff_eq_zero_of_phase_zero m (hs.2 i hi)
    · rw [ite_eq_right hrn]

private theorem RotatedSquare.full_padded (T : RotatedSquare hc X Y r) (hN : N % c = c - 1) :
    IsPaddedInverse (mulMat N jtSeries) (unrollPhaseMatrix N hc T.inverse)
      (repeatedPhaseSeats N hc (rotatedCols hc X Y r))
      (repeatedPhaseSeats N hc (rotatedRows hc X r)) := by
  classical
  have hL := T.padded
  have htr := Matrix.trace_mul_comm T.inverse (phaseMat c jtSeries)
  rw [hL.trace_mul] at htr
  have hcard : (rotatedCols hc X Y r).card = (rotatedRows hc X r).card := by
    apply Nat.cast_injective (R := LambdaField)
    have hright : Matrix.trace (phaseMat c jtSeries * T.inverse) =
        (rotatedRows hc X r).card := by
      simp [Matrix.trace, Matrix.diag, hL.flags_right]
    rw [hright] at htr
    simpa only [map_natCast] using congrArg (constantCoeff (R := LambdaField)) htr
  have hfull (A : Finset (Fin c)) : cnt A (N % c) = A.card := by
    unfold cnt
    rw [hN, Finset.filter_true_of_mem]
    intro j _
    have := j.isLt
    omega
  cases c with
  | zero => omega
  | succ k =>
    exact unrollPhaseMatrix_isPaddedInverse hL (by rw [hfull, hfull, hcard])

private theorem RotatedSquare.output_homogeneous (T : RotatedSquare hc X Y r)
    (i : Fin c) (hi : i ∈ rotatedRows hc X r) :
    phase c (jtSeries * T.signal) i.val = 0 := by
  unfold RotatedSquare.signal
  exact (cyclic_input_masks T.padded (⟨0, hc⟩ : Fin c)).2 i hi

private theorem RotatedSquare.output_test (T : RotatedSquare hc X Y r)
    (i : Fin (N + 1)) (hi : i ∈ repeatedPhaseSeats N hc (rotatedRows hc X r)) :
    coeffVec N (jtSeries * T.signal) i = 0 := by
  let j : Fin c := ⟨i.val % c, Nat.mod_lt _ hc⟩
  have hj : j ∈ rotatedRows hc X r := (Finset.mem_filter.mp hi).2
  have he := T.output_homogeneous j hj
  exact coeff_eq_zero_of_phase_zero (p := c) i.val he

private theorem RotatedSquare.readingMask (T : RotatedSquare hc X Y r) :
    RestoredMask (repeatedPhaseSeats N hc (rotatedCols hc X Y r))
      (repeatedPhaseSeats N hc (rotatedRows hc X r)) jtSeries T.signal 1 := by
  classical
  let o : Fin c := ⟨0, hc⟩
  have hs := cyclic_input_masks T.padded o
  refine ⟨one_ne_zero, by rw [T.signal_constant]; exact one_ne_zero, ?_, ?_⟩
  · intro i hi
    have hphase : (⟨i.val % c, Nat.mod_lt _ hc⟩ : Fin c) ∉ rotatedCols hc X Y r :=
      fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    exact coeff_zero_or_one_of_phase_delta hc i.val (hs.1 _ hphase)
  · intro i hi
    exact Or.inl (T.output_test i hi)

/-- Every complete-period cut of the supplied rotated square is a genuine neutral reading
with unit input at zero and homogeneous output tests. -/
noncomputable def RotatedSquare.reading (T : RotatedSquare hc X Y r) (hN : N % c = c - 1) :
    Reading N jtSeries where
  cols := repeatedPhaseSeats N hc (rotatedCols hc X Y r)
  rows := repeatedPhaseSeats N hc (rotatedRows hc X r)
  inverse := unrollPhaseMatrix N hc T.inverse
  signal := T.signal
  amplitude := 1
  padded := T.full_padded hN
  mask := T.readingMask

/-- A complete-period reading gives the actual bilateral entries on its physical board. -/
theorem RotatedSquare.reading_entries (T : RotatedSquare hc X Y r) (hN : N % c = c - 1)
    (i j : Fin (N + 1)) : (T.reading hN).projection i j = T.entries i.val j.val := by
  rw [RotatedSquare.entries, bilateralPhaseEntry_eq_unroll]
  unfold cycProj
  symm
  apply congrArg (fun M : Matrix (Fin (N + 1)) (Fin (N + 1)) LambdaField ↦ M i j)
  change unrollPhaseMatrix N hc _ = mulMat N T.signal⁻¹ * unrollPhaseMatrix N hc T.inverse * _
  apply unrollPhaseMatrix_gauged
  intro a b _ hb
  rw [hN] at hb
  have := b.isLt
  omega

private theorem reading_log (F : Reading N jtSeries) (D : DerOn LambdaField)
    (i j : Fin (N + 1)) (hi : 0 < i.val)
    (hD : Through N (serD D jtSeries) (jtSeries * PowerSeries.X ^ j.val)) :
    coeff i.val (F.signal⁻¹ * serD D F.signal) = -F.projection i j := by
  rw [neutral_log_derivative D F.padded F.mask hD i.val (by have := i.isLt; omega),
    map_add, map_neg, coeff_C_of_ne_zero hi.ne', add_zero, neutralResponse,
    coeff_ofVec_fin, coeffVec_X_pow, Matrix.mulVec_single_one, Matrix.col_apply]
  rfl

private theorem common_cut {p c : ℕ} (hp : 0 < p) (hc : 0 < c) (b : ℕ) :
    ∃ N ≥ b, N % p = p - 1 ∧ N % c = c - 1 := by
  let M := (b + 1) * (p * c)
  have hp1 : 1 ≤ p := by omega
  have hc1 : 1 ≤ c := by omega
  have hpc : 1 ≤ p * c := Nat.mul_pos hp hc
  have hM : b + 1 ≤ M := by simpa [M] using Nat.mul_le_mul_left (b + 1) hpc
  refine ⟨M - 1, by omega, ?_, ?_⟩
  · have hfac : M = ((b + 1) * c - 1) * p + p := by
      have hpos : 0 < (b + 1) * c := Nat.mul_pos (by omega) hc
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (show 1 ≤ (b + 1) * c by omega)]
      dsimp [M]
      ring
    rw [hfac, Nat.add_sub_assoc hp1, Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  · have hfac : M = ((b + 1) * p - 1) * c + c := by
      have hpos : 0 < (b + 1) * p := Nat.mul_pos (by omega) hp
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (show 1 ≤ (b + 1) * p by omega)]
      dsimp [M]
      ring
    rw [hfac, Nat.add_sub_assoc hc1, Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]

private theorem log_quotient_eq (D : DerOn LambdaField) {f u : LambdaField⟦X⟧}
    (hf : constantCoeff f ≠ 0) (hu : constantCoeff u ≠ 0) :
    (f * u⁻¹)⁻¹ * serD D (f * u⁻¹) = f⁻¹ * serD D f - u⁻¹ * serD D u := by
  have hg : constantCoeff (f * u⁻¹) ≠ 0 := by simp [hf, hu]
  have he := logDeriv_mul D hg hu
  rw [mul_assoc, PowerSeries.inv_mul_cancel _ hu, mul_one] at he
  linear_combination -he

/-- On a common complete-period board, any finite Hall variation gives the log derivative
of the placed quotient as the difference of the two actual projection entries. -/
theorem placed_log_on_cut {k : ℕ} (S : AnyStrip LambdaField (k + 1) jtSeries)
    (T : RotatedSquare hc X Y r) (hpN : N % (k + 1) = k) (hcN : N % c = c - 1)
    (D : DerOn LambdaField) (i j : Fin (N + 1)) (hi : 0 < i.val)
    (hD : Through N (serD D jtSeries) (jtSeries * PowerSeries.X ^ j.val)) :
    coeff i.val ((T.signal * (PlacedSupport.signal S)⁻¹)⁻¹ *
      serD D (T.signal * (PlacedSupport.signal S)⁻¹)) =
    matrixEntry (k + 1) (PlacedSupport.projection (by omega) S) i.val j.val -
      T.entries i.val j.val := by
  have hF := reading_log (completeReading S hpN) D i j hi hD
  have hQ := reading_log (T.reading hcN) D i j hi hD
  rw [completeReading_projection S hpN i j] at hF
  rw [T.reading_entries hcN i j] at hQ
  change coeff i.val ((PlacedSupport.signal S)⁻¹ * serD D (PlacedSupport.signal S)) = _ at hF
  change coeff i.val (T.signal⁻¹ * serD D T.signal) = _ at hQ
  have hf : constantCoeff T.signal ≠ 0 := by rw [T.signal_constant]; exact one_ne_zero
  have hu : constantCoeff (PlacedSupport.signal S) ≠ 0 := by
    have he := (canonical_signal_origin (p := k + 1) (by omega) S).1
    rw [PlacedSupport.signal, he]
    exact one_ne_zero
  rw [log_quotient_eq D hf hu, map_sub, hQ, hF]
  ring

/-- A positive pulse has a finite Hall direction on a board containing both cuts and
any additional requested degrees. -/
theorem placed_log {k : ℕ} (S : AnyStrip LambdaField (k + 1) jtSeries)
    (T : RotatedSquare hc X Y r) {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (B : ℕ) :
    ∃ D : DerOn LambdaField,
      Through B (serD D jtSeries) (jtSeries * PowerSeries.X ^ j) ∧
      coeff i ((T.signal * (PlacedSupport.signal S)⁻¹)⁻¹ *
        serD D (T.signal * (PlacedSupport.signal S)⁻¹)) =
      matrixEntry (k + 1) (PlacedSupport.projection (by omega) S) i j - T.entries i j := by
  obtain ⟨M, hM, hpM, hcM⟩ := common_cut (p := k + 1) (by omega) hc (max B (max i j))
  let ii : Fin (M + 1) := ⟨i, by omega⟩
  let jj : Fin (M + 1) := ⟨j, by omega⟩
  obtain ⟨D, hD⟩ := exists_full_hall_variation jj (fun e ↦ hj.ne' (congrArg Fin.val e))
  exact ⟨D, fun n hn ↦ hD n (by omega), placed_log_on_cut S T (by simpa using hpM) hcM
    D ii jj hi hD⟩

/-- The quotient's fitted support is inherited from the actual repeated union on both sides. -/
theorem quotient_support {k : ℕ} (S : AnyStrip LambdaField (k + 1) jtSeries)
    (T : RotatedSquare hc (unionX hc S) (unionY hc S) r)
    (hgc : g ∣ c)
    (h : PrivatePeriodThrough (k + 1) g c ((c : ℤ) - 1)
      (PlacedSupport.projection (by omega) S)) :
    g ∣ r ∧ ∀ i < c, ¬ g ∣ i →
      coeff i (T.signal * (PlacedSupport.signal S)⁻¹) = 0 := by
  apply placed_quotient_support (by omega) hc hgc S h T.signal
  · rw [T.signal_constant]
    exact one_ne_zero
  · exact T.obeys_union

/-- The increment readout is produced from the actual rotated unit solve itself. -/
theorem RotatedSquare.increment {k : ℕ} (S : AnyStrip LambdaField (k + 1) jtSeries)
    (T : RotatedSquare hc (unionX hc S) (unionY hc S) r)
    (hgc : g ∣ c)
    (h : PrivatePeriodThrough (k + 1) g c ((c : ℤ) - 1)
      (PlacedSupport.projection (by omega) S)) :
    RiseJoin.PlacedIncrement (matrixEntry (k + 1) (PlacedSupport.projection (by omega) S))
      g c (c + (k + 1)) r (fun n ↦ coeff n (T.signal * (PlacedSupport.signal S)⁻¹)) :=
  PlacedSupport.placedIncrement hc hgc S h T.signal
    (by rw [T.signal_constant]; exact one_ne_zero) T.obeys_union

private theorem log_private (D : DerOn LambdaField) {G : LambdaField⟦X⟧}
    (hG : constantCoeff G ≠ 0) (hs : ∀ i < c, ¬ g ∣ i → coeff i G = 0) :
    ∀ i < c, ¬ g ∣ i → coeff i (G⁻¹ * serD D G) = 0 := by
  classical
  let A := G⁻¹ * serD D G
  have hmul : G * A = serD D G := by
    dsimp only [A]
    rw [← mul_assoc, PowerSeries.mul_inv_cancel _ hG, one_mul]
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hic hig
    have he : coeff i (G * A) = 0 := by rw [hmul, coeff_serD, hs i hic hig, map_zero]
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_eq_single 0] at he
    · rw [Nat.sub_zero, coeff_zero_eq_constantCoeff] at he
      exact (mul_eq_zero.mp he).resolve_left hG
    · intro n hn hn0
      have hn' := Finset.mem_range.mp hn
      by_cases hng : g ∣ n
      · have hp : ¬ g ∣ i - n := fun e ↦ hig (by
          simpa only [Nat.sub_add_cancel (show n ≤ i by omega)] using dvd_add e hng)
        rw [show coeff (i - n) A = 0 from ih (i - n) (by omega) (by omega) hp, mul_zero]
      · rw [hs n (by omega) hng, zero_mul]
    · simp

/-- The outer boundary of the rotated first period is a physical cut in its projection. -/
theorem RotatedSquare.cut (T : RotatedSquare hc X Y r) {i j : ℕ}
    (hi : i < c) (hj : c ≤ j) : T.entries i j = 0 := by
  have h0 : (i : ℤ) / c = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have h1 : (1 : ℤ) ≤ (j : ℤ) / c := (Int.le_ediv_iff_mul_le (by omega)).mpr (by simpa using hj)
  simp [RotatedSquare.entries, bilateralPhaseEntry, h0, show ¬ (j : ℤ) / c ≤ 0 by omega]

/-- The unit column of the rotated projection vanishes on positive rows. -/
theorem RotatedSquare.unit_column (T : RotatedSquare hc X Y r) {i : ℕ} (hi : 0 < i) :
    T.entries i 0 = 0 := by
  obtain ⟨M, hM, _, hcM⟩ := common_cut (p := 1) (by decide) hc i
  let ii : Fin (M + 1) := ⟨i, by omega⟩
  let Q := T.reading hcM
  have htests (j : Fin (M + 1)) (hj : j ∈ Q.rows) :
      coeffVec M (jtSeries * Q.signal) j = 0 := T.output_test j hj
  have hQ := Q.unit_column_positive_zero (Or.inl htests) ii
    (fun e ↦ hi.ne' (congrArg Fin.val e))
  exact (T.reading_entries hcM ii 0).symm.trans hQ

/-- The discrepancy has zero rows at every private site of the first period.
The positive columns follow from Hall log differentiation, and the unit column is separate. -/
theorem private_zero {k : ℕ} (S : AnyStrip LambdaField (k + 1) jtSeries)
    (T : RotatedSquare hc (unionX hc S) (unionY hc S) r)
    (hgc : g ∣ c)
    (h : PrivatePeriodThrough (k + 1) g c ((c : ℤ) - 1)
      (PlacedSupport.projection (by omega) S)) :
    ∀ i < c, ¬ g ∣ i → ∀ j : ℕ,
      matrixEntry (k + 1) (PlacedSupport.projection (by omega) S) i j - T.entries i j = 0 := by
  intro i hic hig j
  have hi : 0 < i := by
    by_contra! he
    have hi0 : i = 0 := by omega
    exact hig (hi0 ▸ dvd_zero g)
  by_cases hj : j = 0
  · subst j
    simp only [Nat.cast_zero]
    rw [projection_unit_column (by omega) S i hi, T.unit_column hi, sub_self]
  obtain ⟨D, _, hD⟩ := placed_log S T hi (Nat.pos_of_ne_zero hj) 0
  have hu : constantCoeff (PlacedSupport.signal S) ≠ 0 := by
    have he := (canonical_signal_origin (p := k + 1) (by omega) S).1
    rw [PlacedSupport.signal, he]
    exact one_ne_zero
  have hG : constantCoeff (T.signal * (PlacedSupport.signal S)⁻¹) ≠ 0 := by
    simp [hu]
  rw [← hD]
  exact log_private D hG (quotient_support S T hgc h).2 i hic hig

section Existence

open Finset

private abbrev height (X Y : Fin c → Bool) := periodicHeight (unionStep X Y) c

private noncomputable def startSeats (X Y : Fin c → Bool) (r : ℕ) : Finset (Fin c) := by
  classical
  exact univ.filter fun i ↦ IsStart X Y ((r : ℤ) + i.val)

private theorem step_labels (i : Fin c) :
    height X Y ((r : ℤ) + i.val + 1) - height X Y ((r : ℤ) + i.val) =
      (if i ∈ rotatedCols hc X Y r then (1 : ℤ) else 0) -
        (if i ∈ rotatedRows hc X r then 1 else 0) +
        (if i ∈ startSeats X Y r then 1 else 0) := by
  classical
  have hmod : (((r : ℤ) + i.val) % (c : ℤ)).toNat = (rotatePhase hc r i.val).val := by
    simp only [rotatePhase, ← Nat.cast_add, ← Int.natCast_emod, Int.toNat_natCast]
  rw [height, periodicHeight_step _ hc, hmod]
  simp only [unionStep, dite_eq_left (rotatePhase hc r i.val).isLt, rotatedCols,
    rotatedRows, startSeats, mem_filter, mem_univ, true_and]
  by_cases h : IsStart X Y ((r : ℤ) + i.val)
  · have he := repeated_union_rise_has_two_labels hc X Y h
    have he' : X (rotatePhase hc r i.val) = true ∧ Y (rotatePhase hc r i.val) = true := by
      simpa only [Fin.eta, hmod] using he
    simp [he'.1, he'.2, h]
  · cases X (rotatePhase hc r i.val) <;> cases Y (rotatePhase hc r i.val) <;> simp [h]

private theorem height_count (n : ℕ) (hn : n ≤ c) :
    height X Y ((r : ℤ) + n) - height X Y r =
      (((rotatedCols hc X Y r).filter (fun i ↦ i.val < n)).card : ℤ) -
      (((rotatedRows hc X r).filter (fun i ↦ i.val < n)).card : ℤ) +
      (((startSeats X Y r).filter (fun i ↦ i.val < n)).card : ℤ) := by
  classical
  let F := height X Y
  let P : Finset (Fin c) := univ.filter fun i ↦ i.val < n
  let e : Fin c ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have he : P.map e = range n := by
    ext j
    simp only [mem_map, mem_range, P, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hj
      exact ⟨⟨j, hj.trans_le hn⟩, hj, rfl⟩
  have ht (m : ℕ) :
      ∑ i ∈ range m, (F ((r : ℤ) + i + 1) - F ((r : ℤ) + i)) = F ((r : ℤ) + m) - F r := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih, Nat.cast_succ, ← add_assoc]; omega
  have ind (S : Finset (Fin c)) : ∑ i ∈ P, (if i ∈ S then (1 : ℤ) else 0) =
      ((S.filter (fun i ↦ i.val < n)).card : ℤ) := by
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext i
    simp [P, and_comm]
  rw [← ht, ← he, sum_map]
  change ∑ i ∈ P, (height X Y ((r : ℤ) + i.val + 1) - height X Y ((r : ℤ) + i.val)) = _
  rw [sum_congr rfl (fun i _ ↦ step_labels (hc := hc) (X := X) (Y := Y) (r := r) i),
    sum_add_distrib, sum_sub_distrib, ind, ind, ind]

private theorem full_start_count {R : ℤ} (walk : DriftWalk (height X Y) c R) :
    (startSeats X Y r).card = R.toNat := by
  classical
  rw [← walk.card_permanentRisesIn r]
  apply card_bij (fun i _ ↦ (r : ℤ) + i.val)
  · intro i hi
    have h := (mem_filter.mp hi).2
    have := i.isLt
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, h⟩
  · intro i _ j _ he
    apply Fin.ext
    omega
  · intro t ht
    have hb := mem_Ico.mp (mem_filter.mp ht).1
    let i : Fin c := ⟨(t - r).toNat, by omega⟩
    have hi : (r : ℤ) + i.val = t := by dsimp [i]; omega
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, by rw [hi]; exact (mem_filter.mp ht).2⟩, hi⟩

private theorem partial_start_le (hstart : IsStart X Y r) {n : ℕ} (hn : 0 < n) :
    (((startSeats X Y r).filter (fun i ↦ i.val < n)).card : ℤ) ≤
      height X Y ((r : ℤ) + n) - height X Y r := by
  classical
  let F := height X Y
  let P := (startSeats X Y r).filter (fun i ↦ i.val < n)
  have he : P.card ≤ (Ico (F r) (F ((r : ℤ) + n))).card := by
    apply card_le_card_of_injOn (fun i : Fin c ↦ F ((r : ℤ) + i.val))
    · intro i hi
      have hm : i ∈ P := hi
      obtain ⟨hs, hlt⟩ := mem_filter.mp hm
      have hlast : IsStart X Y ((r : ℤ) + i.val) := (mem_filter.mp hs).2
      apply mem_Ico.mpr
      constructor
      · by_cases h0 : i.val = 0
        · simp [h0]
        · exact (hstart.2.2 _ (by omega)).le
      · exact hlast.2.2 _ (by omega)
    · intro i hi j hj h
      have hi' : i ∈ P := hi
      have hj' : j ∈ P := hj
      have hiS : IsStart X Y ((r : ℤ) + i.val) :=
        (mem_filter.mp (mem_filter.mp hi').1).2
      have hjS : IsStart X Y ((r : ℤ) + j.val) :=
        (mem_filter.mp (mem_filter.mp hj').1).2
      change F ((r : ℤ) + i.val) = F ((r : ℤ) + j.val) at h
      apply Fin.ext
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · have hh := hiS.2.2 ((r : ℤ) + j.val) (by omega)
        exact False.elim ((ne_of_lt hh) h)
      · exact heq
      · have hh := hjS.2.2 ((r : ℤ) + i.val) (by omega)
        exact False.elim ((ne_of_lt hh) h.symm)
  have hn' : F r < F ((r : ℤ) + n) := hstart.2.2 _ (by omega)
  rw [Int.card_Ico] at he
  change (P.card : ℤ) ≤ F ((r : ℤ) + n) - F r
  omega

/-- Suppressing one input at every last rise leaves a balanced whole period and
at least as many selected inputs as output tests on every prefix. -/
theorem rotated_counts {R : ℤ} (walk : DriftWalk (periodicHeight (unionStep X Y) c) c R)
    (hstart : IsStart X Y r) :
    let C := rotatedCols hc X Y r
    let I := rotatedRows hc X r
    I.card = C.card ∧ ∀ y : Fin c, (I.filter (· ≤ y)).card ≤ (C.filter (· ≤ y)).card := by
  intro C I
  constructor
  · have he := height_count (hc := hc) (X := X) (Y := Y) (r := r) c le_rfl
    have hp : height X Y ((r : ℤ) + c) = height X Y r + R := walk.periodic r
    rw [hp, add_sub_cancel_left,
      filter_true_of_mem (fun i _ ↦ i.isLt), filter_true_of_mem (fun i _ ↦ i.isLt),
      filter_true_of_mem (fun i _ ↦ i.isLt), full_start_count walk] at he
    have := walk.drift_pos
    change (rotatedRows hc X r).card = (rotatedCols hc X Y r).card
    omega
  · intro y
    have he := height_count (hc := hc) (X := X) (Y := Y) (r := r) (y.val + 1) y.isLt
    have hf := partial_start_le hstart (n := y.val + 1) (by omega)
    have le_iff (S : Finset (Fin c)) :
        S.filter (fun i ↦ i.val < y.val + 1) = S.filter (· ≤ y) := by
      ext i
      simp only [mem_filter, Nat.lt_succ_iff, Fin.le_def]
    rw [le_iff, le_iff] at he
    change ((rotatedRows hc X r).filter (· ≤ y)).card ≤
      ((rotatedCols hc X Y r).filter (· ≤ y)).card
    omega

private theorem paired_seats_le {C I : Finset (Fin c)} (hcI : I.card = C.card)
    (hpre : ∀ y : Fin c, (I.filter (· ≤ y)).card ≤ (C.filter (· ≤ y)).card)
    (j : Fin C.card) : C.orderEmbOfFin rfl j ≤ I.orderEmbOfFin hcI j := by
  classical
  let y := I.orderEmbOfFin hcI j
  have count (S : Finset (Fin c)) (hs : S.card = C.card) :
      (S.filter (· ≤ y)).card =
        ((univ : Finset (Fin C.card)).filter (fun t ↦ S.orderEmbOfFin hs t ≤ y)).card := by
    let e := (S.orderEmbOfFin hs).toEmbedding
    have he := filter_map (s := (univ : Finset (Fin C.card))) (f := e) (p := (· ≤ y))
    rw [show univ.map e = S from map_orderEmbOfFin_univ S hs] at he
    have hh := congrArg card he
    rw [card_map] at hh
    exact hh
  by_contra! h
  have hf := hpre y
  rw [count I hcI, count C rfl] at hf
  have hI : ((univ : Finset (Fin C.card)).filter
      (fun t ↦ I.orderEmbOfFin hcI t ≤ y)) = Iic j := by
    ext t
    simp [y]
  have hC : ((univ : Finset (Fin C.card)).filter
      (fun t ↦ C.orderEmbOfFin rfl t ≤ y)) ⊆ Iio j := by
    intro t ht
    exact mem_Iio.mpr ((C.orderEmbOfFin rfl).lt_iff_lt.mp ((mem_filter.mp ht).2.trans_lt h))
  rw [hI, Fin.card_Iic] at hf
  have he := card_le_card hC
  rw [Fin.card_Iio] at he
  omega

/-- The ordered selections of a rotated period give a nonzero constant Jacobi--Trudi
minor, hence the actual cyclic padded inverse on the whole suppressed word. -/
theorem rotated_square_exists {R : ℤ} (walk : DriftWalk (periodicHeight (unionStep X Y) c) c R)
    (hstart : IsStart X Y r) : Nonempty (RotatedSquare hc X Y r) := by
  classical
  let C := rotatedCols hc X Y r
  let I := rotatedRows hc X r
  have hcounts : I.card = C.card ∧
      ∀ y : Fin c, (I.filter (· ≤ y)).card ≤ (C.filter (· ≤ y)).card :=
    rotated_counts (hc := hc) walk hstart
  obtain ⟨hcard, hprefix⟩ := hcounts
  let row (i : Fin C.card) := I.orderEmbOfFin hcard i.rev
  let col (i : Fin C.card) := C.orderEmbOfFin rfl i.rev
  have hrev : StrictAnti (Fin.rev (n := C.card)) := fun _ _ h ↦ Fin.rev_lt_rev.mpr h
  have hrow : StrictAnti row := (I.orderEmbOfFin hcard).strictMono.comp_strictAnti hrev
  have hcol : StrictAnti col := (C.orderEmbOfFin rfl).strictMono.comp_strictAnti hrev
  have hrimage : univ.image row = I := by
    rw [show row = (I.orderEmbOfFin hcard) ∘ Fin.revPerm by rfl, ← image_image,
      image_univ_equiv, image_orderEmbOfFin_univ]
  have hcimage : univ.image col = C := by
    rw [show col = (C.orderEmbOfFin rfl) ∘ Fin.revPerm by rfl, ← image_image,
      image_univ_equiv, image_orderEmbOfFin_univ]
  let e := selectEquiv row col hrow.injective hcol.injective
  let ξ (i : Fin C.card) : ℤ := (row i).val
  let ζ (i : Fin C.card) : ℤ := (col i).val
  have hξ : StrictAnti ξ := fun i j h ↦ Int.ofNat_lt.mpr (hrow h)
  have hζ : StrictAnti ζ := fun i j h ↦ Int.ofNat_lt.mpr (hcol h)
  have hle (i : Fin C.card) : ζ i ≤ ξ i :=
    Int.ofNat_le.mpr (paired_seats_le hcard hprefix i.rev)
  have hdet : (squareOf (toeplitzBlock c) e).det ≠ 0 := by
    change (squareOf (toeplitzBlock c) (selectEquiv row col hrow.injective hcol.injective)).det ≠ 0
    rw [det_squareOf_selectEquiv]
    have hm : Matrix.of (fun i j ↦ toeplitzBlock c (row i) (col j)) =
        (SkewGluing.jtMatrix ξ ζ).map (algebraMap SkewGluing.Lambda LambdaField) := by
      ext i j
      simp only [toeplitzBlock, Matrix.of_apply, Matrix.map_apply, SkewGluing.jtMatrix,
        ← coeff_zero_eq_constantCoeff, coeff_phaseMat, Nat.zero_mul, zero_add]
      split_ifs with h
      · have he : (↑((row i).val - (col j).val : ℕ) : ℤ) = ξ i - ζ j := by
          dsimp only [ξ, ζ]
          omega
        simp only [jtSeries, coeff_mk, ← he]
      · rw [SkewGluing.hh_of_neg (by dsimp only [ξ, ζ]; omega), map_zero]
    rw [hm]
    change ((algebraMap SkewGluing.Lambda LambdaField).mapMatrix (SkewGluing.jtMatrix ξ ζ)).det ≠ 0
    rw [← RingHom.map_det]
    exact (map_ne_zero_iff _ (IsFractionRing.injective SkewGluing.Lambda LambdaField)).mpr
      (SkewGluing.det_jtMatrix_ne_zero hξ hζ hle)
  have hconst : constantCoeff (squareOf (phaseMat c jtSeries) e).det ≠ 0 := by
    rw [RingHom.map_det]
    exact hdet
  let L := paddedInvR (phaseMat c jtSeries) e
  have hL : IsPaddedInverse (phaseMat c jtSeries) L C I :=
    (congrArg₂ (IsPaddedInverse (phaseMat c jtSeries) L) hcimage hrimage).mp
      (isPaddedInverse_paddedInvR (phaseMat c jtSeries) e
        (PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hconst)))
  exact ⟨⟨hstart, L, hL⟩⟩

/-- A permanent rise of the repeated union supplies the rotated square without
assuming any rotated projection identity. -/
theorem rotated_square_of_rise {R : ℤ} (walk : DriftWalk (periodicHeight (unionStep X Y) c) c R)
    (hr : (r : ℤ) ∈ RiseJoin.unionRises X Y) : Nonempty (RotatedSquare hc X Y r) := by
  classical
  unfold RiseJoin.unionRises permanentRises at hr
  exact rotated_square_exists walk (mem_filter.mp hr).2

/-- The actual solution carries value one at the chosen rise and zero at every subsequent
permanent rise, including further copies of the origin phase. -/
theorem RotatedSquare.start_values {R : ℤ}
    (walk : DriftWalk (periodicHeight (unionStep X Y) c) c R)
    (T : RotatedSquare hc X Y r) (n : ℕ) (hn : IsStart X Y ((r : ℤ) + n)) :
    coeff (r + n) (PowerSeries.X ^ r * T.signal) = if n = 0 then 1 else 0 := by
  classical
  let i : Fin c := ⟨n % c, Nat.mod_lt _ hc⟩
  have htrans := walk.lastRise_add_periods hn (-(n / c : ℕ) : ℤ)
  have hn' : (r : ℤ) + n + -((n / c : ℕ) : ℤ) * c = (r : ℤ) + i.val := by
    have hdiv := Nat.div_add_mod n c
    have hdiv' := congrArg (fun x : ℕ ↦ (x : ℤ)) hdiv
    simp only [Nat.cast_add, Nat.cast_mul] at hdiv'
    change (r : ℤ) + n + -((n / c : ℕ) : ℤ) * c = (r : ℤ) + (n % c : ℕ)
    linear_combination -hdiv'
  have hi : IsStart X Y ((r : ℤ) + i.val) := by
    rw [hn'] at htrans
    dsimp only [IsStart]
    rw [htrans.1]
    exact htrans
  have hno : i ∉ rotatedCols hc X Y r := fun h ↦ (mem_filter.mp h).2.2 hi
  rw [coeff_X_pow_mul', ite_eq_left (show r ≤ r + n by omega), Nat.add_sub_cancel_left]
  exact T.input_delta n hno

end Existence

/-- A balanced first sector of a rotated square is its actual finite padded inverse.
When it contains no other permanent rise, all positive-site masks retain their original labels. -/
noncomputable def RotatedSquare.cutSector (T : RotatedSquare hc X Y r) {b : ℕ}
    (hfit : r + (b + 1) ≤ c)
    (balanced : cnt (rotatedRows hc X r) b = cnt (rotatedCols hc X Y r) b)
    (noStart : ∀ i, 0 < i → i ≤ b → ¬ IsStart X Y ((r : ℤ) + (i : ℕ))) :
    RiseJoin.CutSector T.entries X Y r b jtSeries := by
  classical
  let C := rotatedCols hc X Y r
  let I := rotatedRows hc X r
  let L := unrollPhaseMatrix b hc T.inverse
  let Cf := repeatedPhaseSeats b hc C
  let If := repeatedPhaseSeats b hc I
  have hb : b < c := by omega
  have hpadded : IsPaddedInverse (mulMat b jtSeries) L Cf If := by
    have hm : b % c = b := Nat.mod_eq_of_lt hb
    have hcount : cnt I (b % c) = cnt C (b % c) := by rwa [hm]
    cases c with
    | zero => omega
    | succ k => exact unrollPhaseMatrix_isPaddedInverse T.padded hcount
  have h0 : (0 : Fin (b + 1)) ∉ Cf := by
    intro h
    have hh := (Finset.mem_filter.mp h).2
    exact T.origin_omitted (by simpa only [Fin.val_zero, Nat.zero_mod] using hh)
  have hread {i : Fin (b + 1)} (hi : i ∉ Cf) (hne : i ≠ 0) :
      coeffVec b T.signal i = 0 := by
    have hn : i.val ≠ 0 := fun h => hne (Fin.ext h)
    have hphase : (⟨i.val % c, Nat.mod_lt _ hc⟩ : Fin c) ∉ C :=
      fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    change coeff i.val T.signal = 0
    rw [T.input_delta _ hphase, ite_eq_right hn]
  have hvec := signal_unique hpadded h0 (fun i => hread (i := i)) (fun i hi => by
    rw [mulMat_mulVec]
    exact T.output_test i hi)
  have hh0 : coeffVec b T.signal 0 = 1 := by
    change coeff 0 T.signal = 1
    rw [coeff_zero_eq_constantCoeff, T.signal_constant]
  rw [hh0, one_smul, ← coeffVec_one_eq_single, mulMat_mulVec, mul_one] at hvec
  have hthrough : Through b T.signal (unitU b L jtSeries) := by
    intro n hn
    have he := congrFun hvec ⟨n, by omega⟩
    simp only [Pi.sub_apply, coeffVec_apply] at he
    rw [unitU, map_sub, coeff_ofVec_of_lt _ (by omega)]
    exact he
  have hU : constantCoeff (unitU b L jtSeries) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff, ← hthrough 0 (Nat.zero_le _), coeff_zero_eq_constantCoeff,
      T.signal_constant]
    exact one_ne_zero
  have hinv := SkewRestorationClock.Ribbon.coeff_inv_congr
    (by rw [T.signal_constant]; exact one_ne_zero) hU hthrough
  have hm : b % c = b := Nat.mod_eq_of_lt hb
  have hcut : ∀ i j : Fin c, i.val ≤ b % c → b % c < j.val → coeff 0 (T.inverse i j) = 0 := by
    intro i j hi hj
    rw [hm] at hi hj
    cases c with
    | zero => omega
    | succ k => exact cyclic_inverse_constant_head_cut T.padded balanced hi hj
  refine ⟨hfit, L, Cf, If, hpadded, h0, ?_, ?_, ?_⟩
  · intro i j
    rw [RotatedSquare.entries, bilateralPhaseEntry_eq_unroll]
    unfold cycProj projOp projOpOf
    rw [unrollPhaseMatrix_gauged hc T.inverse _ _ hcut, mulMat_congr hinv,
      mulMat_congr ((Through.refl jtSeries).mul hthrough)]
  · intro i hi
    have hpos : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
    have hic : i.val < c := by have := i.isLt; omega
    have hric : r + i.val < c := by have := i.isLt; omega
    simp only [Cf, repeatedPhaseSeats, Finset.mem_filter, Finset.mem_univ, true_and,
      Nat.mod_eq_of_lt hic]
    change (⟨i.val, hic⟩ : Fin c) ∈ rotatedCols hc X Y r ↔ _
    rw [rotatedCols, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    change (Y ⟨(r + i.val) % c, Nat.mod_lt _ hc⟩ = true ∧
      ¬ IsStart X Y ((r : ℤ) + i.val)) ↔ _
    rw [and_iff_left (noStart i.val hpos (by have := i.isLt; omega))]
    exact iff_of_eq (congrArg (fun k => Y k = true) (Fin.ext (Nat.mod_eq_of_lt hric)))
  · intro i _
    have hic : i.val < c := by have := i.isLt; omega
    have hric : r + i.val < c := by have := i.isLt; omega
    simp only [If, repeatedPhaseSeats, Finset.mem_filter, Finset.mem_univ, true_and,
      Nat.mod_eq_of_lt hic]
    change (⟨i.val, hic⟩ : Fin c) ∉ rotatedRows hc X r ↔ _
    rw [rotatedRows, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Bool.not_eq_false]
    exact iff_of_eq (congrArg (fun k => X k = true) (Fin.ext (Nat.mod_eq_of_lt hric)))

/-- In the doubled branch the only starts in a period are zero and the midpoint.
Each actual rotated square therefore cuts just before the other start with balanced masks. -/
noncomputable def doubledActualCutSectors {b : ℕ} {R : ℤ}
    (walk : DriftWalk (periodicHeight (unionStep X Y) c) c R)
    (hdouble : c = 2 * (b + 1))
    (multiples : ∀ s : ℕ, (s : ℤ) ∈ RiseJoin.unionRises X Y → b + 1 ∣ s)
    (T₀ : RotatedSquare hc X Y 0) (T₁ : RotatedSquare hc X Y (b + 1)) :
    RiseJoin.CutSector T₀.entries X Y 0 b jtSeries ×
      RiseJoin.CutSector T₁.entries X Y (b + 1) b jtSeries := by
  classical
  let m := b + 1
  let f := height X Y
  have hm : 0 < m := Nat.succ_pos _
  have hmc : m < c := by omega
  have starts (s : ℕ) (hs : s < c) (h : IsStart X Y s) : s = 0 ∨ s = m := by
    have hp : (s : ℤ) ∈ RiseJoin.unionRises X Y := by
      rw [RiseJoin.unionRises, permanentRises, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by omega, by omega⟩, h⟩
    obtain ⟨a, ha⟩ := multiples s hp
    have ha' : a < 2 := by
      by_contra! hn
      have he := Nat.mul_le_mul_left m hn
      change s = m * a at ha
      omega
    have ha'' : a = 0 ∨ a = 1 := by omega
    rcases ha'' with rfl | rfl <;> simp_all [m]
  have count : (permanentRisesIn f 0 c).card = 2 := by
    have e : permanentRisesIn f 0 c = ({0, (m : ℤ)} : Finset ℤ) := by
      ext s
      rw [permanentRisesIn, Finset.mem_filter, Finset.mem_Ico]
      simp only [zero_add, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hs0, hsc⟩, hs⟩
        let n := s.toNat
        have hen : (n : ℤ) = s := Int.toNat_of_nonneg hs0
        have hh := starts n (by omega) (by rwa [hen])
        rcases hh with e | e
        · left; rw [← hen, e]; rfl
        · right; rw [← hen, e]
      · rintro (rfl | rfl)
        · exact ⟨⟨le_rfl, by omega⟩, T₀.start⟩
        · exact ⟨⟨by omega, by omega⟩, T₁.start⟩
    have hm' : (m : ℤ) ≠ 0 := by omega
    rw [e, Finset.card_insert_of_notMem (by simp [hm'.symm]), Finset.card_singleton]
  have hR : R = 2 := by
    rw [walk.card_permanentRisesIn] at count
    have := walk.drift_pos
    omega
  have hstep0 : f m - f 0 = 1 := by
    have h1 := T₀.start.2.2 (m : ℤ) (by omega)
    have h2 := T₁.start.2.2 (c : ℤ) (by omega)
    have h3 : f c = f 0 + R := by simpa only [zero_add] using walk.periodic 0
    change f 0 < f m at h1
    change f m < f c at h2
    omega
  have hstep1 : f ((m : ℤ) + m) - f m = 1 := by
    rw [show (m : ℤ) + m = c by exact_mod_cast (by omega : m + m = c)]
    have h3 : f c = f 0 + R := by simpa only [zero_add] using walk.periodic 0
    omega
  have sector (r : ℕ) (T : RotatedSquare hc X Y r) (hr : r = 0 ∨ r = m)
      (hs : f ((r : ℤ) + m) - f r = 1) : RiseJoin.CutSector T.entries X Y r b jtSeries := by
    have hfit : r + (b + 1) ≤ c := by rcases hr with rfl | rfl <;> omega
    have noStart (i : ℕ) (hi : 0 < i) (hib : i ≤ b) : ¬ IsStart X Y ((r : ℤ) + i) := by
      intro h
      have range : r + i < c := by omega
      have h' : IsStart X Y (↑(r + i : ℕ)) := by push_cast; exact h
      have e := starts (r + i) range h'
      rcases hr with rfl | rfl <;> dsimp [m] at * <;> omega
    have oneStart : ((startSeats X Y r).filter fun i => i.val < m).card = 1 := by
      have eq : (startSeats X Y r).filter (fun i => i.val < m) = {⟨0, hc⟩} := by
        ext i
        simp only [startSeats, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hstart, hi⟩
          by_contra hn
          have hin : 0 < i.val := Nat.pos_of_ne_zero (fun h => hn (Fin.ext h))
          exact noStart i.val hin (by omega) hstart
        · rintro rfl
          exact ⟨by simpa using T.start, hm⟩
      rw [eq, Finset.card_singleton]
    have balance := height_count (hc := hc) (X := X) (Y := Y) (r := r) m (by omega)
    rw [hs, oneStart] at balance
    have balance' : cnt (rotatedRows hc X r) b = cnt (rotatedCols hc X Y r) b := by
      unfold cnt
      simp only [m, Nat.lt_succ_iff] at balance
      omega
    exact T.cutSector hfit balance' noStart
  exact ⟨sector 0 T₀ (Or.inl rfl) (by simpa using hstep0),
    sector m T₁ (Or.inr rfl) hstep1⟩

end SkewRestorationTensor.PlacedLogReadout
