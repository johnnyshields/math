/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/PlacedPaired.lean (cited tensor)
import SkewRestorationTensor.PlacedLogReadout

/-!
# The paired commutator of the two placed projections

For `eq:placed`, differentiate the actual equal private rows on a common finite cut.
The two projections retain their own gauges and use the same Hall direction.
-/

namespace SkewRestorationTensor.PlacedPaired

open PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Ribbon NeutralContinuation PeriodPromotion FirstMotion
  CanonicalUnionMasks PlacedSupport PlacedLogReadout
open scoped BigOperators

variable {K : Type*} [Field K] {N p c g r : ℕ}

private abbrev Board (K : Type*) (N : ℕ) := Matrix (Fin (N + 1)) (Fin (N + 1)) K

private noncomputable def commEntry (P L : Board K N) (i j l : Fin (N + 1)) : K :=
  (mulMat N (responseCol L j) * P) i l - (P * mulMat N (responseCol L j)) i l

private noncomputable def motion (P : Board K N) (l : Fin (N + 1)) : Board K N :=
  mulMat N (responseCol P l) * P - P * mulMat N (responseCol P l) +
    P * mulMat N (X ^ l.val) * (1 - P)

private theorem motion_reading (D : DerOn LambdaField) (F : Reading N jtSeries)
    (l : Fin (N + 1)) (hD : Through N (serD D jtSeries) (jtSeries * X ^ l.val)) :
    matD D F.projection = motion F.projection l := by
  rw [neutral_projection_motion D F hD, motion]
  unfold neutralResponse
  rw [coeffVec_X_pow, Matrix.mulVec_single_one]
  rfl

private theorem col_sub (P Q : Board K N) (j : Fin (N + 1)) :
    responseCol (P - Q) j = responseCol P j - responseCol Q j := by
  ext n
  by_cases hn : n < N + 1
  · let i : Fin (N + 1) := ⟨n, hn⟩
    change coeff i.val (responseCol (P - Q) j) = _
    rw [show n = i.val by rfl, map_sub, coeff_responseCol, coeff_responseCol, coeff_responseCol,
      Matrix.sub_apply]
  · simp only [responseCol, map_sub, coeff_ofVec_of_not_lt _ hn, sub_zero]

private theorem left_product (P : Board K N) (a : K⟦X⟧) (i l : Fin (N + 1)) :
    (mulMat N a * P) i l = coeff i.val (a * responseCol P l) := by
  have he := congrFun (mulMat_mulVec (m := N) a (responseCol P l)) i
  rw [responseCol, coeffVec_ofVec] at he
  simpa only [coeffVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply,
    responseCol]
    using he

private theorem pulse_product (P : Board K N) (j l : Fin (N + 1)) :
    (mulMat N (X ^ l.val) * P).col j = (mulMat N (responseCol P j)).col l := by
  have hleft := mulMat_mulVec (m := N) (X ^ l.val) (responseCol P j)
  rw [show coeffVec N (responseCol P j) = P *ᵥ Pi.single j 1 by
    rw [responseCol, coeffVec_ofVec, Matrix.mulVec_single_one], Matrix.mulVec_mulVec,
    Matrix.mulVec_single_one] at hleft
  have hright := mulMat_mulVec (m := N) (responseCol P j) (X ^ l.val)
  rw [coeffVec_X_pow, Matrix.mulVec_single_one] at hright
  rw [hleft, hright, mul_comm]

private theorem matrix_mul_row_congr {P Q : Board K N} (i : Fin (N + 1))
    (h : ∀ j, P i j = Q i j) (A : Board K N) (j : Fin (N + 1)) :
    (P * A) i j = (Q * A) i j := by
  simp only [Matrix.mul_apply, h]

private theorem motion_expand (P : Board K N) (i j l : Fin (N + 1)) :
    motion P l i j =
      coeff i.val (responseCol P l * responseCol P j) -
      (P * mulMat N (responseCol P l)) i j - (P * mulMat N (responseCol P j)) i l +
      (P * mulMat N ((X : K⟦X⟧) ^ l.val)) i j := by
  have he : (P * mulMat N ((X : K⟦X⟧) ^ l.val) * P) i j =
      (P * mulMat N (responseCol P j)) i l := by
    rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun t _ ↦ congrArg (P i t * ·) (congrFun (pulse_product P j l) t)
  rw [motion, Matrix.mul_sub, Matrix.mul_one, Matrix.add_apply, Matrix.sub_apply,
    Matrix.sub_apply, left_product, he]
  ring

private theorem grid_product_zero {f f' : K⟦X⟧} {i : ℕ} (hi : ¬ g ∣ i)
    (hf : ∀ n ≤ i, ¬ g ∣ n → coeff n f = 0) (hf' : ∀ n ≤ i, ¬ g ∣ n → coeff n f' = 0) :
    coeff i (f * f') = 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_eq_zero
  intro n hn
  have hn' := Finset.mem_range.mp hn
  by_cases hg : g ∣ n
  · have hng : ¬ g ∣ i - n := fun h ↦ hi (by
      simpa only [Nat.sub_add_cancel (show n ≤ i by omega)] using dvd_add h hg)
    rw [hf' (i - n) (by omega) hng, mul_zero]
  · rw [hf n (by omega) hg, zero_mul]

private theorem paired_of_equal_motion (P Q : Board K N) (i j l : Fin (N + 1))
    (hi : ¬ g ∣ i.val) (heq : ∀ t, P i t = Q i t)
    (hsmall : ∀ s : Fin (N + 1), s.val ≤ i.val → ¬ g ∣ s.val → ∀ t, P s t = Q s t)
    (hD : motion P l i j = motion Q l i j) :
    commEntry P (P - Q) i j l + commEntry P (P - Q) i l j = 0 := by
  have grid (a : Fin (N + 1)) (n : ℕ) (hn : n ≤ i.val) (hn' : ¬ g ∣ n) :
      coeff n (responseCol (P - Q) a) = 0 := by
    let b : Fin (N + 1) := ⟨n, by have := i.isLt; omega⟩
    change coeff b.val (responseCol (P - Q) a) = _
    rw [coeff_responseCol, Matrix.sub_apply, hsmall b hn hn', sub_self]
  have hz := grid_product_zero hi (grid l) (grid j)
  have hprod : coeff i.val (responseCol P l * responseCol P j) -
      coeff i.val (responseCol Q l * responseCol Q j) =
      coeff i.val (responseCol (P - Q) l * responseCol P j) +
        coeff i.val (responseCol (P - Q) j * responseCol P l) := by
    have e : responseCol P l * responseCol P j - responseCol Q l * responseCol Q j =
        responseCol (P - Q) l * responseCol P j + responseCol (P - Q) j * responseCol P l -
          responseCol (P - Q) l * responseCol (P - Q) j := by
      rw [col_sub, col_sub]
      ring
    have h := congrArg (coeff i.val) e
    simpa only [map_sub, map_add, hz, sub_zero] using h
  have hright (a b : Fin (N + 1)) :
      (P * mulMat N (responseCol P a)) i b - (Q * mulMat N (responseCol Q a)) i b =
        (P * mulMat N (responseCol (P - Q) a)) i b := by
    rw [← matrix_mul_row_congr i heq, col_sub, mulMat_sub, Matrix.mul_sub, Matrix.sub_apply]
  have hpulse := matrix_mul_row_congr i heq (mulMat N (X ^ l.val)) j
  rw [motion_expand, motion_expand] at hD
  rw [commEntry, commEntry, left_product, left_product]
  linear_combination hD - hprod + hright l j + hright j l - hpulse

private theorem unit_col_scalar (P : Board K N) (h : ∀ i ≠ 0, P i 0 = 0) :
    responseCol P 0 = PowerSeries.C (P 0 0) := by
  ext n
  by_cases hn : n < N + 1
  · let i : Fin (N + 1) := ⟨n, hn⟩
    change coeff i.val (responseCol P 0) = coeff i.val (PowerSeries.C (P 0 0))
    rw [coeff_responseCol]
    by_cases hi : i = 0
    · have hn0 : n = 0 := congrArg Fin.val hi
      subst n
      change P 0 0 = coeff 0 (PowerSeries.C (P 0 0))
      rw [coeff_zero_eq_constantCoeff, constantCoeff_C]
    · rw [h i hi, coeff_C_of_ne_zero (fun e ↦ hi (Fin.ext e))]
  · rw [responseCol, coeff_ofVec_of_not_lt _ hn, coeff_C_of_ne_zero (by omega)]

private theorem motion_unit (P : Board K N) (hid : P * P = P)
    (h : ∀ i ≠ 0, P i 0 = 0) : motion P 0 = 0 := by
  simp only [motion, unit_col_scalar P h, SkewRestorationClock.Domino.mulMat_C', Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, sub_self, Fin.val_zero, pow_zero, mulMat_one,
    zero_add, Matrix.mul_sub, hid]

/-- At private rows on a common cut, the differentiated projections give the paired
commutator. The unit pulse is the constant action, so its motion is zero by idempotence. -/
private theorem finite_paired {k : ℕ} {hc : 0 < c}
    (S : AnyStrip LambdaField (k + 1) jtSeries)
    (T : RotatedSquare hc (unionX hc S) (unionY hc S) r)
    (hgc : g ∣ c)
    (h : PrivatePeriodThrough (k + 1) g c ((c : ℤ) - 1) (projection (by omega) S))
    (hpN : N % (k + 1) = k) (hcN : N % c = c - 1)
    (i j l : Fin (N + 1)) (hic : i.val < c) (hig : ¬ g ∣ i.val) :
    let P := (completeReading S hpN).projection
    let Q := (T.reading hcN).projection
    commEntry P (P - Q) i j l + commEntry P (P - Q) i l j = 0 := by
  dsimp only
  let F := completeReading S hpN
  let G := T.reading hcN
  let P := F.projection
  let Q := G.projection
  have hr (a b : Fin (N + 1)) (ha : a.val < c) (hag : ¬ g ∣ a.val) : P a b = Q a b := by
    change F.projection a b = G.projection a b
    rw [completeReading_projection S hpN, T.reading_entries hcN]
    exact sub_eq_zero.mp (PlacedLogReadout.private_zero S T hgc h a.val ha hag b.val)
  have heq (a : Fin (N + 1)) := hr i a hic hig
  apply paired_of_equal_motion P Q i j l hig heq
    (fun a hai hag b ↦ hr a b (hai.trans_lt hic) hag)
  by_cases hl : l = 0
  · subst l
    have hP : P * P = P :=
      projOpOf_idem F.inverse jtSeries F.signal F.padded.mul_mul_self F.mask.unit_ne
    have hQ : Q * Q = Q :=
      projOpOf_idem G.inverse jtSeries G.signal G.padded.mul_mul_self G.mask.unit_ne
    have uP (a : Fin (N + 1)) (ha : a ≠ 0) : P a 0 = 0 := by
      change F.projection a 0 = _
      rw [completeReading_projection S hpN, Fin.val_zero, Nat.cast_zero]
      exact projection_unit_column (by omega) S a.val (Nat.pos_of_ne_zero fun e ↦ ha (Fin.ext e))
    have uQ (a : Fin (N + 1)) (ha : a ≠ 0) : Q a 0 = 0 := by
      change G.projection a 0 = _
      rw [T.reading_entries hcN, Fin.val_zero, Nat.cast_zero]
      exact T.unit_column (Nat.pos_of_ne_zero fun e ↦ ha (Fin.ext e))
    rw [motion_unit P hP uP, motion_unit Q hQ uQ]
  · obtain ⟨D, hD⟩ := exists_full_hall_variation l hl
    have e : matD D P i j = matD D Q i j := by rw [matD_apply, matD_apply, heq]
    change matD D F.projection i j = matD D G.projection i j at e
    rw [motion_reading D F l hD, motion_reading D G l hD] at e
    exact e

private theorem upper_band_from_readout {U : Strip K} {A : Board K N}
    (hA : ∀ i j : Fin (N + 1), A i j = matrixEntry p U i.val j.val) :
    FiniteUpperBand p A := by
  intro i j hfar
  rw [hA, matrixEntry, depthEntry, ite_eq_right (by omega)]

private theorem comm_read {U : Strip K} {Q : Entries K} {A C : Board K N}
    (hA : ∀ i j : Fin (N + 1), A i j = matrixEntry p U i.val j.val)
    (hC : ∀ i j : Fin (N + 1), C i j = Q i.val j.val)
    (hcut : ∀ a b : ℤ, a < 0 → 0 ≤ b → matrixEntry p U a b = 0)
    (i j l : Fin (N + 1)) (B : ℕ) (hiB : i.val < B) (hB : i.val + p ≤ B)
    (hBN : l.val + B ≤ N + 1) :
    commEntry A (A - C) i j l = rawRow (matrixEntry p U) Q B i.val j.val l.val := by
  let f := responseCol (A - C) j
  have read (n : ℕ) (hn : n ≤ N) :
      coeff n f = discrepancy (matrixEntry p U) Q n j.val := by
    let a : Fin (N + 1) := ⟨n, by omega⟩
    change coeff a.val (responseCol (A - C) j) = _
    rw [coeff_responseCol, Matrix.sub_apply, hA, hC]
    rfl
  have left : (mulMat N f * A) i l =
      ∑ n ∈ Finset.range B, discrepancy (matrixEntry p U) Q n j.val *
        matrixEntry p U ((i.val : ℤ) - n) l.val := by
    rw [left_product, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    trans (∑ n ∈ Finset.range (i.val + 1), discrepancy (matrixEntry p U) Q n j.val *
        matrixEntry p U ((i.val : ℤ) - n) l.val)
    · apply Finset.sum_congr rfl
      intro n hn
      have hn' := Finset.mem_range.mp hn
      let a : Fin (N + 1) := ⟨i.val - n, by have := i.isLt; omega⟩
      have ha : (a.val : ℤ) = (i.val : ℤ) - n := by
        dsimp [a]
        exact Nat.cast_sub (by omega)
      rw [read n (by have := i.isLt; omega),
        show coeff (i.val - n) (responseCol A l) = A a l from coeff_responseCol A a l, hA, ha]
    · apply Finset.sum_subset (Finset.range_mono (by omega))
      intro n _ hn
      simp only [Finset.mem_range] at hn
      rw [hcut _ _ (by omega) (by omega), mul_zero]
  have hband := upper_band_from_readout hA
  have right : (A * mulMat N f) i l =
      ∑ n ∈ Finset.range B, discrepancy (matrixEntry p U) Q n j.val *
        matrixEntry p U i.val ((l.val : ℤ) + n) := by
    rw [← finiteMatrixStrip_rightMul hband f i.val l.val (by have := i.isLt; omega)
      (by have := l.isLt; omega)]
    by_cases hd : (1 : ℤ) - p ≤ (i.val : ℤ) - l.val
    · rw [matrixEntry_rightMul p _ _ hd]
      let J := ((i.val : ℤ) - l.val - (1 - (p : ℤ))).toNat + 1
      have hJB : J ≤ B := by dsimp [J]; omega
      trans (∑ n ∈ Finset.range J, discrepancy (matrixEntry p U) Q n j.val *
          matrixEntry p U i.val ((l.val : ℤ) + n))
      · apply Finset.sum_congr rfl
        intro n hn
        have hn' := Finset.mem_range.mp hn
        have hs : l.val + n ≤ N := by omega
        let a : Fin (N + 1) := ⟨l.val + n, by omega⟩
        rw [← Nat.cast_add, finiteMatrixStrip_entry hband i.val (l.val + n)
          (by have := i.isLt; omega) hs, read n (by omega)]
        change A i a * _ = _ * _
        rw [hA, show (a.val : ℤ) = (l.val : ℤ) + n from Nat.cast_add _ _, mul_comm]
      · apply Finset.sum_subset (Finset.range_mono hJB)
        intro n _ hn
        have hfar : (i.val : ℤ) - ((l.val : ℤ) + n) < 1 - p := by
          simp only [Finset.mem_range, J] at hn
          omega
        rw [matrixEntry, depthEntry, ite_eq_right (not_le_of_gt hfar), mul_zero]
    · rw [matrixEntry, depthEntry, ite_eq_right hd]
      symm
      apply Finset.sum_eq_zero
      intro n _
      rw [matrixEntry, depthEntry, ite_eq_right (by omega), mul_zero]
  rw [commEntry, left, right, rawRow]
  simp only [bracket, mul_sub, Finset.sum_sub_distrib]

private theorem exists_common_cut (hp : 0 < p) (hc : 0 < c) (b : ℕ) :
    ∃ M ≥ b, M % p = p - 1 ∧ M % c = c - 1 := by
  let W := (b + 1) * (p * c)
  have hW : b + 1 ≤ W := by
    simpa [W] using Nat.mul_le_mul_left (b + 1) (show 1 ≤ p * c from Nat.mul_pos hp hc)
  have complete {m : ℕ} (hm : 0 < m) (hdiv : m ∣ W) : (W - 1) % m = m - 1 := by
    obtain ⟨d, hd⟩ := hdiv
    have hd' : 1 ≤ d := by
      by_contra! e
      have hzero : d = 0 := by omega
      rw [hzero, mul_zero] at hd
      omega
    have hh : W = (d - 1) * m + m := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hd', hd, mul_comm]
    rw [hh, Nat.add_sub_assoc (show 1 ≤ m by omega), Nat.mul_comm, Nat.add_comm,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hpW : p ∣ W := ⟨(b + 1) * c, by dsimp [W]; ring⟩
  have hcW : c ∣ W := ⟨(b + 1) * p, by dsimp [W]; ring⟩
  exact ⟨W - 1, by omega, complete hp hpW, complete hc hcW⟩

/-- Both actual commutators vanish in the paired sum, with no fitted or artificial row
observations beyond `eq:private-zero`. -/
theorem placed_paired {k : ℕ} {hc : 0 < c}
    (S : AnyStrip LambdaField (k + 1) jtSeries)
    (T : RotatedSquare hc (unionX hc S) (unionY hc S) r)
    (hgc : g ∣ c)
    (h : PrivatePeriodThrough (k + 1) g c ((c : ℤ) - 1) (projection (by omega) S))
    (i : ℤ) (j l : ℕ) (hi : 0 ≤ i) (hic : i < c) (hig : ¬ (g : ℤ) ∣ i) :
    let P := matrixEntry (k + 1) (projection (by omega) S)
    rawRow P T.entries (c + (k + 1)) i j l + rawRow P T.entries (c + (k + 1)) i l j = 0 := by
  let B := c + (k + 1)
  let U := projection (by omega) S
  let P := matrixEntry (k + 1) U
  have hP := (projection_cuts (by omega) S).1
  obtain ⟨M, hM, hpM, hcM⟩ := exists_common_cut (p := k + 1) (by omega) hc (max j l + B)
  have hpN : M % (k + 1) = k := by simpa using hpM
  let F := completeReading S hpN
  let G := T.reading hcM
  let ii : Fin (M + 1) := ⟨i.toNat, by dsimp [B] at hM; omega⟩
  let jj : Fin (M + 1) := ⟨j, by omega⟩
  let ll : Fin (M + 1) := ⟨l, by omega⟩
  have hiv : (ii.val : ℤ) = i := Int.toNat_of_nonneg hi
  have hig' : ¬ g ∣ ii.val := fun e ↦ hig (by
    rw [← hiv]
    exact Int.natCast_dvd_natCast.mpr e)
  have he := finite_paired S T hgc h hpN hcM ii jj ll (by omega) hig'
  dsimp only at he
  change commEntry F.projection (F.projection - G.projection) ii jj ll +
    commEntry F.projection (F.projection - G.projection) ii ll jj = 0 at he
  have hA (a b : Fin (M + 1)) : F.projection a b = P a.val b.val :=
    completeReading_projection S hpN a b
  have hC (a b : Fin (M + 1)) : G.projection a b = T.entries a.val b.val :=
    T.reading_entries hcM a b
  have hiB : ii.val < B := by dsimp [B]; omega
  have hB : ii.val + (k + 1) ≤ B := by dsimp [B]; omega
  have hjB : jj.val + B ≤ M + 1 := by change j + B ≤ M + 1; omega
  have hlB : ll.val + B ≤ M + 1 := by change l + B ≤ M + 1; omega
  rw [comm_read hA hC hP ii jj ll B hiB hB hlB,
    comm_read hA hC hP ii ll jj B hiB hB hjB, hiv] at he
  exact he

/-- The actual original and rotated readings supply every field of the placed projection
used in first motion. -/
theorem placedProjection {k : ℕ} {hc : 0 < c}
    (S : AnyStrip LambdaField (k + 1) jtSeries)
    (T : RotatedSquare hc (unionX hc S) (unionY hc S) r)
    (hcp : c ≤ k + 1) (hgc : g ∣ c)
    (h : PrivatePeriodThrough (k + 1) g c ((c : ℤ) - 1) (projection (by omega) S)) :
    RiseJoin.PlacedProjection (matrixEntry (k + 1) (projection (by omega) S))
      T.entries g c (k + 1) (c + (k + 1)) where
  head := hcp
  horizon := by omega
  cut_zero := (projection_cuts (by omega) S).1
  cut_P := fun i j hi hj ↦ (projection_cuts (by omega) S).2 i j (by omega) (by omega) (by omega)
  cut_Q := fun _ _ hi hj ↦ T.cut hi hj
  private_zero := PlacedLogReadout.private_zero S T hgc h
  unit_zero := by
    intro i hi _
    simp only [discrepancy, Nat.cast_zero, projection_unit_column (by omega) S i hi,
      T.unit_column hi, sub_self]
  paired := placed_paired S T hgc h

end SkewRestorationTensor.PlacedPaired
