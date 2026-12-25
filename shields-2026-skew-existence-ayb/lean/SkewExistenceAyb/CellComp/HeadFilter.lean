/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Grids.TrueStrip
import SkewExistenceAyb.Cited.Unconditional
import SkewExistenceAyb.Caps.Heads
import SkewExistenceAyb.Periods.SuccessivePeriods
import SkewExistenceAyb.CellsSec.Periods

/-!
# The private rows of the individual kernel of a marked word

`eq:head-filter`.  Let `P`, of span `M b + c` with `c < b`, vary in at most two labeled positions
modulo `b`, and let the inputs of `A` agree with those of `P` below `M b`.  On the private rows of
`A`, the rows `o < M b` off the grid of `b`, the individual kernel repeats along the diagonal:
`[C_A]_{o + b, k + b} = [C_A]_{o k}` (`private_row_shift`).  With the two cuts of the initial
period this gives the private upper rows of the initial strip, with their band bounds, through all
`M` periods (`private_upper_of_agree`).

The route is through the true proper projection of the composite on the private rows, which is the
strip list of the companion paper.
-/

namespace SkewExistenceAyb.CellComp

open Finset Matrix PowerSeries SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Induction SkewExistenceAyb.Grids SkewExistenceAyb.LastColumn
open SkewRestorationClock.Operators SkewRestorationClock.Domino

variable {A P : Diagram} {N M b c : ℕ}

/-- The coefficient at `z ^ o` of `∂_{h_q} log U_A`, zero at `q = 0`: the entry `[Q_A]_{o q}`. -/
noncomputable def qEntry (hA : IsConnectedSkew A) (o q : ℕ) : HField :=
  if h : 0 < q then coeff o (qS hA ⟨q, h⟩) else 0

/-- `[C_A]_{ik} = ∑_{q ≥ k} [Q_A]_{iq} [1/W]_{q - k}` at `k ≥ 1`. -/
theorem kernelEntry_eq_sum (hA : IsConnectedSkew A) (hN : span A = N) {i k : ℕ} (hi : i ≤ N)
    (k1 : 1 ≤ k) (kN : k ≤ N) :
    kernelEntry hA hN i k
      = ∑ q ∈ Ico k (N + 1), qEntry hA i q * coeff (q - k) (wS hA)⁻¹ := by
  have entry : ∀ q : Fin (N + 1), 0 < q.val →
      qM hA hN ⟨i, by omega⟩ q = qEntry hA i q.val := by
    intro q q0
    have h := congrFun (qM_mulVec_eVec hA hN ⟨q.val, q0⟩) ⟨i, by omega⟩
    have e : (qM hA hN *ᵥ eVec N q.val) ⟨i, by omega⟩ = qM hA hN ⟨i, by omega⟩ q := by
      have : eVec N q.val = Pi.single q 1 := by
        funext j
        rw [eVec, vec, coeff_X_pow, Pi.single_apply]
        exact if_congr Fin.ext_iff.symm rfl rfl
      rw [this, Matrix.mulVec_single_one]
      rfl
    change (qM hA hN *ᵥ eVec N q.val) ⟨i, by omega⟩ = vec N (qS hA ⟨q.val, q0⟩) ⟨i, by omega⟩ at h
    rw [← e, h, qEntry, dite_eq_left q0]
    rfl
  unfold kernelEntry
  rw [ent_of_lt _ (by omega) (by omega), cM, Matrix.mul_apply]
  have term : ∀ q : Fin (N + 1),
      qM hA hN ⟨i, by omega⟩ q * hankelInv N (wS hA) q ⟨N - k, by omega⟩
        = if k ≤ q.val then qEntry hA i q.val * coeff (q.val - k) (wS hA)⁻¹ else 0 := by
    intro q
    have rv : (⟨N - k, by omega⟩ : Fin (N + 1)).rev = ⟨k, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    have t : hankelInv N (wS hA) q ⟨N - k, by omega⟩
        = if k ≤ q.val then coeff (q.val - k) (wS hA)⁻¹ else 0 := by
      rw [hankelInv, Matrix.submatrix_apply, id_eq, rv]
      simp only [toep, Matrix.of_apply]
      exact if_congr (by rw [Fin.le_def]) rfl rfl
    rw [t]
    split_ifs with h
    · rw [entry q (by omega)]
    · rw [mul_zero]
  rw [sum_congr rfl fun q _ => term q,
    Fin.sum_univ_eq_sum_range (fun q => if k ≤ q then qEntry hA i q * coeff (q - k) (wS hA)⁻¹
      else 0), ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext q
  simp only [mem_filter, mem_range, mem_Ico]
  omega

/-- `[Q_A]_{oq}` depends only on the inputs through `o`. -/
theorem qEntry_agree (hA : IsConnectedSkew A) (hP : IsConnectedSkew P) {o : ℕ}
    (agree : ∀ i ≤ o, uA hA i = uA hP i) (q : ℕ) : qEntry hA o q = qEntry hP o q := by
  unfold qEntry
  split_ifs with h
  swap
  · rfl
  have u : ∀ i ≤ o, coeff i (uS hA) = coeff i (uS hP) := fun i hi => by
    rw [uS, uS, coeff_mk, coeff_mk, agree i hi]
  have d : (X : PowerSeries HField) ^ (o + 1) ∣ uS hA - uS hP :=
    X_pow_dvd_iff.2 fun i hi => by rw [map_sub, u i (by omega), sub_self]
  have inv : ∀ i ≤ o, coeff i (uS hA)⁻¹ = coeff i (uS hP)⁻¹ := by
    have one : ∀ {D : Diagram} (hD : IsConnectedSkew D), constantCoeff (uS hD) ≠ 0 := by
      intro D hD
      rw [← coeff_zero_eq_constantCoeff_apply, uS, coeff_mk, uA_zero]
      exact one_ne_zero
    have e : (uS hA)⁻¹ - (uS hP)⁻¹ = -((uS hA)⁻¹ * (uS hP)⁻¹ * (uS hA - uS hP)) := by
      have a := PowerSeries.mul_inv_cancel _ (one hA)
      have b' := PowerSeries.mul_inv_cancel _ (one hP)
      linear_combination (uS hP)⁻¹ * a - (uS hA)⁻¹ * b'
    have dv : (X : PowerSeries HField) ^ (o + 1) ∣ (uS hA)⁻¹ - (uS hP)⁻¹ := by
      rw [e]
      exact (dvd_neg).2 (d.mul_left _)
    intro i hi
    have := X_pow_dvd_iff.1 dv i (by omega)
    rwa [map_sub, sub_eq_zero] at this
  unfold qS
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  rw [inv x.2 (by omega)]
  simp only [SkewExistenceAyb.dS, coeff_mk, u x.1 (show x.1 ≤ o by omega)]

/-- **The true projection through `Q_A`**: `trueEntry o x = -∑_q h_{q - x} [Q_A]_{oq}`. -/
theorem trueEntry_eq_sum (hA : IsConnectedSkew A) {o x : ℕ} (ho : o < span A) (x0 : 0 < x) :
    trueEntry hA rfl o x
      = -∑ q ∈ range (span A), coeff q (mk hK * X ^ x) * qEntry hA o q := by
  set N := span A with hN
  have N0 : 0 < N := by omega
  set W := properWord hA (N := N) rfl with hW
  set cx : ℕ → HField := fun ℓ => cf ℓ (heatT N * mon N x) with hcx
  set p : LambdaField⟦X⟧ := (W.P (mon N x)).out with hp
  set U : LambdaField⟦X⟧ := uS hA with hU
  have xdir : mon N x ∈ directions N := by
    refine Ideal.mem_span_singleton.2 ⟨tr N (PowerSeries.X ^ (x - 1)), ?_⟩
    rw [← map_mul, ← pow_succ']
    congr 2
    omega
  have pres : ∀ (k : ℕ), k < N → ∀ z : Trunc N, cf k z = 0 → cf k (logHeat N (mon N x) z) = 0 :=
    fun k hk z h => by rw [cf_logHeat _ _ hk, h, dirK_zero]
  have key : (X : LambdaField⟦X⟧) ^ N ∣ dirS N cx U + p * U := by
    have h := W.signal_derivation (logHeat N (mon N x)) (logHeat_heat N0 xdir)
      (fun z hz k hk h => pres k hk z (hz k hk h))
      (fun z hz i => pres _ (show (Classical.choice (nonempty_seats hA)).properX i < N from
        (Classical.choice (nonempty_seats hA)).properX_lt i) z (hz i))
    have Wu : (W.u : Trunc N) = tr N U := rfl
    rw [logHeat_apply, Wu, dirT_tr, show W.P (mon N x) = tr N p from (tr_out _).symm, ← map_mul,
      eq_neg_iff_add_eq_zero, ← map_add, ← map_zero (tr N), tr_eq_iff] at h
    rw [X_pow_dvd_iff]
    intro n hn
    rw [h n hn, map_zero]
  have one : constantCoeff U ≠ 0 := by
    rw [hU, ← coeff_zero_eq_constantCoeff_apply, uS, coeff_mk, uA_zero]
    exact one_ne_zero
  -- divide by `U`
  have quot : (X : LambdaField⟦X⟧) ^ N ∣ dirS N cx U * U⁻¹ + p := by
    have e : dirS N cx U * U⁻¹ + p = (dirS N cx U + p * U) * U⁻¹ := by
      rw [add_mul, mul_assoc, PowerSeries.mul_inv_cancel _ one, mul_one]
    rw [e]
    exact key.mul_right _
  have value := X_pow_dvd_iff.1 quot o ho
  rw [map_add, add_comm, add_eq_zero_iff_eq_neg] at value
  change coeff o p = _
  rw [value]
  congr 1
  -- the derivative in the direction, letter by letter
  have series : dirS N cx U * U⁻¹
      = ∑ q ∈ range N, if h : 0 < q then C (cx q) * qS hA ⟨q, h⟩ else 0 := by
    have d : dirS N cx U
        = ∑ q ∈ range N, if h : 0 < q then C (cx q) * dS ⟨q, h⟩ U else 0 := by
      ext n
      rw [dirS, coeff_mk, dirK, map_sum]
      refine sum_congr rfl fun q _ => ?_
      split_ifs with h
      · simp only [coeff_C_mul, SkewExistenceAyb.dS, coeff_mk]
      · rw [mul_zero, map_zero]
    rw [d, sum_mul]
    refine sum_congr rfl fun q _ => ?_
    split_ifs with h
    · rw [mul_assoc]
      rfl
    · rw [zero_mul]
  rw [series, map_sum]
  refine sum_congr rfl fun q hq => ?_
  rw [mem_range] at hq
  have c : cx q = coeff q (mk hK * X ^ x) := by
    rw [hcx]
    change cf q (heatT N * mon N x) = _
    rw [heatT, mon, ← map_mul, cf_tr hq]
  unfold qEntry
  split_ifs with h
  · rw [coeff_C_mul, c]
  · rw [map_zero, mul_zero]

/-- The list of a strip vanishes past the period of its output. -/
theorem stripList_past {f : ℕ} (S : AnyStrip LambdaField f jtSeries) (f0 : 0 < f) {o y : ℕ}
    (h : (o / f + 1) * f ≤ y) : stripList S ((y : ℤ) - o) o = 0 := by
  unfold stripList sLevel
  refine ite_eq_right ?_
  rw [show (o : ℤ) + ((y : ℤ) - o) = y by ring, ← Int.natCast_mod, Int.toNat_natCast, Nat.mod_mod]
  have a := Nat.div_add_mod' y f
  have c : o < (o / f + 1) * f := by
    have := Nat.lt_div_mul_add (a := o) f0
    rw [add_mul, one_mul]
    omega
  have d : o / f + 1 ≤ y / f := (Nat.le_div_iff_mul_le f0).2 h
  have e : (o / f + 1) * f ≤ y / f * f := Nat.mul_le_mul_right f d
  omega

/-- **The private rows of `Q_A`** on a marked word: they repeat along the diagonal and stop at
the end of their period. -/
theorem qEntry_private (hP : IsConnectedSkew P) (b2 : 2 ≤ b) (M2 : 2 ≤ M) (cb : c < b)
    (sP : span P = M * b + c) (marked : (diagramVariesSet P b).card ≤ 2) :
    (∀ o q, o < M * b → ¬b ∣ o → (o / b + 1) * b ≤ q → qEntry hP o q = 0) ∧
      ∀ o q, o + b < M * b → ¬b ∣ o → 0 < q → qEntry hP (o + b) (q + b) = qEntry hP o q := by
  have b0 : 0 < b := by omega
  obtain ⟨-, χ, hχ, hch, hper, hwid, -⟩ := two_positions hP b2 M2 cb sP marked
  obtain ⟨sD, -⟩ := chart_facts hP hχ hch (p := b) (M := M) (w := c) hper hwid b2 M2 cb sP
  obtain ⟨R2, hR2, sR2, wR2⟩ := exists_row (n := 2) two_pos
  obtain ⟨S, -, -, lists⟩ := trueEntry_eq_stripList Cited.pitch hP hχ hch hper hR2 sR2 wR2
  rw [sD] at lists
  set N := span P with hN
  set H : PowerSeries HField := mk hK with hH
  have H0 : constantCoeff H ≠ 0 := by
    have h0 : hK 0 = 1 := by simp [hK]
    rw [hH, ← coeff_zero_eq_constantCoeff_apply, coeff_mk, h0]
    exact one_ne_zero
  have MN : M * b ≤ N := by omega
  -- inversion of the heat
  have invert : ∀ o q, o < N → 0 < q → q < N →
      qEntry hP o q = -∑ m ∈ range (N - q), coeff m H⁻¹ * trueEntry hP rfl o (q + m) := by
    intro o q oN q0 qN
    have row : ∀ m ∈ range (N - q), coeff m H⁻¹ * trueEntry hP rfl o (q + m)
        = -∑ j ∈ range (N - q - m), coeff m H⁻¹ * coeff j H * qEntry hP o (q + (m + j)) := by
      intro m hm
      rw [mem_range] at hm
      rw [trueEntry_eq_sum hP oN (by omega), mul_neg, mul_sum]
      refine congrArg Neg.neg ?_
      rw [← hN, ← sum_range_add_sum_Ico _ (show q + m ≤ N by omega),
        sum_eq_zero (s := range (q + m)) (fun k hk => by
          rw [mem_range] at hk
          rw [coeff_mul_X_pow', ite_eq_right (by omega), zero_mul, mul_zero]), zero_add,
        sum_Ico_eq_sum_range, show N - (q + m) = N - q - m by omega]
      refine sum_congr rfl fun j _ => ?_
      rw [coeff_mul_X_pow', ite_eq_left (by omega), show q + m + j - (q + m) = j by omega,
        show q + (m + j) = q + m + j by omega, mul_assoc]
    rw [sum_congr rfl row, sum_neg_distrib, neg_neg,
      ← sum_range_diag_flip (N - q)
        (fun m j => coeff m H⁻¹ * coeff j H * qEntry hP o (q + (m + j))),
      sum_eq_single 0]
    · rw [sum_range_one]
      simp only [Nat.sub_zero, add_zero]
      rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
        constantCoeff_inv, inv_mul_cancel₀ H0, one_mul]
    · intro s _ s0
      have e : ∑ m ∈ range (s + 1), coeff m H⁻¹ * coeff (s - m) H * qEntry hP o (q + (m + (s - m)))
          = coeff s (H⁻¹ * H) * qEntry hP o (q + s) := by
        rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_mul]
        refine sum_congr rfl fun m hm => ?_
        rw [mem_range] at hm
        rw [show m + (s - m) = s by omega]
      rw [e, PowerSeries.inv_mul_cancel _ H0, coeff_one, ite_eq_right s0, zero_mul]
    · intro h
      exact absurd (mem_range.2 (by omega)) h
  -- the letters at and past the span do not occur
  have top : ∀ o q, span P ≤ q → qEntry hP o q = 0 := by
    intro o q hq
    unfold qEntry
    split_ifs with h
    · have z : ∀ j, dh ⟨q, h⟩ (uA hP j) = 0 := fun j =>
        dh_uA hP (show span P ≤ ((⟨q, h⟩ : ℕ+) : ℕ) from hq) j
      rw [Caps.coeff_qS_of_low hP (fun j _ => z j), z]
    · rfl
  have past : ∀ o y, o < M * b → ¬b ∣ o → (o / b + 1) * b ≤ y → trueEntry hP rfl o y = 0 := by
    intro o y oM bo h
    rw [lists o y oM bo]
    exact stripList_past S b0 h
  have vanish : ∀ o q, o < M * b → ¬b ∣ o → (o / b + 1) * b ≤ q → qEntry hP o q = 0 := by
    intro o q oM bo h
    have q0 : 0 < q := lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos _) b0) h
    rcases lt_or_ge q N with lt | ge
    swap
    · exact top o q ge
    rw [invert o q (by omega) q0 lt, sum_eq_zero (fun m _ => by
      rw [past o (q + m) oM bo (by omega), mul_zero]), neg_zero]
  refine ⟨vanish, fun o q oM bo q0 => ?_⟩
  have bob : ¬ b ∣ o + b := fun d => bo ((Nat.dvd_add_left dvd_rfl).1 d)
  have period : (o + b) / b = o / b + 1 := Nat.add_div_right o b0
  have endM : (o / b + 1 + 1) * b ≤ M * b := by
    refine Nat.mul_le_mul_right b ?_
    have : (o + b) / b < M := (Nat.div_lt_iff_lt_mul b0).2 oM
    omega
  have shift : ∀ y, trueEntry hP rfl (o + b) (y + b) = trueEntry hP rfl o y := by
    intro y
    rw [lists (o + b) (y + b) oM bob, lists o y (by omega) bo,
      show ((y + b : ℕ) : ℤ) - ((o + b : ℕ) : ℤ) = (y : ℤ) - o by push_cast; ring,
      Nat.cast_add, stripList_periodic]
  -- the two sides beyond the period of the output vanish
  have stop : (o / b + 1) * b ≤ N - b := by
    have e : (o / b + 1 + 1) * b = (o / b + 1) * b + b := by ring
    omega
  by_cases hq : q + b < N
  swap
  · rw [top (o + b) (q + b) (by omega), vanish o q (by omega) bo (by omega)]
  rw [invert (o + b) (q + b) (by omega) (by omega) hq, invert o q (by omega) q0 (by omega)]
  refine congrArg Neg.neg ?_
  rw [sum_congr rfl (fun m _ => by rw [show q + b + m = q + m + b by omega, shift])]
  refine sum_subset (range_subset_range.2 (by omega)) fun m _ hm => ?_
  rw [mem_range] at hm
  rw [past o (q + m) (by omega) bo (by omega), mul_zero]

end SkewExistenceAyb.CellComp
