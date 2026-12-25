/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ForceInputs.WeightedNode
import SkewExistenceAyb.CoreA.WholeForce

/-!
# The low value of `eq:opposite-node`

`Y = C_F - C_B` with one unit `G`, of reach `e`.  When the entries of row `z + w` past column `z`
repeat those of row `w`, the columns of `Q° = Y M_G` at `t ≥ z` repeat too, and commuting the
partial derivatives gives `[Y]_{z+w, J} ∈ K₀`, the field of the letters below `z`, for
`w + e < J`.
-/

namespace SkewExistenceAyb.ForceInputs

open Finset Matrix SkewGluing SkewExistenceAyb SkewExistenceAyb.LastColumn
open PowerSeries (coeff)

variable {A F B : Diagram} {N : ℕ}

/-- The kernel entries use no letter beyond the span. -/
theorem dM_kernelM_eq_zero (hA : IsConnectedSkew A) (hN : span A = N)
    (hN' : span (rotate A) = N) (t : ℕ+) (ht : N < (t : ℕ)) : dM t (kernelM hA hN) = 0 := by
  have Z : toep N (PowerSeries.X ^ (t : ℕ) : PowerSeries HField) = 0 := by
    ext i j
    have := i.isLt
    simp only [toep, of_apply, Matrix.zero_apply, PowerSeries.coeff_X_pow]
    split_ifs <;> first | rfl | omega
  have unit : ∀ (D : Diagram) (hD : IsConnectedSkew D), span D = N →
      dM t (toep N (uS hD)⁻¹) = 0 := by
    intro D hD sD
    have dU : dM t (toep N (uS hD)) = 0 := by
      have e : dS t (uS hD) = 0 := by
        ext n
        simp only [dS, PowerSeries.coeff_mk, map_zero, uS]
        exact dh_uA hD (by omega) n
      rw [dM_toep, e]
      ext i j
      simp [toep]
    have one : toep N (uS hD) * toep N (uS hD)⁻¹ = 1 := by rw [toep_mul, uS_mul_inv, toep_one]
    have one' : toep N (uS hD)⁻¹ * toep N (uS hD) = 1 := by rw [toep_comm, one]
    have h := congrArg (dM t) one
    rw [dM_mul, dM_one, dU, Matrix.zero_mul, zero_add] at h
    have h' := congrArg (toep N (uS hD)⁻¹ * ·) h
    simpa only [← Matrix.mul_assoc, one', Matrix.one_mul, Matrix.mul_zero] using h'
  have dL : dM t (lM hA hN) = 0 := by
    rw [dM_lM, Z, Matrix.mul_zero, Matrix.zero_mul, neg_zero]
  have du := unit A hA hN
  have dv : dM t (toep N (rightUnit hA)⁻¹) = 0 := unit _ (isConnectedSkew_rotate hA) hN'
  rw [kernelM_eq, dM_neg, dM_mul, dM_mul, du, dL, dv]
  simp

/-- `(Y M_{G})_{i t}`, the column `t` of `Q°`. -/
noncomputable def logColumn (Y : ℕ → ℕ → HField) (G : PowerSeries HField) (e i t : ℕ) : HField :=
  ∑ k ∈ Icc t (i + e), Y i k * coeff (k - t) G

/-- `Y = Q° M_{1/G}` on the rows of reach `e`. -/
theorem eq_sum_logColumn (Y : ℕ → ℕ → HField) (G : PowerSeries HField)
    (G0 : PowerSeries.constantCoeff G ≠ 0) {e I J : ℕ} (reach : ∀ i k, i + e < k → Y i k = 0) :
    Y I J = ∑ s ∈ Icc J (I + e), logColumn Y G e I s * coeff (s - J) G⁻¹ := by
  have delta : ∀ k, J ≤ k → ∑ s ∈ Icc J k, coeff (k - s) G * coeff (s - J) G⁻¹
      = if k = J then 1 else 0 := by
    intro k hk
    have h := congrArg (coeff (k - J)) (PowerSeries.inv_mul_cancel G G0)
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      PowerSeries.coeff_one] at h
    rw [show Icc J k = Ico J (k + 1) by ext; simp [mem_Icc, mem_Ico], sum_Ico_eq_sum_range,
      show k + 1 - J = (k - J).succ by omega]
    rw [show (if k = J then (1 : HField) else 0) = if k - J = 0 then 1 else 0 from
      if_congr (by omega) rfl rfl, ← h]
    refine sum_congr rfl fun q hq => ?_
    rw [mem_range] at hq
    rw [mul_comm, show J + q - J = q by omega, show k - (J + q) = k - J - q by omega]
  symm
  simp only [logColumn, sum_mul]
  rw [sum_comm' (t' := Icc J (I + e)) (s' := fun k => Icc J k)
    (fun s k => by simp only [mem_Icc]; omega)]
  rw [sum_congr rfl fun k hk => show ∑ s ∈ Icc J k, Y I k * coeff (k - s) G * coeff (s - J) G⁻¹
      = if k = J then Y I J else 0 by
    simp only [mul_assoc]
    rw [← mul_sum, delta k (mem_Icc.1 hk).1]
    split_ifs with h
    · rw [h, mul_one]
    · rw [mul_zero]]
  rw [sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [mem_Icc] at h
    exact (reach I J (by omega)).symm

/-- **The column of input `0`** (the Euler relation): `Q_{i0} = -∑_{t ≥ 1} h_t Q_{it}`. -/
theorem qM_column_zero (hA : IsConnectedSkew A) (hN : span A = N) (i : Fin (N + 1)) :
    qM hA hN i 0 = -∑ t : Fin N, coeff i.val (qS hA ⟨t.val + 1, Nat.succ_pos _⟩)
      * hK (t.val + 1) := by
  have h := congrFun (qM_mulVec_hS hA hN) i
  have h0 : vec N hS 0 = 1 := by
    simp only [vec, hS, PowerSeries.coeff_mk, Fin.val_zero, hK, hPos_zero, map_one]
  change (∑ j, qM hA hN i j * vec N hS j) = 0 at h
  rw [Fin.sum_univ_succ, h0, mul_one] at h
  rw [eq_neg_iff_add_eq_zero, ← h]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  have := t.isLt
  have c : qM hA hN i t.succ = coeff i.val (qS hA ⟨t.val + 1, Nat.succ_pos _⟩) := by
    have e : (Pi.single t.succ 1 : Fin (N + 1) → HField) = eVec N (t.val + 1) := by
      funext j
      simp only [eVec, vec, PowerSeries.coeff_X_pow, Pi.single_apply, Fin.ext_iff, Fin.val_succ]
    have q := congrFun (qM_mulVec_eVec hA hN ⟨t.val + 1, Nat.succ_pos _⟩) i
    change (qM hA hN *ᵥ eVec N (t.val + 1)) i = _ at q
    rw [← e, mulVec_single_one] at q
    exact q
  rw [c]
  simp only [vec, hS, PowerSeries.coeff_mk, Fin.val_succ]

/-- The column `t` of `Q_A = C_A M_G` through the kernel entries. -/
theorem kernelM_mul_unit_eq (hA : IsConnectedSkew A) (hN : span A = N) :
    kernelM hA hN * toep N (wS hA) = qM hA hN := by
  have cancel : (rightUnit hA)⁻¹ * wS hA = uS hA := by
    unfold wS rightUnit
    rw [mul_comm (uS hA), ← mul_assoc,
      PowerSeries.inv_mul_cancel _ (constantCoeff_uS _), one_mul]
  rw [kernelM_eq, qM, Matrix.neg_mul, Matrix.mul_assoc, toep_mul, cancel]

/-- The column `0` of `Q°` as a difference of the two columns. -/
theorem pair_column_zero (hF : IsConnectedSkew F) (hB : IsConnectedSkew B) (hNF : span F = N)
    (hNB : span B = N) (unit : wS hF = wS hB) {e i : ℕ} (hi : i ≤ N)
    (reach : ∀ i k, i + e < k → pairY hF hB hNF hNB i k = 0) :
    logColumn (pairY hF hB hNF hNB) (wS hF) e i 0
      = qM hF hNF ⟨i, by omega⟩ 0 - qM hB hNB ⟨i, by omega⟩ 0 := by
  rw [← kernelM_mul_unit_eq hF hNF, ← kernelM_mul_unit_eq hB hNB, ← unit, ← Matrix.sub_apply,
    ← Matrix.sub_mul]
  have full : ((kernelM hF hNF - kernelM hB hNB) * toep N (wS hF)) ⟨i, by omega⟩ 0
      = ∑ k ∈ range (N + 1), pairY hF hB hNF hNB i k * coeff k (wS hF) := by
    rw [mul_apply, ← Fin.sum_univ_eq_sum_range
      (fun k => pairY hF hB hNF hNB i k * coeff k (wS hF))]
    refine sum_congr rfl fun k _ => ?_
    rw [pairY, ent_of_lt _ (by omega) k.isLt]
    simp only [toep, of_apply, Fin.zero_le, ite_true, Fin.val_zero, Nat.sub_zero]
  rw [full]
  unfold logColumn
  simp only [Nat.sub_zero]
  rw [show Icc 0 (i + e) = range (i + e + 1) by ext; simp]
  rcases le_total (i + e) N with h | h
  · refine sum_subset (range_mono (by omega)) fun k _ hk => ?_
    rw [mem_range] at hk
    rw [reach i k (by omega), zero_mul]
  · refine (sum_subset (range_mono (by omega)) fun k _ hk => ?_).symm
    rw [mem_range] at hk
    have : pairY hF hB hNF hNB i k = 0 := by rw [pairY, ent, dite_eq_right (by omega)]
    rw [this, zero_mul]

/-- **The low value of `eq:opposite-node`.**  `F`, `B` of span `N` with one unit `G`,
`Y = C_F - C_B` of reach `e`; `w + e < J`; the entries `[Y]_{z+w, z+h}` are `[Y]_{w, h}` for
`h ≤ w + e`; the coefficients of `1/G` through `z + w + e - J` lie in `K₀`.  Then
`[Y]_{z+w, J} ∈ K₀`, the letters below `z`. -/
theorem low_value (hF : IsConnectedSkew F) (hB : IsConnectedSkew B) (hNF : span F = N)
    (hNB : span B = N) (hNF' : span (rotate F) = N) (hNB' : span (rotate B) = N)
    (unit : wS hF = wS hB) {e z w J : ℕ}
    (reach : ∀ i k, i + e < k → pairY hF hB hNF hNB i k = 0)
    (shift : ∀ h ≤ w + e, pairY hF hB hNF hNB (z + w) (z + h) = pairY hF hB hNF hNB w h)
    (letters : ∀ m ≤ z + w + e - J, coeff m (wS hF)⁻¹ ∈ lettersBefore z)
    (hJ : w + e < J) (IN : z + w + e ≤ N) (JN : J ≤ N) :
    pairY hF hB hNF hNB (z + w) J ∈ lettersBefore z := by
  intro t zt
  set Y := pairY hF hB hNF hNB with hY
  by_cases tN : N < (t : ℕ)
  · have e1 := congrFun (congrFun (dM_kernelM_eq_zero hF hNF hNF' t tN)
      ⟨z + w, by omega⟩) ⟨J, by omega⟩
    have e2 := congrFun (congrFun (dM_kernelM_eq_zero hB hNB hNB' t tN)
      ⟨z + w, by omega⟩) ⟨J, by omega⟩
    simp only [dM, map_apply, Matrix.zero_apply] at e1 e2
    rw [hY, pairY, ent_of_lt _ (by omega) (by omega), Matrix.sub_apply, dh_sub, e1, e2,
      sub_zero]
  have J0 : 0 < J := by omega
  have G0 : PowerSeries.constantCoeff (wS hF) ≠ 0 := by
    unfold wS
    rw [map_mul]
    exact mul_ne_zero (constantCoeff_uS _) (constantCoeff_uS _)
  have col : ∀ (i : ℕ), i ≤ N → ∀ s : ℕ+, (s : ℕ) ≤ N →
      logColumn Y (wS hF) e i s = coeff i (qS hF s) - coeff i (qS hB s) := fun i hi s hs =>
    pair_column hF hB hNF hNB unit hi reach s hs
  -- the column `t` at row `z + w` is the column `t - z` at row `w`
  have down : logColumn Y (wS hF) e (z + w) t = logColumn Y (wS hF) e w ((t : ℕ) - z) := by
    unfold logColumn
    rw [show z + w + e = z + (w + e) by omega]
    conv_lhs => rw [show (t : ℕ) = z + ((t : ℕ) - z) by omega]
    rw [← map_add_left_Icc, sum_map]
    refine sum_congr rfl fun h hh => ?_
    rw [mem_Icc] at hh
    rw [addLeftEmbedding_apply, shift h hh.2,
      show z + h - (z + ((t : ℕ) - z)) = h - ((t : ℕ) - z) by omega]
  -- columns past the reach vanish
  have zero : ∀ s : ℕ+, J ≤ (s : ℕ) → (s : ℕ) ≤ N →
      coeff w (qS hF s) - coeff w (qS hB s) = 0 := by
    intro s Js sN
    rw [← col w (by omega) s sN, logColumn, Icc_eq_empty (by omega), sum_empty]
  have flat : ∀ s : ℕ+, J ≤ (s : ℕ) → (s : ℕ) ≤ N →
      dh s (logColumn Y (wS hF) e w ((t : ℕ) - z)) = 0 := by
    intro s Js sN
    have mixed : ∀ a : ℕ+, dh s (coeff w (qS hF a) - coeff w (qS hB a))
        = dh a (coeff w (qS hF s) - coeff w (qS hB s)) := fun a => by
      rw [dh_sub, dh_sub, dh_coeff_qS_comm hF, dh_coeff_qS_comm hB]
    rcases Nat.eq_zero_or_pos ((t : ℕ) - z) with tz | tz
    · rw [tz, pair_column_zero hF hB hNF hNB unit (by omega) reach, qM_column_zero,
        qM_column_zero, neg_sub_neg, dh_sub, dh_sum, dh_sum, sub_eq_zero]
      have z0 : ∑ a : Fin N, (dh s (coeff w (qS hF ⟨a.val + 1, Nat.succ_pos _⟩)
            - coeff w (qS hB ⟨a.val + 1, Nat.succ_pos _⟩))) * hK (a.val + 1) = 0 :=
        sum_eq_zero fun a _ => by
          have m := (mixed ⟨a.val + 1, Nat.succ_pos _⟩).trans
            ((congrArg _ (zero s Js sN)).trans (dh_zero _))
          exact (congrArg (· * hK (a.val + 1)) m).trans (zero_mul _)
      have z1 : ∑ a : Fin N, (coeff w (qS hF ⟨a.val + 1, Nat.succ_pos _⟩)
            - coeff w (qS hB ⟨a.val + 1, Nat.succ_pos _⟩)) * dh s (hK (a.val + 1)) = 0 := by
        refine sum_eq_zero fun a _ => ?_
        rw [dh_hK]
        split_ifs with h
        · have : (⟨a.val + 1, Nat.succ_pos _⟩ : ℕ+) = s := PNat.coe_injective h
          rw [this, zero s Js sN, zero_mul]
        · rw [mul_zero]
      refine (sub_eq_zero.1 ?_).symm
      rw [← sum_sub_distrib]
      calc _ = ∑ a : Fin N, ((dh s (coeff w (qS hF ⟨a.val + 1, Nat.succ_pos _⟩)
              - coeff w (qS hB ⟨a.val + 1, Nat.succ_pos _⟩))) * hK (a.val + 1)
            + (coeff w (qS hF ⟨a.val + 1, Nat.succ_pos _⟩)
              - coeff w (qS hB ⟨a.val + 1, Nat.succ_pos _⟩)) * dh s (hK (a.val + 1))) :=
            sum_congr rfl fun a _ => by rw [dh_mul, dh_mul, dh_sub]; ring
        _ = 0 := by rw [sum_add_distrib, z0, z1, add_zero]
    · have tN' : (t : ℕ) - z ≤ N := by omega
      refine (congrArg (dh s) (col w (by omega) ⟨_, tz⟩ tN')).trans ?_
      exact (mixed _).trans ((congrArg _ (zero s Js sN)).trans (dh_zero _))
  rw [eq_sum_logColumn Y (wS hF) G0 reach (I := z + w) (J := J), dh_sum]
  refine sum_eq_zero fun s hs => ?_
  rw [mem_Icc] at hs
  have s0 : 0 < s := by omega
  have sN : s ≤ N := by omega
  have partial_t : dh t (logColumn Y (wS hF) e (z + w) s) = 0 := by
    have h1 := col (z + w) (by omega) ⟨s, s0⟩ sN
    have h2 := col (z + w) (by omega) t (by omega)
    have swap : dh t (logColumn Y (wS hF) e (z + w) s)
        = dh ⟨s, s0⟩ (logColumn Y (wS hF) e (z + w) t) := by
      refine (congrArg (dh t) h1).trans (Eq.trans ?_ (congrArg (dh ⟨s, s0⟩) h2).symm)
      exact (dh_sub _ _ _).trans ((congrArg₂ (· - ·) (dh_coeff_qS_comm hF t ⟨s, s0⟩ _)
        (dh_coeff_qS_comm hB t ⟨s, s0⟩ _)).trans (dh_sub _ _ _).symm)
    rw [swap, down]
    exact flat ⟨s, s0⟩ hs.1 sN
  rw [dh_mul, partial_t, zero_mul, zero_add, letters _ (by omega) t zt, mul_zero]

end SkewExistenceAyb.ForceInputs
