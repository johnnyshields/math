/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ForceInputs.Nabla
import SkewExistenceAyb.Boundary.Width

/-!
# `eq:weighted-node` of `subsec:charge-derivative`

`Y = C_F - C_B` in exponent coordinates and `G = U_F U_{F*} = U_B U_{B*}`.  The columns of
`Q° = Y M_G` are the logarithmic derivatives `∂_{h_t} log (U_F / U_B)`, so their partials commute.
With the reach bound on the rows of `Y`, this gives `eq:weighted-node`.
-/

namespace SkewExistenceAyb.ForceInputs

open Finset Matrix SkewGluing SkewExistenceAyb SkewExistenceAyb.LastColumn
open PowerSeries (coeff)

variable {A F B : Diagram} {N : ℕ}

/-- The mixed partials of `log U_A` commute. -/
theorem dh_coeff_qS_comm (hA : IsConnectedSkew A) (a b : ℕ+) (i : ℕ) :
    dh a (coeff i (qS hA b)) = dh b (coeff i (qS hA a)) := by
  have hU := constantCoeff_uS hA
  set U := uS hA
  have mul : ∀ (l : ℕ+) (f g : PowerSeries HField), dS l (f * g) = dS l f * g + f * dS l g := by
    intro l f g
    ext n
    simp only [dS, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_mul, dh_sum, dh_mul,
      sum_add_distrib]
  have one : ∀ l : ℕ+, dS l (1 : PowerSeries HField) = 0 := fun l => by
    ext n
    simp only [dS, PowerSeries.coeff_mk, PowerSeries.coeff_one, map_zero]
    split_ifs
    · exact dh_one l
    · exact dh_zero l
  have inv : ∀ l : ℕ+, dS l U⁻¹ = -(dS l U * U⁻¹ * U⁻¹) := by
    intro l
    have h := congrArg (dS l) (PowerSeries.mul_inv_cancel U hU)
    rw [mul, one] at h
    have h' := congrArg (U⁻¹ * ·) h
    simp only [mul_add, mul_zero, ← mul_assoc, PowerSeries.inv_mul_cancel U hU, one_mul] at h'
    linear_combination h'
  have comm : dS a (dS b U) = dS b (dS a U) := by
    ext n
    simp only [dS, PowerSeries.coeff_mk]
    exact dh_comm _ _ _
  have key : dS a (qS hA b) = dS b (qS hA a) := by
    change dS a (dS b U * U⁻¹) = dS b (dS a U * U⁻¹)
    rw [mul, mul, inv, inv, comm]
    ring
  have := congrArg (coeff i) key
  simpa only [dS, PowerSeries.coeff_mk] using this

/-- **The columns of `C_A M_G`**, `G = U_A U_{A*}`, are those of `∂ log U_A`. -/
theorem kernelM_mul_unit (hA : IsConnectedSkew A) (hN : span A = N) (i : Fin (N + 1)) (t : ℕ+)
    (ht : (t : ℕ) ≤ N) :
    (kernelM hA hN * toep N (wS hA)) i ⟨t, by omega⟩ = coeff i.val (qS hA t) := by
  have q : kernelM hA hN * toep N (wS hA) = qM hA hN := by
    have cancel : (rightUnit hA)⁻¹ * wS hA = uS hA := by
      unfold wS rightUnit
      rw [mul_comm (uS hA), ← mul_assoc,
        PowerSeries.inv_mul_cancel _ (constantCoeff_uS _), one_mul]
    rw [kernelM_eq, qM, Matrix.neg_mul, Matrix.mul_assoc, toep_mul, cancel]
  have e : (Pi.single ⟨t, by omega⟩ 1 : Fin (N + 1) → HField) = eVec N t := by
    funext j
    simp only [eVec, vec, PowerSeries.coeff_X_pow, Pi.single_apply, Fin.ext_iff]
  have h := congrFun (qM_mulVec_eVec hA hN t) i
  rw [← e, mulVec_single_one] at h
  rw [q]
  exact h

/-- **`eq:weighted-node`**, for a matrix `Y` and unit `G` with commuting columns. -/
theorem weighted_node_of_comm (Y : ℕ → ℕ → HField) (G : PowerSeries HField)
    (G0 : PowerSeries.constantCoeff G ≠ 0) {e x z t I J : ℕ} (t0 : 0 < t) (tz : 0 < z + t)
    (reach : ∀ i k, i + e < k → Y i k = 0)
    (comm : ∀ (i : ℕ) (s : ℕ) (hs : 0 < s), i = I ∨ i = x → J ≤ s → s ≤ I + e →
      ∀ a : ℕ+, (a : ℕ) = t ∨ (a : ℕ) = z + t →
      dh a (∑ k ∈ Icc s (i + e), Y i k * coeff (k - s) G)
        = dh ⟨s, hs⟩ (∑ k ∈ Icc (a : ℕ) (i + e), Y i k * coeff (k - a) G))
    (letters : ∀ m ≤ I + e - J, dh ⟨z + t, tz⟩ (coeff m G⁻¹) = 0)
    (hI : I = z + x) (J0 : 0 < J) (hJ : x + e < J) :
    dh ⟨z + t, tz⟩ (Y I J)
      = ∑ s ∈ (Icc J (I + e)).attach, coeff (s.1 - J) G⁻¹
          * dh ⟨s.1, lt_of_lt_of_le J0 (mem_Icc.1 s.2).1⟩
              (∑ i ∈ Icc t (x + e), coeff (i - t) G * (Y I (z + i) - Y x i)) := by
  set Q : ℕ → ℕ → HField := fun i s => ∑ k ∈ Icc s (i + e), Y i k * coeff (k - s) G with hQ
  -- `Y = Q° M_{1/G}`
  have inv : Y I J = ∑ s ∈ Icc J (I + e), Q I s * coeff (s - J) G⁻¹ := by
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
    simp only [hQ, sum_mul]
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
  -- the difference of two columns
  have diff : ∑ i ∈ Icc t (x + e), coeff (i - t) G * (Y I (z + i) - Y x i)
      = Q I (z + t) - Q x t := by
    simp only [hQ, mul_sub, sum_sub_distrib]
    congr 1
    · rw [show I + e = z + (x + e) by omega, ← map_add_left_Icc, sum_map]
      refine sum_congr rfl fun i _ => ?_
      rw [addLeftEmbedding_apply, mul_comm, show z + i - (z + t) = i - t by omega]
    · exact sum_congr rfl fun i _ => mul_comm _ _
  rw [inv, dh_sum ⟨z + t, tz⟩, ← sum_attach (Icc J (I + e))]
  refine sum_congr rfl fun s _ => ?_
  have hs := mem_Icc.1 s.2
  have s0 : 0 < s.1 := lt_of_lt_of_le J0 hs.1
  refine (dh_mul _ _ _).trans ?_
  rw [letters _ (by omega), mul_zero, add_zero, mul_comm, diff, dh_sub ⟨s.1, s0⟩]
  have h1 := comm I s.1 s0 (Or.inl rfl) hs.1 hs.2 ⟨z + t, tz⟩ (Or.inr rfl)
  have h2 := comm x s.1 s0 (Or.inr rfl) hs.1 hs.2 ⟨t, t0⟩ (Or.inl rfl)
  have zero : Q x s.1 = 0 := by
    simp only [hQ]
    rw [Icc_eq_empty (by omega), sum_empty]
  have h3 : dh ⟨s.1, s0⟩ (Q x t) = 0 := by
    refine h2.symm.trans ?_
    change dh ⟨t, t0⟩ (Q x s.1) = 0
    rw [zero]
    exact dh_zero _
  rw [h3, sub_zero]
  exact congrArg _ h1

/-- `Y = C_F - C_B`, zero off the square. -/
noncomputable def pairY (hF : IsConnectedSkew F) (hB : IsConnectedSkew B) (hNF : span F = N)
    (hNB : span B = N) (i j : ℕ) : HField :=
  ent (kernelM hF hNF - kernelM hB hNB) i j

/-- The column `s` of `[C_F - C_B] M_G` is the difference of the columns of `∂ log U`. -/
theorem pair_column (hF : IsConnectedSkew F) (hB : IsConnectedSkew B) (hNF : span F = N)
    (hNB : span B = N) (unit : wS hF = wS hB) {e i : ℕ} (hi : i ≤ N)
    (reach : ∀ i k, i + e < k → pairY hF hB hNF hNB i k = 0) (s : ℕ+) (hs : (s : ℕ) ≤ N) :
    ∑ k ∈ Icc (s : ℕ) (i + e), pairY hF hB hNF hNB i k * coeff (k - s) (wS hF)
      = coeff i (qS hF s) - coeff i (qS hB s) := by
  have hF' := kernelM_mul_unit hF hNF ⟨i, by omega⟩ s hs
  have hB' := kernelM_mul_unit hB hNB ⟨i, by omega⟩ s hs
  rw [← unit] at hB'
  have full : ((kernelM hF hNF - kernelM hB hNB) * toep N (wS hF)) ⟨i, by omega⟩ ⟨s, by omega⟩
      = ∑ k ∈ Icc (s : ℕ) N, pairY hF hB hNF hNB i k * coeff (k - s) (wS hF) := by
    rw [mul_apply]
    have term : ∀ k : Fin (N + 1), (kernelM hF hNF - kernelM hB hNB) ⟨i, by omega⟩ k
          * toep N (wS hF) k ⟨s, by omega⟩
        = if (s : ℕ) ≤ k.val then pairY hF hB hNF hNB i k.val * coeff (k.val - s) (wS hF)
          else 0 := by
      intro k
      have := k.isLt
      rw [pairY, ent_of_lt _ (by omega) k.isLt]
      simp only [toep, of_apply, Fin.le_def, mul_ite, mul_zero]
    rw [sum_congr rfl fun k _ => term k,
      Fin.sum_univ_eq_sum_range (fun k => if (s : ℕ) ≤ k
        then pairY hF hB hNF hNB i k * coeff (k - s) (wS hF) else 0), ← sum_filter]
    exact sum_congr (by ext k; simp only [mem_filter, mem_range, mem_Icc]; omega) fun _ _ => rfl
  rw [← hF', ← hB', ← Matrix.sub_apply, ← Matrix.sub_mul, full]
  rcases le_total (i + e) N with h | h
  · refine sum_subset (Icc_subset_Icc le_rfl h) fun k hk hk' => ?_
    rw [mem_Icc] at hk hk'
    rw [reach i k (by omega), zero_mul]
  · refine (sum_subset (Icc_subset_Icc le_rfl h) fun k hk hk' => ?_).symm
    rw [mem_Icc] at hk hk'
    have : pairY hF hB hNF hNB i k = 0 := by
      rw [pairY, ent, dite_eq_right (by omega)]
    rw [this, zero_mul]

/-- **`eq:weighted-node`.**  `F`, `B` of span `N` with one unit `G`, `Y = C_F - C_B` of reach `e`,
`I = z + x`, `x + e < J`, `0 < t`, and the coefficients of `1/G` through `I + e - J` independent of
`h_{z+t}`.  Then
`∂_{h_{z+t}} Y_{IJ} = ∑_{s=J}^{I+e} (1/G)[s-J] ∂_{h_s} (∑_{i=t}^{x+e} G[i-t] W_i)`,
`W_i = Y_{I,z+i} - Y_{x,i}`. -/
theorem weighted_node (hF : IsConnectedSkew F) (hB : IsConnectedSkew B) (hNF : span F = N)
    (hNB : span B = N) (unit : wS hF = wS hB) {e x z t I J : ℕ} (t0 : 0 < t) (tz : 0 < z + t)
    (reach : ∀ i k, i + e < k → pairY hF hB hNF hNB i k = 0)
    (letters : ∀ m ≤ I + e - J, dh ⟨z + t, tz⟩ (coeff m (wS hF)⁻¹) = 0)
    (hI : I = z + x) (J0 : 0 < J) (hJ : x + e < J) (IN : I + e ≤ N) (tN : z + t ≤ N) :
    dh ⟨z + t, tz⟩ (pairY hF hB hNF hNB I J)
      = ∑ s ∈ (Icc J (I + e)).attach, coeff (s.1 - J) (wS hF)⁻¹
          * dh ⟨s.1, lt_of_lt_of_le J0 (mem_Icc.1 s.2).1⟩
              (∑ i ∈ Icc t (x + e), coeff (i - t) (wS hF)
                * (pairY hF hB hNF hNB I (z + i) - pairY hF hB hNF hNB x i)) := by
  refine weighted_node_of_comm _ _ ?_ t0 tz reach ?_ letters hI J0 hJ
  · unfold wS
    rw [map_mul]
    exact mul_ne_zero (constantCoeff_uS _) (constantCoeff_uS _)
  · intro i s s0 hi hJs hsI a ha
    have iN : i ≤ N := by omega
    have aN : (a : ℕ) ≤ N := by omega
    have h1 := pair_column hF hB hNF hNB unit iN reach ⟨s, s0⟩ (show s ≤ N by omega)
    have h2 := pair_column hF hB hNF hNB unit iN reach a aN
    refine (congrArg (dh a) h1).trans (Eq.trans ?_ (congrArg (dh ⟨s, s0⟩) h2).symm)
    exact (dh_sub _ _ _).trans ((congrArg₂ (· - ·) (dh_coeff_qS_comm hF a ⟨s, s0⟩ i)
      (dh_coeff_qS_comm hB a ⟨s, s0⟩ i)).trans (dh_sub _ _ _).symm)

end SkewExistenceAyb.ForceInputs
