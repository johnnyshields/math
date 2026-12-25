/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ForceInputs.WeightedNode
import SkewExistenceAyb.ForceInputs.LowValue
import SkewExistenceAyb.Coefficient.LagCorner

/-!
# Kernel facts used in `subsec:charge-derivative`

A cut kills the kernel entries across it, no letter beyond the span occurs, and for two diagrams
with one `G = U_A U_{A*}` the kernel differences of the turns are opposite.
-/

namespace SkewExistenceAyb.DescLoad

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.LastColumn SkewExistenceAyb.ForceInputs SkewExistenceAyb.Coefficient
open PowerSeries (coeff)

variable {A F B : Diagram} {N : ℕ}

/-- **The before-cuts.**  A cut at `c` kills the kernel entries across it. -/
theorem kernelEntry_eq_zero_of_cut (hA : IsConnectedSkew A) (hN : span A = N) {c i j : ℕ}
    (cut : IsCut A c) (ic : i ≤ c) (cj : c < j) (jN : j ≤ N) : kernelEntry hA hN i j = 0 := by
  have iN : i < N + 1 := by omega
  have j1 : j < N + 1 := by omega
  have h := congrFun (congrFun (kernelM_eq hA hN) ⟨i, iN⟩) ⟨j, j1⟩
  change kernelEntry hA hN i j = _ at h
  rw [h, Matrix.neg_apply, neg_eq_zero, mul_apply]
  refine sum_eq_zero fun q _ => ?_
  by_cases cq : c < q.val
  swap
  · have : toep N (rightUnit hA)⁻¹ q ⟨j, j1⟩ = 0 := by
      simp only [toep, of_apply, Fin.le_def]
      rw [ite_eq_right (by omega)]
    rw [this, mul_zero]
  rw [mul_apply, sum_eq_zero, zero_mul]
  intro p _
  by_cases pi : p.val ≤ i
  · rw [lM_eq_zero_of_cut hA hN cut (show p.val ≤ c by omega) cq, mul_zero]
  · have : toep N (uS hA)⁻¹ ⟨i, iN⟩ p = 0 := by
      simp only [toep, of_apply, Fin.le_def]
      rw [ite_eq_right pi]
    rw [this, zero_mul]

/-- No letter beyond the span occurs in a kernel entry. -/
theorem dh_kernelEntry_far (hA : IsConnectedSkew A) (hN : span A = N) (hN' : span (rotate A) = N)
    (t : ℕ+) (ht : N < (t : ℕ)) {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    dh t (kernelEntry hA hN i j) = 0 :=
  congrFun (congrFun (dM_kernelM_eq_zero hA hN hN' t ht) ⟨i, by omega⟩) ⟨j, by omega⟩

/-- `∂ log G = ∂ log U_A + ∂ log U_{A*}`. -/
theorem dS_wS (hA : IsConnectedSkew A) (t : ℕ+) :
    dS t (wS hA) = (qS hA t + qS (isConnectedSkew_rotate hA) t) * wS hA := by
  have mul : ∀ (f g : PowerSeries HField), dS t (f * g) = dS t f * g + f * dS t g := by
    intro f g
    ext n
    simp only [dS, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_mul, dh_sum, dh_mul,
      sum_add_distrib]
  have cancel : ∀ (D : Diagram) (hD : IsConnectedSkew D), qS hD t * uS hD = dS t (uS hD) := by
    intro D hD
    rw [qS, mul_assoc, PowerSeries.inv_mul_cancel _ (constantCoeff_uS hD), mul_one]
  unfold wS
  rw [mul, ← cancel, ← cancel]
  ring

theorem wS_rotate (hA : IsConnectedSkew A) : wS (isConnectedSkew_rotate hA) = wS hA := by
  unfold wS
  rw [rotate_rotate_uS, mul_comm]

theorem constantCoeff_wS (hA : IsConnectedSkew A) : PowerSeries.constantCoeff (wS hA) = 1 := by
  unfold wS
  rw [map_mul, constantCoeff_uS_one, constantCoeff_uS_one, mul_one]

/-- **The turn of the comparison.**  `F`, `B` with one `G`:
`[C_{F*} - C_{B*}]_{ij} = -[C_F - C_B]_{ij}` for `j ≥ 1`. -/
theorem kernelEntry_turn_sub (hF : IsConnectedSkew F) (hB : IsConnectedSkew B) (hNF : span F = N)
    (hNB : span B = N) (hNF' : span (rotate F) = N) (hNB' : span (rotate B) = N)
    (unit : wS hF = wS hB) {i j : ℕ} (hi : i ≤ N) (j0 : 0 < j) (hj : j ≤ N) :
    kernelEntry (isConnectedSkew_rotate hF) hNF' i j
        - kernelEntry (isConnectedSkew_rotate hB) hNB' i j
      = -(kernelEntry hF hNF i j - kernelEntry hB hNB i j) := by
  set M : Matrix (Fin (N + 1)) (Fin (N + 1)) HField :=
    (kernelM (isConnectedSkew_rotate hF) hNF' - kernelM (isConnectedSkew_rotate hB) hNB')
      + (kernelM hF hNF - kernelM hB hNB) with hM
  have G0 : PowerSeries.constantCoeff (wS hF) ≠ 0 := by
    rw [constantCoeff_wS]
    exact one_ne_zero
  have zero : ∀ (p : Fin (N + 1)) (t : Fin (N + 1)), 0 < t.val → (M * toep N (wS hF)) p t = 0 := by
    intro p t t0
    set s : ℕ+ := ⟨t.val, t0⟩ with hs
    have sN : (s : ℕ) ≤ N := Nat.le_of_lt_succ t.isLt
    have h1 := kernelM_mul_unit hF hNF p s sN
    have h2 := kernelM_mul_unit hB hNB p s sN
    have h3 := kernelM_mul_unit (isConnectedSkew_rotate hF) hNF' p s sN
    have h4 := kernelM_mul_unit (isConnectedSkew_rotate hB) hNB' p s sN
    rw [← unit] at h2
    rw [wS_rotate hF] at h3
    rw [wS_rotate hB, ← unit] at h4
    have logs : qS hF s + qS (isConnectedSkew_rotate hF) s
        = qS hB s + qS (isConnectedSkew_rotate hB) s := by
      have a := dS_wS hF s
      have b := dS_wS hB s
      rw [← unit, a] at b
      refine mul_right_cancel₀ (fun c => G0 ?_) b
      rw [c, map_zero]
    have c := congrArg (coeff p.val) logs
    rw [map_add, map_add] at c
    have e : (⟨(s : ℕ), by omega⟩ : Fin (N + 1)) = t := Fin.ext rfl
    rw [e] at h1 h2 h3 h4
    rw [hM, Matrix.add_mul, Matrix.sub_mul, Matrix.sub_mul]
    simp only [Matrix.add_apply, Matrix.sub_apply, h1, h2, h3, h4]
    linear_combination c
  have back : M = M * toep N (wS hF) * toep N (wS hF)⁻¹ := by
    rw [Matrix.mul_assoc, toep_mul, PowerSeries.mul_inv_cancel _ G0, toep_one, Matrix.mul_one]
  have iN : i < N + 1 := by omega
  have jN : j < N + 1 := by omega
  have entry : M ⟨i, iN⟩ ⟨j, jN⟩ = 0 := by
    rw [back, mul_apply]
    refine sum_eq_zero fun t _ => ?_
    by_cases tj : j ≤ t.val
    · rw [zero _ t (by omega), zero_mul]
    · have : toep N (wS hF)⁻¹ t ⟨j, jN⟩ = 0 := by
        simp only [toep, of_apply, Fin.le_def]
        rw [ite_eq_right tj]
      rw [this, mul_zero]
  exact eq_neg_of_add_eq_zero_left entry

end SkewExistenceAyb.DescLoad
