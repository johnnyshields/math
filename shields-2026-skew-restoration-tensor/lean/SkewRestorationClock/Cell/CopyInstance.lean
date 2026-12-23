/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CopyInstance.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.CopyPair

/-!
# An instance of `CellRead`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:cell-blocks`): non-vacuity of the hypotheses of `cell_blocks_pair`.

`fw_of_agree`: the first-window equality `coeff_k (U_A / U) = 0` for `1 ≤ k < p` follows from the
agreement of `U_A` and `U` through degree `p - 1`.

`cellReadExample`: `p = 2`, `w = 1`, `n = 6`, over `ℚ` with `H = 1 + z + z² + 2 z³ + 3 z⁴`; the
selection `C = {1, 2}`, `I = {3, 4}` (columns and rows of the Toeplitz square), whose padded
inverse `Lq` is invariant under the antidiagonal transpose, and the cell `[1, 4]`.  The first
window equality `L(2,4)/L(1,4) = U_1 = -1` holds because
`h₁² h₄ - 2 h₁ h₂ h₃ + h₂³ = 0`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewRestorationClock.Operators SkewRestorationClock.Domino Matrix Finset PowerSeries

theorem fw_of_agree {K : Type*} [Field K] {U Cu : K⟦X⟧} {p : ℕ}
    (hag : ∀ k, k < p → coeff k Cu = coeff k U) {k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p)
    (hU : constantCoeff U ≠ 0) : coeff k (Cu * U⁻¹) = 0 := by
  have hdiv : (X : K⟦X⟧) ^ p ∣ Cu - U := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro n hn
    rw [map_sub, hag n hn, sub_self]
  obtain ⟨e, he⟩ := hdiv
  have hcan : U * U⁻¹ = 1 := PowerSeries.mul_inv_cancel U hU
  have : Cu * U⁻¹ = 1 + X ^ p * (e * U⁻¹) := by
    have h1 : Cu = U + X ^ p * e := by linear_combination he
    rw [h1]; linear_combination hcan
  rw [this, map_add, PowerSeries.coeff_X_pow_mul', if_neg (by omega), add_zero, coeff_one,
    if_neg (by omega)]

/-- The series `H = 1 + z + z² + 2 z³ + 3 z⁴`. -/
noncomputable def Hq : ℚ⟦X⟧ :=
  PowerSeries.mk fun k => if k = 0 then 1 else if k = 1 then 1 else if k = 2 then 1
    else if k = 3 then 2 else if k = 4 then 3 else 0

/-- The Toeplitz square of `Hq`. -/
def Mq : Matrix (Fin 6) (Fin 6) ℚ :=
  !![1, 0, 0, 0, 0, 0; 1, 1, 0, 0, 0, 0; 1, 1, 1, 0, 0, 0; 2, 1, 1, 1, 0, 0; 3, 2, 1, 1, 1, 0;
    0, 3, 2, 1, 1, 1]

theorem toep_Hq : toep 6 Hq = Mq := by
  ext i c
  rw [toep_apply]
  fin_cases i <;> fin_cases c <;> simp [Hq, Mq]

/-- The padded inverse of `Mq[{3,4}, {1,2}]`. -/
def Lq : Matrix (Fin 6) (Fin 6) ℚ :=
  !![0, 0, 0, 0, 0, 0; 0, 0, 0, -1, 1, 0; 0, 0, 0, 2, -1, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0]

def Cq : Finset (Fin 6) := {1, 2}
def Iq : Finset (Fin 6) := {3, 4}

theorem inv_Lq : IsPaddedInverse Mq Lq Cq Iq := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc i
    fin_cases c <;> fin_cases i <;> simp [Cq, Lq] at hc ⊢
  · intro c i hi
    fin_cases c <;> fin_cases i <;> simp [Iq, Lq] at hi ⊢
  · intro c hc c' hc'
    fin_cases c <;> fin_cases c' <;> simp [Cq, Iq, Lq, Mq, Finset.sum_pair] at hc hc' ⊢ <;> norm_num
  · intro i hi i' hi'
    fin_cases i <;> fin_cases i' <;> simp [Cq, Iq, Lq, Mq, Finset.sum_pair] at hi hi' ⊢ <;> norm_num

theorem antiT_Lq : antiT Lq = Lq := by
  ext i j
  rw [antiT_apply]
  fin_cases i <;> fin_cases j <;> simp [Lq, Fin.rev]

theorem rev_four : Fin.rev (4 : Fin 6) = 1 := by decide
theorem rev_one : Fin.rev (1 : Fin 6) = 4 := by decide

theorem comp_Lq : CompData (toep 6 Hq) Lq Cq Iq 1 4 := by
  refine ⟨fun i k hik => isLower_toep' Hq i k hik, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [toep_Hq]; exact inv_Lq
  · intro x k hx hk
    fin_cases x <;> fin_cases k <;> simp [Lq] at hx hk ⊢
  · intro x k hx hk
    fin_cases x <;> fin_cases k <;> simp [Lq] at hx hk ⊢
  · decide
  · decide
  · decide
  · simp [Lq]

theorem coeff_uSer_Lq (k : ℕ) (hk : k < 2) :
    coeff k (uSer Hq Lq) = if k = 0 then 1 else -1 := by
  have hk6 : k < 6 := by omega
  rw [uSer, coeff_mk, dif_pos hk6, toep_Hq]
  interval_cases k <;>
    simp [borderU, Matrix.mulVec, dotProduct, Lq, Mq] <;> norm_num

theorem coeff_compU_Lq (k : ℕ) (hk : k < 2) :
    coeff k (compU Hq Lq 1 4) = if k = 0 then 1 else -1 := by
  have h := coeff_compU comp_Lq (m := k) (by simp; omega)
  rw [h]
  interval_cases k <;> simp [Lq]

theorem fw_Lq : ∀ k, 1 ≤ k → k < 2 → coeff k (compU Hq Lq 1 4 * (uSer Hq Lq)⁻¹) = 0 := by
  intro k hk1 hk2
  have hU : constantCoeff (uSer Hq Lq) ≠ 0 := by
    rw [constantCoeff_uSer (by rw [toep_Hq]; exact inv_Lq) (by decide)]; exact one_ne_zero
  exact fw_of_agree (fun m hm => by rw [coeff_compU_Lq m hm, coeff_uSer_Lq m hm]) hk1 hk2 hU

/-- **Non-vacuity of `CellRead`**: `p = 2`, `w = 1`, `n = 6` over `ℚ`. -/
theorem cellReadExample :
    CellRead Hq Lq Cq Iq (1 : Fin 6) (4 : Fin 6) 2 1 (Hq * uSer Hq Lq * uSer Hq (antiT Lq)) where
  inv := by rw [toep_Hq]; exact inv_Lq
  zero_not_col := by decide
  last_not_row := by decide
  H0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; simp [Hq]
  comp := comp_Lq
  hy := by decide
  hwp := by omega
  fw := fw_Lq
  fw' := by
    intro k hk1 hk2
    simpa [antiT_Lq, rev_four, rev_one] using fw_Lq k hk1 hk2
  hW := fun k _ => rfl

end SkewRestorationClock.Cell
