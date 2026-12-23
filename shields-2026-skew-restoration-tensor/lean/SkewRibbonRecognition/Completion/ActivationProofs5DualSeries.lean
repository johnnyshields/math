-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActivationProofs5DualSeries.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActivationProofs5DualSeries.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActivationProofs5DualSeries.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ActivationProofs5DualRaw

/-!
# The global scalar as a coefficient of the coframe product

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:structured-dual` (`app:endpoints`).

With `U = H R` and `V = H C` the products of the letter series with the raw right and left
coframes, the global scalar of a profile is `𝒢_Q = ∑_x c_x U_{Q+x} = ∑_y r_y V_{S+Q-y}`
(`phi_globalScalar_right`, `phi_globalScalar_left`), `U_x = 0` at every row flag `x ≠ S`
(`coeff_UR_ne`), `U_S = s` (`coeff_UR_top`), and `V_{S-y} = 0` at every column flag `y ≠ 0`
(`coeff_UL_ne`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewRibbonRecognition.Endpoints Matrix

/-- The letter series over the fraction field. -/
noncomputable abbrev Hs : PowerSeries FL := seriesOf fracLetters

theorem coeff_Hs (m : ℕ) : PowerSeries.coeff m Hs = phi (hh (m : ℤ)) := by
  rw [← letterOf_frac]
  simp [Hs, seriesOf, SkewCoframeRigidity.Coframe.letterOf]

section Sums

variable {ι : Type*} [Fintype ι]

theorem coe_polySum (a : ι → FL) (p : ι → ℕ) :
    ((∑ i, Polynomial.C (a i) * Polynomial.X ^ p i : Polynomial FL) : PowerSeries FL) =
      ∑ i, PowerSeries.C (a i) * PowerSeries.X ^ p i := by
  have := map_sum (Polynomial.coeToPowerSeries.ringHom (R := FL))
    (fun i => Polynomial.C (a i) * Polynomial.X ^ p i) Finset.univ
  rw [Polynomial.coeToPowerSeries.ringHom_apply] at this
  rw [this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_pow, Polynomial.coe_X]

theorem coeff_polySum_mul (a : ι → FL) (p : ι → ℕ) (f : PowerSeries FL) (m : ℕ) :
    PowerSeries.coeff m (((∑ i, Polynomial.C (a i) * Polynomial.X ^ p i : Polynomial FL) :
      PowerSeries FL) * f) = ∑ i, a i * (if p i ≤ m then PowerSeries.coeff (m - p i) f else 0) := by
  rw [coe_polySum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, PowerSeries.coeff_C_mul, mul_comm (PowerSeries.X ^ p i) f,
    PowerSeries.coeff_mul_X_pow']

end Sums

theorem ite_coeff_Hs (p m : ℕ) :
    (if p ≤ m then PowerSeries.coeff (m - p) Hs else 0) = phi (hh ((m : ℤ) - p)) := by
  by_cases h : p ≤ m
  · rw [if_pos h, coeff_Hs]
    congr 2
    omega
  · rw [if_neg h]
    have : (m : ℤ) - p < 0 := by omega
    simp [SkewGluing.hh, this]

section Coef

variable {n : ℕ} (P : Profile n)

theorem dualSeries_zeta_nonneg (l : Fin (n + 1)) : 0 ≤ P.zeta l := by
  rw [← P.zeta_last]
  exact P.zeta_strictAnti.antitone (Fin.le_last l)

theorem xi_pos (k : Fin (n + 1)) : 0 < P.xi k := by
  have := P.xi_sub_zeta k
  have := P.r_pos k
  have := dualSeries_zeta_nonneg P k
  omega

theorem zeta_lt_xi_zero (l : Fin (n + 1)) : P.zeta l < P.xi 0 := by
  have h1 : P.zeta l ≤ P.zeta 0 := P.zeta_strictAnti.antitone (Fin.zero_le l)
  have := P.xi_sub_zeta 0
  have := P.r_pos 0
  omega

theorem xi_le_xi_zero (k : Fin (n + 1)) : P.xi k ≤ P.xi 0 :=
  P.xi_strictAnti.antitone (Fin.zero_le k)

/-- `U_x`, as the sum over the right vector: the coefficient of `H R` at an integer `x ≥ 0`. -/
theorem coeff_UR (x : ℕ) :
    PowerSeries.coeff x ((RR P : PowerSeries FL) * Hs) =
      ∑ l, phi (rawR P l) * phi (hh ((x : ℤ) - P.zeta l)) := by
  unfold RR
  rw [coeff_polySum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [ite_coeff_Hs]
  have := dualSeries_zeta_nonneg P l
  rw [Int.toNat_of_nonneg this]

theorem coeff_UL (x : ℕ) :
    PowerSeries.coeff x ((CC P : PowerSeries FL) * Hs) =
      ∑ k, phi (rawC P k) * phi (hh ((x : ℤ) - (P.xi 0 - P.xi k))) := by
  unfold CC
  rw [coeff_polySum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ite_coeff_Hs]
  have := xi_le_xi_zero P k
  rw [Int.toNat_of_nonneg (by omega)]

theorem coeff_UR_row (k : Fin (n + 1)) :
    PowerSeries.coeff (P.xi k).toNat ((RR P : PowerSeries FL) * Hs) =
      phi (if k = 0 then P.schur else 0) := by
  rw [coeff_UR, ← sum_jt_rawR, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, Int.toNat_of_nonneg (xi_pos P k).le, mul_comm]
  simp [Comparison.jtMatrix]

theorem coeff_UR_ne {k : Fin (n + 1)} (hk : k ≠ 0) :
    PowerSeries.coeff (P.xi k).toNat ((RR P : PowerSeries FL) * Hs) = 0 := by
  rw [coeff_UR_row, if_neg hk, map_zero]

theorem coeff_UR_top :
    PowerSeries.coeff (P.xi 0).toNat ((RR P : PowerSeries FL) * Hs) = phi P.schur := by
  rw [coeff_UR_row, if_pos rfl]

theorem coeff_UL_col (j : Fin (n + 1)) :
    PowerSeries.coeff (P.xi 0 - P.zeta j).toNat ((CC P : PowerSeries FL) * Hs) =
      phi (if j = Fin.last n then P.schur else 0) := by
  rw [coeff_UL, ← sum_rawC_jt, map_sum]
  have h0 := zeta_lt_xi_zero P j
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, Int.toNat_of_nonneg (by omega)]
  simp only [Comparison.jtMatrix, Matrix.of_apply, zero_add]
  congr 3
  ring

theorem coeff_UL_ne {j : Fin (n + 1)} (hj : j ≠ Fin.last n) :
    PowerSeries.coeff (P.xi 0 - P.zeta j).toNat ((CC P : PowerSeries FL) * Hs) = 0 := by
  rw [coeff_UL_col, if_neg hj, map_zero]

theorem globalScalar_right_eq (Q : ℤ) :
    globalScalar P Q = ∑ k, rawC P k * ∑ l, jtMatrix P Q k l * rawR P l := by
  unfold globalScalar
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [rawC, rawR]
  ring

theorem globalScalar_left_eq (Q : ℤ) :
    globalScalar P Q = ∑ l, rawR P l * ∑ k, rawC P k * jtMatrix P Q k l := by
  unfold globalScalar
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [rawC, rawR]
  ring

/-- `𝒢_Q = ∑_x c_x U_{Q+x}`. -/
theorem phi_globalScalar_right {Q : ℤ} (hQ : 0 ≤ Q) :
    phi (globalScalar P Q) =
      ∑ k, phi (rawC P k) * PowerSeries.coeff (Q + P.xi k).toNat ((RR P : PowerSeries FL) * Hs) := by
  have e : ∀ k, PowerSeries.coeff (Q + P.xi k).toNat ((RR P : PowerSeries FL) * Hs) =
      phi (∑ l, jtMatrix P Q k l * rawR P l) := fun k => by
    rw [coeff_UR, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, Int.toNat_of_nonneg (by have := xi_pos P k; omega), mul_comm]
    simp [Comparison.jtMatrix]
  rw [globalScalar_right_eq, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [e, map_mul]

/-- `𝒢_Q = ∑_y r_y V_{S+Q-y}`. -/
theorem phi_globalScalar_left {Q : ℤ} (hQ : 0 ≤ Q) :
    phi (globalScalar P Q) =
      ∑ l, phi (rawR P l) * PowerSeries.coeff (P.xi 0 + Q - P.zeta l).toNat
        ((CC P : PowerSeries FL) * Hs) := by
  have e : ∀ l, PowerSeries.coeff (P.xi 0 + Q - P.zeta l).toNat ((CC P : PowerSeries FL) * Hs) =
      phi (∑ k : Fin (n + 1), rawC P k * jtMatrix P Q k l) := fun l => by
    rw [coeff_UL, map_sum]
    have h0 := zeta_lt_xi_zero P l
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, Int.toNat_of_nonneg (by omega)]
    simp only [Comparison.jtMatrix, Matrix.of_apply]
    congr 3
    ring
  rw [globalScalar_left_eq, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [e, map_mul]

end Coef

end SkewRibbonRecognition
