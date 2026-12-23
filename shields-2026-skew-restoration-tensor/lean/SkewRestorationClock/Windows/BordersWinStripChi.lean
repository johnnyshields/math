/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinStripChi.lean (dependency closure of the cell admission)
import SkewRestorationClock.Compensation.Comp2Direction
import SkewRestorationClock.Operators.Chi
import SkewRestorationClock.Ribbon.Paired
import SkewRestorationClock.Windows.BordersWinTangent

/-!
# `D χ` for the board of a strip driver

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`): "tangency from `D χ = 0`".

For a board `L` of span `m` and a derivation `D` with `D 𝓗 = 𝓗 g` through degree `m`,
`D χ_L = [z^m] (G_L · 𝓗 g)` (`deriv_chi_of_variation`).  For the strip driver
`g = f° = z^{ap} b_x / (𝓗 Γ)`, `b_x = [W x]_{≤ w}`, `𝓗 f° = z^{ap} b_x Γ⁻¹`, so
`D χ_L = [z^{m - ap}] (b_x · G_L Γ⁻¹)` (`deriv_chi_strip`).

`TopBand m a p w G Γ` is the statement that `G Γ⁻¹` is `1` in the degrees
`m - ap - w, …, m - ap`; then `D χ_L = [z^{m - ap}] b_x` (`deriv_chi_of_topBand`), which is
`ρ_W(x)` for `m = ap + w` and `0` for `m > ap + w`.  For `m = ap + w` the band is the low degrees
`0, …, w`, and `topBand_of_low` derives it from `W ≡ 𝓗 Γ` through degree `w`
(`deriv_chi_of_low`: `D χ_L = ρ_W(x)`).

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon PowerSeries

/-- **`D χ_L = [z^m] (G_L · 𝓗 g)`** for a variation `D 𝓗 = 𝓗 g` through degree `m`. -/
theorem deriv_chi_of_variation {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (D : DerOn LambdaField) (g : LambdaField⟦X⟧) (hvar : IsVariation D (m + 1) jtSeries g) :
    D (coeff m (valueV m L jtSeries)) = coeff m (gOf m jtSeries L * (jtSeries * g)) := by
  rw [derivation_chi_toeplitz D hL]
  have h1 : coeff m (unitU m (antiT L) jtSeries * unitU m L jtSeries * serD D jtSeries) =
      coeff m (unitU m (antiT L) jtSeries * unitU m L jtSeries * (jtSeries * g)) :=
    Operators.coeff_mul_congr_right (fun k hk => hvar k (by omega)) le_rfl
  rw [h1]
  rfl

/-- **`D χ_L` for the strip driver.** -/
theorem deriv_chi_strip {m a p w : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    {Γ W : LambdaField⟦X⟧} (hΓ : constantCoeff Γ = 1) (x : Fin (w + 1) → LambdaField)
    (D : DerOn LambdaField)
    (hvar : IsVariation D (m + 1) jtSeries
      (Compensation.fcirc (jtSeries * Γ) W w a p x)) (hap : a * p ≤ m) :
    D (coeff m (valueV m L jtSeries)) =
      coeff (m - a * p) (gOf m jtSeries L * Γ⁻¹ * Compensation.bSeries W w x) := by
  have hH0 : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have e : jtSeries * Compensation.fcirc (jtSeries * Γ) W w a p x =
      X ^ (a * p) * (Compensation.bSeries W w x * Γ⁻¹) := by
    unfold Compensation.fcirc
    rw [PowerSeries.mul_inv_rev]
    calc jtSeries * (X ^ (a * p) * Compensation.bSeries W w x * (Γ⁻¹ * jtSeries⁻¹))
        = X ^ (a * p) * (Compensation.bSeries W w x * Γ⁻¹) * (jtSeries * jtSeries⁻¹) := by ring
      _ = _ := by rw [PowerSeries.mul_inv_cancel _ hH0, mul_one]
  rw [deriv_chi_of_variation hL D _ hvar, e]
  have e2 : gOf m jtSeries L * (X ^ (a * p) * (Compensation.bSeries W w x * Γ⁻¹)) =
      X ^ (a * p) * (gOf m jtSeries L * Γ⁻¹ * Compensation.bSeries W w x) := by ring
  rw [e2, coeff_X_pow_mul', if_pos hap]

/-- The band condition: `G Γ⁻¹` is `1` in the degrees `n - w, …, n` (`n = m - ap`). -/
def TopBand (n w : ℕ) (G Γ : LambdaField⟦X⟧) : Prop :=
  ∀ j, n - w ≤ j → j ≤ n → coeff j (G * Γ⁻¹) = if j = 0 then 1 else 0

/-- **`D χ_L = [z^{m - ap}] b_x` under the band condition.** -/
theorem deriv_chi_of_topBand {m a p w : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    {Γ W : LambdaField⟦X⟧} (hΓ : constantCoeff Γ = 1) (x : Fin (w + 1) → LambdaField)
    (D : DerOn LambdaField)
    (hvar : IsVariation D (m + 1) jtSeries
      (Compensation.fcirc (jtSeries * Γ) W w a p x)) (hap : a * p + w ≤ m)
    (hband : TopBand (m - a * p) w (gOf m jtSeries L) Γ) :
    D (coeff m (valueV m L jtSeries)) =
      if m - a * p = w then Operators.rhoRow w W ⬝ᵥ x else 0 := by
  rw [deriv_chi_strip hL hΓ x D hvar (by omega), mul_comm (gOf m jtSeries L * Γ⁻¹), coeff_mul]
  have hb : ∀ i, w < i → coeff i (Compensation.bSeries W w x) = 0 :=
    fun i hi => Compensation.coeff_bSeries_of_gt W w x hi
  rw [Finset.sum_eq_single ((m - a * p, 0) : ℕ × ℕ)]
  · by_cases hnw : m - a * p = w
    · rw [if_pos hnw]
      have h0 := hband 0 (by omega) (by omega)
      simp only [if_true] at h0
      simp only
      rw [h0, mul_one, hnw, Compensation.coeff_bSeries_w]
    · rw [if_neg hnw]
      simp only
      rw [hb _ (by omega), zero_mul]
  · intro y hy hne
    have hy' := Finset.HasAntidiagonal.mem_antidiagonal.1 hy
    by_cases hi : w < y.1
    · rw [hb _ hi, zero_mul]
    · have hj : y.2 ≠ 0 := by
        intro h0
        apply hne
        ext
        · simp only; omega
        · simp only; exact h0
      rw [hband y.2 (by omega) (by omega), if_neg hj, mul_zero]
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (by simp)) h

/-- **The band condition for `m = a p + w` from `W ≡ 𝓗 Γ` through degree `w`**:
if `𝓗 G ≡ 𝓗 Γ` through degree `w`, then `G Γ⁻¹` is `1` in the degrees `0, …, w`. -/
theorem topBand_of_low {w : ℕ} {G Γ : LambdaField⟦X⟧} (hΓ : constantCoeff Γ = 1)
    (hG : ∀ n, n ≤ w → coeff n (jtSeries * G) = coeff n (jtSeries * Γ)) :
    TopBand w w G Γ := by
  have hH0 : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hΓ0 : constantCoeff Γ ≠ 0 := by rw [hΓ]; exact one_ne_zero
  intro j hj1 hj2
  have hj0 : j ≤ w := hj2
  -- `G` and `Γ` agree through degree `w`
  have hGΓ : ∀ n, n ≤ w → coeff n G = coeff n Γ := by
    intro n hn
    have e1 : G = jtSeries⁻¹ * (jtSeries * G) := by
      rw [← mul_assoc, PowerSeries.inv_mul_cancel _ hH0, one_mul]
    have e2 : Γ = jtSeries⁻¹ * (jtSeries * Γ) := by
      rw [← mul_assoc, PowerSeries.inv_mul_cancel _ hH0, one_mul]
    rw [e1, e2]
    exact Operators.coeff_mul_congr (B := w + 1) (fun _ _ => rfl)
      (fun k hk => hG k (by omega)) (by omega)
  have hQ : coeff j (G * Γ⁻¹) = coeff j (Γ * Γ⁻¹) :=
    Operators.coeff_mul_congr (B := w + 1) (fun k hk => hGΓ k (by omega)) (fun _ _ => rfl)
      (by omega)
  rw [hQ, PowerSeries.mul_inv_cancel _ hΓ0, coeff_one]

/-- **`D χ_L = ρ_W(x)` for a board whose window is `m = a p + w`**, from `W ≡ 𝓗 Γ` through
degree `w`. -/
theorem deriv_chi_of_low {m a p w : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    {Γ W : LambdaField⟦X⟧} (hΓ : constantCoeff Γ = 1) (x : Fin (w + 1) → LambdaField)
    (D : DerOn LambdaField)
    (hvar : IsVariation D (m + 1) jtSeries
      (Compensation.fcirc (jtSeries * Γ) W w a p x)) (hm : m = a * p + w)
    (hG : ∀ n, n ≤ w → coeff n (jtSeries * gOf m jtSeries L) = coeff n (jtSeries * Γ)) :
    D (coeff m (valueV m L jtSeries)) = Operators.rhoRow w W ⬝ᵥ x := by
  have hn : m - a * p = w := by omega
  have := deriv_chi_of_topBand (a := a) (p := p) hL hΓ x D hvar (by omega)
    (by rw [hn]; exact topBand_of_low hΓ hG)
  rw [this, if_pos hn]

end SkewRestorationClock.Windows
