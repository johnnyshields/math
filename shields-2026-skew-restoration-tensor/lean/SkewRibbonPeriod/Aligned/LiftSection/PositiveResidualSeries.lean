-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveResidualSeries.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveResidualSeries.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveResidualSeries.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.ProbeCoframe
import SkewRibbonPeriod.Aligned.LiftSection.PositiveSectionSeries

/-!
# The native vector and the residual series of the positive section

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:positive-section`): the vector `G†/S(z^q)` against
which the rows of a row probe are read, and the residual series `H† G†/S = L†/S`.

With `g`, `l` of degree below `q`, `0 < τ < q`, `l_τ = [z^τ] l`:

* `G†/S(z^q) = g/S(z^q) + g_τ z^τ (1 - 1/S(z^q))`; its coefficient at `n` is
  `g_{n mod q} [z^{n/q}] S^{-1}` off the residue `τ`, and `g_τ` at `n = τ` and zero at the other
  `n ≡ τ`;
* `H† G†/S = L†/S = l/S(z^q) + l_τ z^τ (Y(z^q) - 1/S(z^q))`; its coefficient at `n` is
  `l_{n mod q} [z^{n/q}] S^{-1}` off the residue `τ`, and `l_τ Y_m` at `n = τ + m q`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open PowerSeries

variable {K : Type*} [Field K] [Algebra ℚ K] {q : ℕ} (hq : q ≠ 0) {g l Y S : K⟦X⟧}

/-- The native vector `G†/S(z^q)` of the positive section. -/
noncomputable def positiveCoframe (q : ℕ) (hq : q ≠ 0) (τ : ℕ) (g S : K⟦X⟧) : K⟦X⟧ :=
  positiveSectionG q hq τ g S * invExpand q hq S

theorem positiveCoframe_eq (hS : constantCoeff S = 1) (τ : ℕ) :
    positiveCoframe q hq τ g S = g * invExpand q hq S +
      C (coeff τ g) * X ^ τ * (1 - invExpand q hq S) := by
  unfold positiveCoframe positiveSectionG
  have := expand_mul_invExpand hq hS
  linear_combination (C (coeff τ g) * X ^ τ) * this

theorem constantCoeff_invExpand (hS : constantCoeff S = 1) :
    constantCoeff (invExpand q hq S) = 1 := by
  have h := coeff_invExpand hq hS 0
  rw [Nat.zero_div, if_pos (dvd_zero _), coeff_zero_eq_constantCoeff_apply] at h
  rw [h, coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, hS]; simp

/-- The coefficients of the native vector. -/
theorem coeff_positiveCoframe (hS : constantCoeff S = 1) (hgd : ∀ k, q ≤ k → coeff k g = 0)
    (τ n : ℕ) :
    coeff n (positiveCoframe q hq τ g S) = coeff (n % q) g * coeff (n / q) S⁻¹ +
      (if τ ≤ n then coeff τ g * ((if n - τ = 0 then 1 else 0) -
        (if q ∣ n - τ then coeff ((n - τ) / q) S⁻¹ else 0)) else 0) := by
  rw [positiveCoframe_eq hq hS, map_add, coeff_mul_invExpand hq hS hgd,
    coeff_C_mul_X_pow_mul, map_sub, PowerSeries.coeff_one, coeff_invExpand hq hS]

/-- The constant coefficient of the native vector is one. -/
theorem constantCoeff_positiveCoframe (hg : constantCoeff g = 1) (hS : constantCoeff S = 1)
    {τ : ℕ} (hτ : τ ≠ 0) : constantCoeff (positiveCoframe q hq τ g S) = 1 := by
  unfold positiveCoframe
  rw [map_mul, constantCoeff_positiveSectionG hq hg hτ, constantCoeff_invExpand hq hS, one_mul]

/-- A nonzero coefficient of the native vector, off `τ`, sits at a residue off `τ` where `g` is
nonzero. -/
theorem positiveCoframe_support (hS : constantCoeff S = 1) (hgd : ∀ k, q ≤ k → coeff k g = 0)
    {τ : ℕ} (hτq : τ < q) {n : ℕ} (hn : coeff n (positiveCoframe q hq τ g S) ≠ 0) (hnτ : n ≠ τ) :
    n % q ≠ τ ∧ coeff (n % q) g ≠ 0 := by
  have hq' : 0 < q := Nat.pos_of_ne_zero hq
  rw [coeff_positiveCoframe hq hS hgd] at hn
  by_cases hm : n % q = τ
  · exfalso
    apply hn
    have hle : τ ≤ n := by rw [← hm]; exact Nat.mod_le _ _
    have hd : q ∣ n - τ := by
      rw [← hm]; exact Nat.dvd_sub_mod n
    have h1 : n - τ ≠ 0 := by omega
    have h2 : (n - τ) / q = n / q := by
      obtain ⟨c, hc⟩ := hd
      have hn' : n = τ + q * c := by omega
      rw [hc, hn', Nat.add_mul_div_left _ _ hq', Nat.div_eq_of_lt hτq, zero_add]
      simp [Nat.mul_div_cancel_left _ hq']
    rw [if_pos hle, if_neg h1, if_pos hd, h2, hm]
    ring
  · refine ⟨hm, fun h0 => hn ?_⟩
    rw [h0, zero_mul, zero_add]
    by_cases h1 : τ ≤ n
    · rw [if_pos h1]
      have hd : ¬ q ∣ n - τ := by
        rintro ⟨c, hc⟩
        apply hm
        have : n = τ + q * c := by omega
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hτq]
      have h2 : n - τ ≠ 0 := by omega
      rw [if_neg hd, if_neg h2]; ring
    · rw [if_neg h1]

/-- **The residual series of the positive section.**  `H† (G†/S(z^q)) = L†/S(z^q)`. -/
theorem positiveSectionH_mul_coframe (hg : constantCoeff g = 1) {τ : ℕ} (hτ : τ ≠ 0) :
    positiveSectionH q hq τ g l Y S * positiveCoframe q hq τ g S =
      positiveSectionNum q hq τ l Y S * invExpand q hq S := by
  unfold positiveCoframe
  rw [← mul_assoc, positiveSectionH_mul_G (hq := hq) hg τ (fun h => hτ h)]

theorem positiveNum_mul_invExpand (hS : constantCoeff S = 1) (τ : ℕ) :
    positiveSectionNum q hq τ l Y S * invExpand q hq S = l * invExpand q hq S +
      C (coeff τ l) * X ^ τ * (expand q hq Y - invExpand q hq S) := by
  unfold positiveSectionNum
  have := expand_mul_invExpand hq hS
  linear_combination (C (coeff τ l) * X ^ τ * expand q hq Y) * this

/-- The coefficients of the residual series. -/
theorem coeff_positiveResidual (hS : constantCoeff S = 1) (hld : ∀ k, q ≤ k → coeff k l = 0)
    (τ x : ℕ) :
    coeff x (positiveSectionNum q hq τ l Y S * invExpand q hq S) =
      coeff (x % q) l * coeff (x / q) S⁻¹ +
      (if τ ≤ x then coeff τ l * ((if q ∣ x - τ then coeff ((x - τ) / q) Y else 0) -
        (if q ∣ x - τ then coeff ((x - τ) / q) S⁻¹ else 0)) else 0) := by
  rw [positiveNum_mul_invExpand hq hS, map_add, coeff_mul_invExpand hq hS hld,
    coeff_C_mul_X_pow_mul, map_sub, coeff_expand, coeff_invExpand hq hS]

/-- The residual at an index off the residue `τ` and the residual at `τ + m q`. -/
theorem coeff_positiveResidual_off (hS : constantCoeff S = 1) (hld : ∀ k, q ≤ k → coeff k l = 0)
    {τ : ℕ} (hτq : τ < q) {x : ℕ} (hx : x % q ≠ τ) :
    coeff x (positiveSectionNum q hq τ l Y S * invExpand q hq S) =
      coeff (x % q) l * coeff (x / q) S⁻¹ := by
  rw [coeff_positiveResidual hq hS hld, add_eq_left]
  by_cases h1 : τ ≤ x
  · have hd : ¬ q ∣ x - τ := by
      rintro ⟨c, hc⟩
      apply hx
      have : x = τ + q * c := by omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hτq]
    rw [if_pos h1]; simp [hd]
  · rw [if_neg h1]

theorem coeff_positiveResidual_contact (hS : constantCoeff S = 1)
    (hld : ∀ k, q ≤ k → coeff k l = 0) {τ : ℕ} (hτq : τ < q) (m : ℕ) :
    coeff (τ + q * m) (positiveSectionNum q hq τ l Y S * invExpand q hq S) =
      coeff τ l * coeff m Y := by
  have hq' : 0 < q := Nat.pos_of_ne_zero hq
  rw [coeff_positiveResidual hq hS hld]
  have h1 : (τ + q * m) % q = τ := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hτq]
  have h2 : (τ + q * m) / q = m := by
    rw [Nat.add_mul_div_left _ _ hq', Nat.div_eq_of_lt hτq, zero_add]
  have h3 : τ + q * m - τ = q * m := by omega
  have h4 : q * m / q = m := Nat.mul_div_cancel_left _ hq'
  rw [h1, h2, if_pos (by omega), h3, h4]
  simp only [dvd_mul_right, if_true]
  ring

end SkewRibbonPeriod
