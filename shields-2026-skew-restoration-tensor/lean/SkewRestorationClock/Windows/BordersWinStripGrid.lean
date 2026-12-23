/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinStripGrid.lean (dependency closure of the cell admission)
import SkewRestorationClock.Windows.BordersWinStripReg
import SkewRestorationClock.Grid.Gridded

/-!
# `D χ = 0` for the strip board from a gridded ratio

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`): the derivative of the monic of the mate board along the strip driver.

For the driver `f° = z^{ap} b_x / (𝓗 Γ_E)`, `D χ_L = [z^{m - ap}] (b_x · G_L Γ_E⁻¹)`.  When `m - ap`
is a multiple of `p` plus `w` (`w < p`) and `G_L Γ_E⁻¹` is gridded below `m - ap + 1` (only powers
`z^k`, `p ∣ k`, occur), the terms `b_i [z^{m-ap-i}]`, `i < w`, vanish by the grid, and the term
`i = w` vanishes by `ρ_W(x) = b_w = 0`: `D χ_L = 0` (`deriv_chi_of_gridded`).

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip SkewRestorationClock.Words SkewRestorationClock.Compensation PowerSeries

/-- **Gridded ratios compose.**  If `G / Γ_K` and `Γ_E / Γ_K` are gridded below `n`, so is
`G / Γ_E` (the three series with nonzero constant terms). -/
theorem gridded_ratio_of_ratios {p n : ℕ} (hp : p ≠ 0) {G ΓE ΓK : LambdaField⟦X⟧}
    (hE : constantCoeff ΓE ≠ 0) (hK : constantCoeff ΓK ≠ 0)
    (h1 : GriddedBelow p n (G * ΓK⁻¹)) (h2 : GriddedBelow p n (ΓE * ΓK⁻¹)) :
    GriddedBelow p n (G * ΓE⁻¹) := by
  have h0 : constantCoeff (ΓE * ΓK⁻¹) ≠ 0 := by
    rw [map_mul, PowerSeries.constantCoeff_inv]
    exact mul_ne_zero hE (inv_ne_zero hK)
  have := h1.div hp h2 h0
  have hinv : (ΓE * ΓK⁻¹)⁻¹ = ΓK * ΓE⁻¹ := by
    rw [PowerSeries.inv_eq_iff_mul_eq_one h0]
    calc ΓK * ΓE⁻¹ * (ΓE * ΓK⁻¹) = (ΓK * ΓK⁻¹) * (ΓE * ΓE⁻¹) := by ring
      _ = 1 := by rw [PowerSeries.mul_inv_cancel _ hK, PowerSeries.mul_inv_cancel _ hE, mul_one]
  have e : G * ΓK⁻¹ * (ΓE * ΓK⁻¹)⁻¹ = G * ΓE⁻¹ := by
    rw [hinv]
    calc G * ΓK⁻¹ * (ΓK * ΓE⁻¹) = G * ΓE⁻¹ * (ΓK * ΓK⁻¹) := by ring
      _ = G * ΓE⁻¹ := by rw [PowerSeries.mul_inv_cancel _ hK, mul_one]
  rwa [e] at this

/-- **`D χ_L = 0` for the strip driver when `G_L Γ_E⁻¹` is gridded.** -/
theorem deriv_chi_of_gridded {m a p w : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    {Γ W : LambdaField⟦X⟧} (hΓ : constantCoeff Γ = 1) (x : Fin (w + 1) → LambdaField)
    (D : DerOn LambdaField)
    (hvar : IsVariation D (m + 1) jtSeries (fcirc (jtSeries * Γ) W w a p x))
    (hap : a * p + w ≤ m) (hwp : w < p) (hmod : p ∣ m - a * p - w)
    (hgrid : GriddedBelow p (m - a * p + 1) (gOf m jtSeries L * Γ⁻¹))
    (hρ : rhoRow w W ⬝ᵥ x = 0) :
    D (coeff m (valueV m L jtSeries)) = 0 := by
  rw [deriv_chi_strip hL hΓ x D hvar (by omega), mul_comm (gOf m jtSeries L * Γ⁻¹), coeff_mul]
  refine Finset.sum_eq_zero fun y hy => ?_
  have hy' := Finset.HasAntidiagonal.mem_antidiagonal.1 hy
  by_cases hi : w < y.1
  · rw [coeff_bSeries_of_gt W w x hi, zero_mul]
  · by_cases hiw : y.1 = w
    · rw [hiw, coeff_bSeries_w_zero W w x hρ, zero_mul]
    · have hnd : ¬ p ∣ y.2 := by
        intro hd
        have h2 : p ∣ w - y.1 := by
          have : y.2 = (m - a * p - w) + (w - y.1) := by omega
          rw [this] at hd
          exact (Nat.dvd_add_right hmod).1 hd
        have := Nat.le_of_dvd (by omega) h2
        omega
      rw [hgrid y.2 (by omega) hnd, mul_zero]

/-- **The strip direction with the board condition from a gridded ratio.**  As
`direction_of_strip_reg` for the mate board `LH` of span `m`, `m - a p - w ≡ 0 (mod p)`, with `hχ`
replaced by: the terminal value `χ_LH = f / c`, `ρ_W(x) = 0`, and `G_LH Γ_E⁻¹` gridded below
`m - a p + 1`. -/
theorem direction_of_strip_gridded {ω : MarkedInner} {R : Diagram} {p N l a : ℕ} {f c r : Lambda}
    (hω : ω.IsLegal) (hp : ω.period = p) (hf2 : 2 ≤ p) (hR : IsConnectedSkew R)
    (hspR : span R = N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hl : 1 ≤ l)
    (hlN : l ≤ N) (hwp : ω.width < p) {S : ℕ+} (hS1 : l * p ≤ (S : ℕ))
    (ha : 1 ≤ a) {W : LambdaField⟦X⟧}
    (hW : ∀ n, n ≤ ω.width → coeff n W = coeff n (jtSeries * gammaPair (ω.compose R)))
    (x : Fin (ω.width + 1) → Lambda)
    (hf : Prime f) (hfe : f = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars)
    (hr : S ∉ r.vars) (hSf : S ∈ f.vars) (m : ℕ) (hm : a * p + ω.width ≤ m)
    (hmod : p ∣ m - a * p - ω.width) (hreg : StripGammaReg f ω R p l a m)
    {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {CH IH : Finset (Fin (m + 1))}
    (hLH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (hχdef : coeff m (valueV m LH jtSeries) =
      algebraMap Lambda LambdaField f / algebraMap Lambda LambdaField c)
    (hgrid : GriddedBelow p (m - a * p + 1)
      (gOf m jtSeries LH * (gammaPair (ω.compose R))⁻¹))
    (hρ : rhoRow ω.width W ⬝ᵥ lamVec x = 0) :
    ∃ D : DerOn LambdaField, Direction f m (a * p) (lamVec x) D
      (fcirc (jtSeries * gammaPair (ω.compose R)) W ω.width a p (lamVec x)) :=
  direction_of_strip_reg hω hp hf2 hR hspR hRrow hl hlN hwp hS1 ha hW x hf hfe hc hcS hr hSf m hm
    hreg fun D hv => by
      rw [← hχdef]
      exact deriv_chi_of_gridded hLH (constantCoeff_gammaPair _) (lamVec x) D hv hm hwp hmod hgrid hρ

end SkewRestorationClock.Windows
