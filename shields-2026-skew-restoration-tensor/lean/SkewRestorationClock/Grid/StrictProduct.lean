/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/StrictProduct.lean (incident-end signal or its nonvanishing support)
import SkewRestorationClock.Grid.Gridded

/-!
# `eq:strict-product`: the products of the two ratios and of the inner inputs are gridded

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`eq:strict-product`): "Compare a maximum whole with its equal-function counterpart on the source.
Applying `lem:strip` separately to them and using equality of their intrinsic paired products gives
`Γ_K / Γ_E` gridded strictly below `t p`.  The same holds for `R_+ R_-` by the original paired
identity and `lem:strip` on the source and trial."

By `lem:strip` the paired product `G = U U^*` of a composition `A ∘ L` is `Γ_L λ(z^p)` modulo
`z^{m p}`, `λ = l l^*` the coarse paired input of the outer `A`.  Two boards with equal `G` and
strip shapes `Γ λ(z^p)`, `Γ' λ'(z^p)` therefore have a ratio `Γ / Γ'` that is gridded
(`gridded_div_of_agree_expand`).  The two statements of `eq:strict-product` are
`gridded_inner_ratio` (the maximum whole and its counterpart on the source) and
`gridded_ratio_product` (the ratios of the mate and of the source to the trial).

Hypotheses recording `lem:strip` (the strip shapes `G_Y ≡ Γ_L λ(z^p)`) and `lem:paired` (equal `G`
for equal functions, `Ribbon.common_G`) stay hypotheses; the algebra is proved.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open PowerSeries

variable {K : Type*} [Field K] {p : ℕ}

/-- **A ratio of two strip shapes of one product is gridded.**  If `X λ(z^p) ≡ Y λ'(z^p)` below `n`
with `λ`, `λ'` coarse series of nonzero constant term, then `X / Y` is gridded below `n`. -/
theorem gridded_div_of_agree_expand (hp : p ≠ 0) {n : ℕ} {X Y : K⟦X⟧} {lam lam' : K⟦X⟧}
    (hlam : constantCoeff lam ≠ 0) (hY : constantCoeff Y ≠ 0)
    (h : AgreeBelow n (X * expand p hp lam) (Y * expand p hp lam')) :
    GriddedBelow p n (X * Y⁻¹) := by
  have hE : constantCoeff (expand p hp lam) ≠ 0 := by rwa [constantCoeff_expand]
  have h1 : AgreeBelow n (X * expand p hp lam * (expand p hp lam)⁻¹)
      (Y * expand p hp lam' * (expand p hp lam)⁻¹) := h.mul (AgreeBelow.refl _ _)
  rw [mul_assoc, PowerSeries.mul_inv_cancel _ hE, mul_one] at h1
  have h2 : AgreeBelow n (X * Y⁻¹) (Y * expand p hp lam' * (expand p hp lam)⁻¹ * Y⁻¹) :=
    h1.mul (AgreeBelow.refl _ _)
  have e : Y * expand p hp lam' * (expand p hp lam)⁻¹ * Y⁻¹ =
      expand p hp lam' * (expand p hp lam)⁻¹ := by
    have hY' : Y * Y⁻¹ = 1 := PowerSeries.mul_inv_cancel Y hY
    calc Y * expand p hp lam' * (expand p hp lam)⁻¹ * Y⁻¹
        = (Y * Y⁻¹) * (expand p hp lam' * (expand p hp lam)⁻¹) := by ring
      _ = _ := by rw [hY', one_mul]
  rw [e, ← expand_inv hp lam hlam, ← map_mul] at h2
  exact (griddedBelow_iff hp).2 ⟨lam' * lam⁻¹, h2⟩

/-- **`Γ_K / Γ_E` is gridded** (`eq:strict-product`, first statement).  The maximum whole of the
mate and its equal-function counterpart on the source have equal paired products `G` (`lem:paired`)
and the strip shapes `G_Y ≡ Γ_K λ(z^p)`, `G_{Y'} ≡ Γ_E λ'(z^p)` (`lem:strip`). -/
theorem gridded_inner_ratio (hp : p ≠ 0) {n : ℕ} {GY GY' ΓK ΓE lam lam' : K⟦X⟧}
    (hlam : constantCoeff lam ≠ 0) (hΓE : constantCoeff ΓE ≠ 0) (hG : AgreeBelow n GY GY')
    (hY : AgreeBelow n GY (ΓK * expand p hp lam))
    (hY' : AgreeBelow n GY' (ΓE * expand p hp lam')) :
    GriddedBelow p n (ΓK * ΓE⁻¹) :=
  gridded_div_of_agree_expand hp hlam hΓE ((hY.symm.trans hG).trans hY')

/-- **`R_+ R_-` is gridded** (`eq:strict-product`, second statement).  With `G_H`, `G_F`, `G_T`
the paired products `U^+ U^-` of the mate, the source and the trial, `G_H = G_F` by the original
paired identity, and the strip shapes `G_F ≡ Γ_E λ_F(z^p)`, `G_T ≡ Γ_K λ_T(z^p)`, the quotient
`G_H / G_T` is gridded below `n` once `Γ_E / Γ_K` is. -/
theorem gridded_ratio_product (hp : p ≠ 0) {n : ℕ} {GH GF GT ΓK ΓE lamF lamT : K⟦X⟧}
    (hlamF : constantCoeff lamF ≠ 0) (hlamT : constantCoeff lamT ≠ 0)
    (hΓK : constantCoeff ΓK ≠ 0) (hΓE : constantCoeff ΓE ≠ 0)
    (hGT : constantCoeff GT ≠ 0) (hHF : AgreeBelow n GH GF)
    (hF : AgreeBelow n GF (ΓE * expand p hp lamF)) (hT : AgreeBelow n GT (ΓK * expand p hp lamT))
    (hratio : GriddedBelow p n (ΓE * ΓK⁻¹)) : GriddedBelow p n (GH * GT⁻¹) := by
  have hEF : constantCoeff (expand p hp lamF) ≠ 0 := by rwa [constantCoeff_expand]
  have hET : constantCoeff (expand p hp lamT) ≠ 0 := by rwa [constantCoeff_expand]
  have hT0 : constantCoeff (ΓK * expand p hp lamT) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero hΓK hET
  have h1 : AgreeBelow n (GH * GT⁻¹) ((ΓE * expand p hp lamF) * (ΓK * expand p hp lamT)⁻¹) :=
    (hHF.trans hF).mul (hT.inv hGT hT0)
  have e : (ΓE * expand p hp lamF) * (ΓK * expand p hp lamT)⁻¹ =
      (ΓE * ΓK⁻¹) * expand p hp (lamF * lamT⁻¹) := by
    rw [map_mul, expand_inv hp lamT (by rwa [constantCoeff_expand] at hET), PowerSeries.mul_inv_rev]
    ring
  rw [e] at h1
  exact GriddedBelow.of_agree (hratio.mul hp (griddedBelow_expand hp n _)) h1

/-- The product of the two ratios is the quotient of the paired products. -/
theorem ratio_product_eq (UH UH' UT UT' : K⟦X⟧) :
    UH * UT⁻¹ * (UH' * UT'⁻¹) = UH * UH' * (UT * UT')⁻¹ := by
  rw [PowerSeries.mul_inv_rev]; ring

/-- **`eq:strict-product`, assembled.**  The ratios `R_± = U_H^± / (U_T^±)` of the mate to the trial
have a product gridded below `n` when: the paired products of the mate and the source agree
(`lem:paired`); the source and the trial have the strip shapes `Γ_E λ_F(z^p)`, `Γ_K λ_T(z^p)`
(`lem:strip`); and the maximum whole of the mate and its counterpart on the source have equal
paired products with strip shapes `Γ_K λ(z^p)`, `Γ_E λ'(z^p)`. -/
theorem strict_product (hp : p ≠ 0) {n : ℕ}
    {UH UH' UT UT' GF ΓK ΓE lamF lamT GY GY' lam lam' : K⟦X⟧}
    (hlamF : constantCoeff lamF ≠ 0) (hlamT : constantCoeff lamT ≠ 0)
    (hlam : constantCoeff lam ≠ 0) (hΓK : constantCoeff ΓK ≠ 0) (hΓE : constantCoeff ΓE ≠ 0)
    (hGT : constantCoeff (UT * UT') ≠ 0) (hHF : AgreeBelow n (UH * UH') GF)
    (hF : AgreeBelow n GF (ΓE * expand p hp lamF))
    (hT : AgreeBelow n (UT * UT') (ΓK * expand p hp lamT)) (hG : AgreeBelow n GY GY')
    (hY : AgreeBelow n GY (ΓK * expand p hp lam))
    (hY' : AgreeBelow n GY' (ΓE * expand p hp lam')) :
    GriddedBelow p n (UH * UT⁻¹ * (UH' * UT'⁻¹)) := by
  rw [ratio_product_eq]
  have h1 := gridded_inner_ratio hp hlam hΓE hG hY hY'
  have h2 : GriddedBelow p n (ΓE * ΓK⁻¹) := by
    have hc : constantCoeff (ΓK * ΓE⁻¹) ≠ 0 := by
      rw [map_mul, PowerSeries.constantCoeff_inv]
      exact mul_ne_zero hΓK (inv_ne_zero hΓE)
    have h3 := h1.inv hp hc
    have hci : constantCoeff ΓE⁻¹ ≠ 0 := by
      rw [PowerSeries.constantCoeff_inv]
      exact inv_ne_zero hΓE
    have hii : ΓE⁻¹⁻¹ = ΓE := by
      symm
      rw [PowerSeries.eq_inv_iff_mul_eq_one hci]
      exact PowerSeries.mul_inv_cancel _ hΓE
    rwa [PowerSeries.mul_inv_rev, hii] at h3
  exact gridded_ratio_product hp hlamF hlamT hΓK hΓE hGT hHF hF hT h2

end SkewRestorationClock.Grid
