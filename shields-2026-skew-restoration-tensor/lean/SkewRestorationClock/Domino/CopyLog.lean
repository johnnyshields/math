/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/CopyLog.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.CopyStripMotion

/-!
# Logarithmic derivatives of series that agree through a degree

Formalizes `shields-2026-skew-restoration-clock.tex`, «A component enclosing the first active row»
(`lem:ceiling`, `eq:copy`): "For every positive row `m ≤ n` differentiate the equality of the two
log ratios at degree `m` in positive log-heat directions through `U`."

* `log_deriv_agree`: if two units agree through degree `d` up to a nonzero constant factor, the
  coefficients `1, …, d` of their logarithmic derivatives (for any derivation of the coefficients)
  agree.
* `log_deriv_quot`: `D (a / b) / (a / b) = D a / a - D b / b` for units.
* `motion_agree`: for two strips with a component `[g, y]` each, whose ratios
  `r = U_A / û` agree through degree `d` up to a constant, the differences
  `P_S - P_A` (strip projection at row `m`, intrinsic projection at the local row `m`) of the two
  readings agree at `(m, κ)` for `1 ≤ m ≤ d`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewRestorationClock.Operators Matrix Finset PowerSeries

section Series

variable {K : Type*} [Field K]

theorem serD_X_pow_mul (D : Derivation ℤ K K) (e : K⟦X⟧) (k : ℕ) :
    serD D (X ^ k * e) = X ^ k * serD D e := by
  have h0 : serD D (X ^ k : K⟦X⟧) = 0 := by
    ext n
    rw [coeff_serD, coeff_X_pow]
    split_ifs <;> simp
  rw [serD_mul, h0]
  ring

/-- **The logarithmic derivative of a quotient.** -/
theorem log_deriv_quot (D : Derivation ℤ K K) {a b : K⟦X⟧} (ha : constantCoeff a ≠ 0)
    (hb : constantCoeff b ≠ 0) :
    serD D (a * b⁻¹) * (a * b⁻¹)⁻¹ = serD D a * a⁻¹ - serD D b * b⁻¹ := by
  have hb' : constantCoeff b⁻¹ ≠ 0 := by
    rw [PowerSeries.constantCoeff_inv]; exact inv_ne_zero hb
  have e1 : a * a⁻¹ = 1 := PowerSeries.mul_inv_cancel a ha
  have e2 : b * b⁻¹ = 1 := PowerSeries.mul_inv_cancel b hb
  have e3 : (a * b⁻¹)⁻¹ = a⁻¹ * b := by
    symm
    rw [PowerSeries.eq_inv_iff_mul_eq_one (by rw [map_mul]; exact mul_ne_zero ha hb')]
    linear_combination (b * b⁻¹) * e1 + e2
  rw [serD_mul, serD_inv D hb, e3]
  linear_combination (serD D a * a⁻¹) * e2 - (serD D b * b⁻¹) * (b * b⁻¹) * e1 -
    (serD D b * b⁻¹) * e2

/-- **Units that agree through degree `d` up to a constant have the same logarithmic derivative in
the degrees `1, …, d`.** -/
theorem log_deriv_agree (D : Derivation ℤ K K) {r₁ r₃ : K⟦X⟧} (h1 : constantCoeff r₁ ≠ 0)
    (h3 : constantCoeff r₃ ≠ 0) {c : K} (hc : c ≠ 0) {d : ℕ}
    (hag : ∀ m, m ≤ d → coeff m r₁ = c * coeff m r₃) {m : ℕ} (hm1 : 1 ≤ m) (hmd : m ≤ d) :
    coeff m (serD D r₁ * r₁⁻¹) = coeff m (serD D r₃ * r₃⁻¹) := by
  have hdiv : (X : K⟦X⟧) ^ (d + 1) ∣ r₁ - C c * r₃ := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro n hn
    rw [map_sub, coeff_C_mul, hag n (by omega), sub_self]
  obtain ⟨e, he⟩ := hdiv
  have hr1 : r₁ = C c * r₃ + X ^ (d + 1) * e := by linear_combination he
  have E1 : r₁ * r₁⁻¹ = 1 := PowerSeries.mul_inv_cancel r₁ h1
  have E2 : r₃ * r₃⁻¹ = 1 := PowerSeries.mul_inv_cancel r₃ h3
  have E3 : C c * C c⁻¹ = (1 : K⟦X⟧) := by rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  have hinv : r₁⁻¹ = C c⁻¹ * r₃⁻¹ + X ^ (d + 1) * (-(r₁⁻¹ * r₃⁻¹ * C c⁻¹ * e)) := by
    linear_combination (r₃⁻¹ * C c⁻¹) * E1 - (r₁⁻¹ * C c * C c⁻¹) * E2 - r₁⁻¹ * E3 -
      (r₁⁻¹ * r₃⁻¹ * C c⁻¹) * hr1
  have hser : serD D r₁ = C (D c) * r₃ + C c * serD D r₃ + X ^ (d + 1) * serD D e := by
    rw [hr1, serD_add, serD_mul, serD_C, serD_X_pow_mul]
  have hC : C (D c) * C c⁻¹ = (C (D c * c⁻¹) : K⟦X⟧) := (map_mul C _ _).symm
  have hprod : serD D r₁ * r₁⁻¹ = C (D c * c⁻¹) + serD D r₃ * r₃⁻¹ + X ^ (d + 1) *
      ((C (D c) * r₃ + C c * serD D r₃) * (-(r₁⁻¹ * r₃⁻¹ * C c⁻¹ * e)) +
        serD D e * (C c⁻¹ * r₃⁻¹ + X ^ (d + 1) * (-(r₁⁻¹ * r₃⁻¹ * C c⁻¹ * e)))) := by
    rw [hser]
    linear_combination (C (D c) * r₃ + C c * serD D r₃ + X ^ (d + 1) * serD D e) * hinv +
      (C (D c) * C c⁻¹) * E2 + hC + (serD D r₃ * r₃⁻¹) * E3
  rw [hprod, map_add, map_add, PowerSeries.coeff_X_pow_mul', if_neg (by omega), add_zero,
    coeff_C]
  rw [if_neg (by omega), zero_add]

end Series

section Strip

variable {p : ℕ}

/-- The ratio `R = U_A / û` of the border series of the component `[g, y]` of the strip `S` to the
strip input. -/
noncomputable def compRatio (S : AnyStrip LambdaField p jtSeries) (g y : Fin p) : LambdaField⟦X⟧ :=
  compU jtSeries (constM S.L) g y * (S.û)⁻¹

/-- The intrinsic proper projection of the component `[g, y]` of the strip `S`. -/
noncomputable def compProj (S : AnyStrip LambdaField p jtSeries) (g y : Fin p) :
    Matrix (Fin p) (Fin p) LambdaField :=
  toep p (compU jtSeries (constM S.L) g y)⁻¹ * compInv (constM S.L) g y *
    toep p (jtSeries * compU jtSeries (constM S.L) g y)

theorem constantCoeff_compRatio (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries)
    {C I : Finset (Fin p)} {g y : Fin p}
    (h : CompData (toep p jtSeries) (constM S.L) C I g y) :
    constantCoeff (compRatio S g y) ≠ 0 := by
  unfold compRatio
  have h1 : constantCoeff (compU jtSeries (constM S.L) g y) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; exact coeff_compU_zero h
  rw [map_mul, h1, PowerSeries.constantCoeff_inv, one_mul]
  exact inv_ne_zero (S.û_const_ne hp)

/-- **The motion difference of two readings with agreeing ratios**: the differences
`P_S(m, κ) - P_A(g + m, g + κ)` of the strip projection and the intrinsic projection agree for two
readings whose ratios `U_A / û` agree through degree `d` up to a constant. -/
theorem motion_agree (hp : 0 < p) {S S' : AnyStrip LambdaField p jtSeries}
    {C I C' I' : Finset (Fin p)} {g y : Fin p}
    (h : CompData (toep p jtSeries) (constM S.L) C I g y)
    (h' : CompData (toep p jtSeries) (constM S'.L) C' I' g y)
    (D : SkewRestorationClock.Ribbon.DerOn LambdaField) {κ : ℕ}
    (hvar : IsVariation D p jtSeries ((X : LambdaField⟦X⟧) ^ κ)) {c : LambdaField} (hc : c ≠ 0)
    {d : ℕ} (hag : ∀ m, m ≤ d → coeff m (compRatio S g y) = c * coeff m (compRatio S' g y))
    {m : ℕ} (hm1 : 1 ≤ m) (hmd : m ≤ d) (hm : (g : ℕ) + m < p) (hκ : (g : ℕ) + κ < p) :
    constM (cycProj S.L jtSeries S.û) ⟨m, by omega⟩ ⟨κ, by omega⟩ -
        compProj S g y ⟨g + m, hm⟩ ⟨g + κ, hκ⟩ =
      constM (cycProj S'.L jtSeries S'.û) ⟨m, by omega⟩ ⟨κ, by omega⟩ -
        compProj S' g y ⟨g + m, hm⟩ ⟨g + κ, hκ⟩ := by
  have key : ∀ (T : AnyStrip LambdaField p jtSeries) {C I : Finset (Fin p)}
      (hT : CompData (toep p jtSeries) (constM T.L) C I g y),
      coeff m (serD D (compRatio T g y) * (compRatio T g y)⁻¹) =
        constM (cycProj T.L jtSeries T.û) ⟨m, by omega⟩ ⟨κ, by omega⟩ -
          compProj T g y ⟨g + m, hm⟩ ⟨g + κ, hκ⟩ := by
    intro T C I hT
    have hU1 : constantCoeff (compU jtSeries (constM T.L) g y) ≠ 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_compU_zero hT]; exact one_ne_zero
    rw [compRatio, log_deriv_quot D hU1 (T.û_const_ne hp), map_sub,
      hT.intrinsic_motion D hvar hm hκ,
      strip_motion T.isCycSignal D (by omega) hvar (by omega)]
    unfold compProj
    ring
  rw [← key S h, ← key S' h']
  exact log_deriv_agree D (constantCoeff_compRatio hp S h) (constantCoeff_compRatio hp S' h') hc hag
    hm1 hmd

end Strip

end SkewRestorationClock.Domino
