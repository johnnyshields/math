/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/NormalComparison.lean (incident-end signal or its nonvanishing support)
import SkewRestorationClock.Grid.CalibrationNormal

/-!
# The normal comparison of `lem:calibration`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:calibration`, proof): "For the disputed `m < t p`, divide by `U_{T_K} U_{Y^*}`.  The two
source ends give `Γ_E` times a grid unit, the trial and incident mate child `Γ_K` times a grid
unit, by `lem:strip`.  Thus `eq:strict-product` gives a gridded right side before reduction.  Only
regular truncated coefficients were divided, not an entire possibly singular parent inverse.  The
defect vanishes on the normal."

The border comparison `eq:normal-border`, `U_H U_{Y^*} ≡ U_left U_right (mod (f, z^{m+1}))`, is the
analog through degree `m` of the border comparison of `lem:windows` (`Windows.gOf_small`).  Divided
by `U_{T_K} U_{Y^*}` it says that the ratio `R` is congruent modulo `f`, through degree `m`, to a
series `B` that is gridded through `m` (`Γ_E / Γ_K` and grid units).  `NormalComparison` records this
output for a least defect: a prime `f = h_S + γ`, the field condition on the defect, and the series
`B`.  `defectVanishesOnNormal_of_comparison` derives `DefectVanishesOnNormal` from it
(`fSmall_of_cong_gridded`: a nongrid coefficient of a series congruent to a gridded one vanishes
on the normal).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows PowerSeries
  MvPolynomial

/-- **A nongrid coefficient of a series congruent to a gridded series vanishes on the normal.** -/
theorem fSmall_of_cong_gridded {f : Lambda} {p m : ℕ} (hm : ¬ p ∣ m)
    {R B : PowerSeries LambdaField} (hcong : FSmall f (coeff m (R - B)))
    (hB : GriddedBelow p (m + 1) B) : FSmall f (coeff m R) := by
  have h0 : coeff m B = 0 := hB m (Nat.lt_succ_self m) hm
  rwa [map_sub, h0, sub_zero] at hcong

/-- **The output of the border comparison for a least defect** (named input).  For a least defect
`m < t p` (opposite in the two reads, in no large interval) there are a prime `f = h_S + γ`, a
series `B` gridded through `m` and congruent to `R_+` modulo `f` in degree `m`, and the defect
`[z^m] R_+` is a quotient of polynomials free of `h_S`.  Here `B` is the quotient
`U_left U_right / (U_{T_K} U_{Y^*})` of the border comparison, equal to `Γ_E / Γ_K` times a grid
unit. -/
def NormalComparison (p w t : ℕ) (largeP largeM : ℕ → ℕ → Prop)
    (Rp Rm : PowerSeries LambdaField) : Prop :=
  ∀ m, m < t * p → ¬ p ∣ m → GriddedBelow p m Rp → GriddedBelow p m Rm → coeff m Rp ≠ 0 →
    coeff m Rm ≠ 0 → coeff m Rp + coeff m Rm = 0 →
    (∀ a l, largeP a l → ¬ (a * p ≤ m ∧ m ≤ (a + l) * p + w)) →
    (∀ a l, largeM a l → ¬ (a * p ≤ m ∧ m ≤ (a + l) * p + w)) →
    ∃ (S : ℕ+) (f γ : Lambda) (B : PowerSeries LambdaField), Prime f ∧ f = X S + γ ∧
      S ∉ γ.vars ∧ LetterFree S (coeff m Rp) ∧ FSmall f (coeff m (Rp - B)) ∧
      GriddedBelow p (m + 1) B

/-- **`DefectVanishesOnNormal` from the normal comparison.** -/
theorem defectVanishesOnNormal_of_comparison {p w t : ℕ} {largeP largeM : ℕ → ℕ → Prop}
    {Rp Rm : PowerSeries LambdaField} (h : NormalComparison p w t largeP largeM Rp Rm) :
    DefectVanishesOnNormal p w t largeP largeM Rp Rm := by
  intro m hmt hm hgp hgm hnp hnm hopp hlp hlm
  obtain ⟨S, f, γ, B, hf, hfγ, hγ, hfree, hcong, hB⟩ := h m hmt hm hgp hgm hnp hnm hopp hlp hlm
  exact ⟨S, f, γ, hf, hfγ, hγ, hfree, fSmall_of_cong_gridded hm hcong hB⟩

/-- **`lem:calibration` over `Frac Λ` from the normal comparison, the extension through large
intervals and `eq:strict-product`.** -/
theorem lem_calibration_of_comparison {p w t : ℕ} {largeP largeM : ℕ → ℕ → Prop}
    (hposP : ∀ a l, largeP a l → 0 < a) (hposM : ∀ a l, largeM a l → 0 < a)
    {Rp Rm : PowerSeries LambdaField} (hp0 : constantCoeff Rp = 1) (hm0 : constantCoeff Rm = 1)
    (hprod : GriddedBelow p (t * p) (Rp * Rm)) (hextp : ExtendsThrough p w largeP Rp)
    (hextm : ExtendsThrough p w largeM Rm)
    (hcmp : NormalComparison p w t largeP largeM Rp Rm) :
    GriddedBelow p (t * p + 1) Rp ∧ GriddedBelow p (t * p + 1) Rm :=
  lem_calibration_of_normal hposP hposM hp0 hm0 hprod hextp hextm
    (defectVanishesOnNormal_of_comparison hcmp)

end SkewRestorationClock.Grid
