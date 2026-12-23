/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/CalibrationNormal.lean (incident-end signal or its nonvanishing support)
import SkewRestorationClock.Grid.Calibration
import SkewRestorationClock.Grid.NormalEmbedding

/-!
# `lem:calibration` over `Frac Λ`: the last step is proved

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:calibration`, proof): "The defect vanishes on the normal, impossible since its smaller letter
field embeds there."

Over `K = Frac Λ`, `DefectVanishesOnNormal` is the output of the geometric argument for a least
defect `m` (opposite in the two reads, in no large interval): there is a prime `f = h_S + γ`
(the maximum prime, `γ` free of `h_S`) such that the defect `[z^m] R_+` is a quotient of
polynomials free of `h_S` (the ratio coefficients through `m` lie in `ℚ(h_1, …, h_{S-1})`) and
vanishes on the normal of `f`.  `defectExcluded_of_normal` derives `DefectExcluded` from it by the
embedding `eq_zero_of_letterFree_of_fSmall`, and `lem_calibration_of_normal` is
`lem_calibration` with this reduced input.

Missing from the formalization: `DefectVanishesOnNormal` (the prefix comparison
`eq:normal-border` at the selected prime, the strip row bounds excluding a smaller covering
component, and the division by `U_{T_K} U_{Y^*}`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows PowerSeries
  MvPolynomial

/-- **The geometric half of `lem:calibration`** (named input).  A least nongrid defect `m < t p`
of the two ratios over `Frac Λ`, with opposite nonzero coefficients and in no large interval,
vanishes on the normal of a prime `f = h_S + γ` and is a quotient of polynomials free of `h_S`. -/
def DefectVanishesOnNormal (p w t : ℕ) (largeP largeM : ℕ → ℕ → Prop)
    (Rp Rm : PowerSeries LambdaField) : Prop :=
  ∀ m, m < t * p → ¬ p ∣ m → GriddedBelow p m Rp → GriddedBelow p m Rm → coeff m Rp ≠ 0 →
    coeff m Rm ≠ 0 → coeff m Rp + coeff m Rm = 0 →
    (∀ a l, largeP a l → ¬ (a * p ≤ m ∧ m ≤ (a + l) * p + w)) →
    (∀ a l, largeM a l → ¬ (a * p ≤ m ∧ m ≤ (a + l) * p + w)) →
    ∃ (S : ℕ+) (f γ : Lambda), Prime f ∧ f = X S + γ ∧ S ∉ γ.vars ∧
      LetterFree S (coeff m Rp) ∧ FSmall f (coeff m Rp)

/-- **The embedding closes `DefectExcluded`**: a defect that vanishes on the normal of a monic
prime and lies in the field of the letters free of `h_S` is zero. -/
theorem defectExcluded_of_normal {p w t : ℕ} {largeP largeM : ℕ → ℕ → Prop}
    {Rp Rm : PowerSeries LambdaField} (h : DefectVanishesOnNormal p w t largeP largeM Rp Rm) :
    DefectExcluded p w t largeP largeM Rp Rm := by
  intro m hmt hm hgp hgm hnp hnm hopp hlp hlm
  obtain ⟨S, f, γ, hf, hfγ, hγ, hfree, hsmall⟩ := h m hmt hm hgp hgm hnp hnm hopp hlp hlm
  exact hnp (eq_zero_of_letterFree_of_fSmall hf hfγ hγ hfree hsmall)

/-- **`lem:calibration` over `Frac Λ`** with the geometric input reduced to
`DefectVanishesOnNormal`. -/
theorem lem_calibration_of_normal {p w t : ℕ} {largeP largeM : ℕ → ℕ → Prop}
    (hposP : ∀ a l, largeP a l → 0 < a) (hposM : ∀ a l, largeM a l → 0 < a)
    {Rp Rm : PowerSeries LambdaField} (hp0 : constantCoeff Rp = 1) (hm0 : constantCoeff Rm = 1)
    (hprod : GriddedBelow p (t * p) (Rp * Rm)) (hextp : ExtendsThrough p w largeP Rp)
    (hextm : ExtendsThrough p w largeM Rm)
    (hnorm : DefectVanishesOnNormal p w t largeP largeM Rp Rm) :
    GriddedBelow p (t * p + 1) Rp ∧ GriddedBelow p (t * p + 1) Rm :=
  lem_calibration hposP hposM hp0 hm0 hprod hextp hextm (defectExcluded_of_normal hnorm)

end SkewRestorationClock.Grid
