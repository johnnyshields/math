/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/NormalGen.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Grid.BorderComparisonAssembly
import SkewRestorationClock.Compensation.Comp2NormalLift

/-!
# `lem:calibration` for a prime of the form `f = c h_S + r`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:calibration`, proof).

The maximum whole has the polynomial `f = s_Y = c X_S + r` with `c = ∂_{h_S} s_Y ≠ 0` and `c`,
`r` free of `h_S`; `c` is a unit only when `|Y| = span Y`, and the paper's monic `f` is
`χ = f / c` over `Frac Λ`.  `Grid.BorderComparison`, `NormalComparison`, `DefectVanishesOnNormal`
and the lift `eq_zero_of_letterFree_of_fSmall` are the case `c = 1`.  Here:

* `BorderComparisonGen` is `BorderComparison` for `f = c X_S + r`;
* `defectExcluded_of_border_gen` derives `DefectExcluded` from it by the lift
  `Compensation.eq_zero_of_letterFree_of_fSmall_gen`;
* `borderComparison_of_inputs_gen` and `lem_calibration_of_border_inputs_gen` are the analogs of
  `borderComparison_of_inputs` and `lem_calibration_of_border_inputs` (`border_small`,
  `border_ends_G` and the rest of the chain are already stated for a general prime `f`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Compensation PowerSeries MvPolynomial

/-- **`BorderComparison` for a prime `f = c X_S + r`**, `c ≠ 0`, `c`, `r` free of `h_S`. -/
def BorderComparisonGen (p w t : ℕ) (largeP largeM : ℕ → ℕ → Prop)
    (Rp Rm : PowerSeries LambdaField) : Prop :=
  ∀ m, m < t * p → ¬ p ∣ m → GriddedBelow p m Rp → GriddedBelow p m Rm → coeff m Rp ≠ 0 →
    coeff m Rm ≠ 0 → coeff m Rp + coeff m Rm = 0 →
    (∀ a l, largeP a l → ¬ (a * p ≤ m ∧ m ≤ (a + l) * p + w)) →
    (∀ a l, largeM a l → ¬ (a * p ≤ m ∧ m ≤ (a + l) * p + w)) →
    ∃ (S : ℕ+) (f c r : Lambda) (UH UY UL UR UT ΓE ΓK g₁ g₂ : PowerSeries LambdaField),
      Prime f ∧ f = c * X S + r ∧ c ≠ 0 ∧ S ∉ c.vars ∧ S ∉ r.vars ∧
      LetterFree S (coeff m Rp) ∧ NormalBorderData f p m Rp UH UY UL UR UT ΓE ΓK g₁ g₂

/-- **`DefectExcluded` from `BorderComparisonGen`.** -/
theorem defectExcluded_of_border_gen {p w t : ℕ} (hp : p ≠ 0) {largeP largeM : ℕ → ℕ → Prop}
    {Rp Rm : PowerSeries LambdaField} (h : BorderComparisonGen p w t largeP largeM Rp Rm) :
    DefectExcluded p w t largeP largeM Rp Rm := by
  intro m hmt hm hgp hgm hnp hnm hopp hlp hlm
  obtain ⟨S, f, c, r, UH, UY, UL, UR, UT, ΓE, ΓK, g₁, g₂, hf, hfe, hc, hcS, hrS, hfree, D⟩ :=
    h m hmt hm hgp hgm hnp hnm hopp hlp hlm
  obtain ⟨B, hB, hsmall⟩ := exists_gridded_normal_quotient hf hp D
  have hsm : FSmall f (coeff m Rp) := fSmall_of_cong_gridded hm (hsmall m le_rfl) hB
  exact hnp (eq_zero_of_letterFree_of_fSmall_gen hf hfe hc hcS hrS hfree hsm)

/-- **`borderComparison_of_inputs` for `f = c X_S + r`.** -/
theorem borderComparison_of_inputs_gen {n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂}
    {f c r : Lambda} {s : ℕ} (hf : Prime f) (hfs : ∀ u ∈ f.vars, (u : ℕ) ≤ s) (hs : 0 < s)
    (hd : pderiv s.toPNat' f ∉ Ideal.span {f}) (O₁ : ProfileOcc P₁ f s) (O₂ : ProfileOcc P₂ f s)
    (hM : P₁.schur = P₂.schur) (hMne : P₁.schur ∉ Ideal.span {f})
    (hP : (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det)
    (hε₁ : ∀ k, k < O₁.r → ∃ ε : ℤˣ, occMinor O₁.mate.Qr O₁.mate.Qc O₁.mate.a O₁.mate.e k =
      ((ε : ℤ) : Lambda) * f)
    (hε₂ : ∀ k, k < O₂.r → ∃ ε : ℤˣ, occMinor O₂.mate.Qr O₂.mate.Qc O₂.mate.a O₂.mate.e k =
      ((ε : ℤ) : Lambda) * f)
    (hfe : f = c * X s.toPNat' + r) (hc : c ≠ 0) (hcS : s.toPNat' ∉ c.vars)
    (hrS : s.toPNat' ∉ r.vars) {p w t : ℕ}
    {largeP largeM : ℕ → ℕ → Prop} {Rp Rm : PowerSeries LambdaField}
    (hbounds : ∀ m, m < t * p → m < s ∧ m < O₂.a 1)
    (hin : ∀ m, m < t * p → BorderInput O₁ O₂ s.toPNat' p m Rp) :
    BorderComparisonGen p w t largeP largeM Rp Rm := by
  intro m hmt _ _ _ _ _ _ _ _
  obtain ⟨hms, hma⟩ := hbounds m hmt
  obtain ⟨UH, UY, UL, UR, UT, ΓE, ΓK, g₁, g₂, hD, hfree⟩ :=
    normalBorderData_of_inputs hf hfs hs hd O₁ O₂ hM hMne hP hε₁ hε₂ hms hma (hin m hmt)
  exact ⟨s.toPNat', f, c, r, UH, UY, UL, UR, UT, ΓE, ΓK, g₁, g₂, hf, hfe, hc, hcS, hrS, hfree, hD⟩

/-- **`lem:calibration` over `Frac Λ` for `f = c X_S + r`, from the border inputs.** -/
theorem lem_calibration_of_border_inputs_gen {n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂}
    {f c r : Lambda} {s : ℕ} (hf : Prime f) (hfs : ∀ u ∈ f.vars, (u : ℕ) ≤ s) (hs : 0 < s)
    (hd : pderiv s.toPNat' f ∉ Ideal.span {f}) (O₁ : ProfileOcc P₁ f s) (O₂ : ProfileOcc P₂ f s)
    (hM : P₁.schur = P₂.schur) (hMne : P₁.schur ∉ Ideal.span {f})
    (hP : (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det)
    (hε₁ : ∀ k, k < O₁.r → ∃ ε : ℤˣ, occMinor O₁.mate.Qr O₁.mate.Qc O₁.mate.a O₁.mate.e k =
      ((ε : ℤ) : Lambda) * f)
    (hε₂ : ∀ k, k < O₂.r → ∃ ε : ℤˣ, occMinor O₂.mate.Qr O₂.mate.Qc O₂.mate.a O₂.mate.e k =
      ((ε : ℤ) : Lambda) * f)
    (hfe : f = c * X s.toPNat' + r) (hc : c ≠ 0) (hcS : s.toPNat' ∉ c.vars)
    (hrS : s.toPNat' ∉ r.vars) {p w t : ℕ} (hp : p ≠ 0)
    {largeP largeM : ℕ → ℕ → Prop} (hposP : ∀ a l, largeP a l → 0 < a)
    (hposM : ∀ a l, largeM a l → 0 < a) {Rp Rm : PowerSeries LambdaField}
    (hp0 : constantCoeff Rp = 1) (hm0 : constantCoeff Rm = 1)
    (hprod : GriddedBelow p (t * p) (Rp * Rm)) (hextp : ExtendsThrough p w largeP Rp)
    (hextm : ExtendsThrough p w largeM Rm)
    (hbounds : ∀ m, m < t * p → m < s ∧ m < O₂.a 1)
    (hin : ∀ m, m < t * p → BorderInput O₁ O₂ s.toPNat' p m Rp) :
    GriddedBelow p (t * p + 1) Rp ∧ GriddedBelow p (t * p + 1) Rm :=
  lem_calibration hposP hposM hp0 hm0 hprod hextp hextm
    (defectExcluded_of_border_gen hp
      (borderComparison_of_inputs_gen (largeP := largeP) (largeM := largeM) (Rm := Rm) (w := w)
        hf hfs hs hd O₁ O₂ hM hMne hP hε₁ hε₂ hfe hc hcS hrS hbounds hin))

end SkewRestorationClock.Grid
