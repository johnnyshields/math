/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/NormalBorder.lean (incident-end signal or its nonvanishing support)
import SkewRestorationClock.Grid.NormalComparison
import SkewRestorationClock.Grid.SmallSeries
import SkewRestorationClock.Grid.StrictProduct
import SkewRestorationClock.Windows.BordersMatch
import SkewRestorationClock.Windows.BordersBoard

/-!
# The border comparison of `lem:calibration`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:calibration`, proof): "For the border of top `a + S` the prefix comparison following
`eq:borders` applies through `m`, since `m < S` and `m < a`.  If `Y` is the selected whole, this
gives `U_H U_{Y^*} = U_left U_right (mod (f, z^{m+1}))` in the chosen reading. ...  For the disputed
`m < t p`, divide by `U_{T_K} U_{Y^*}`.  The two source ends give `Γ_E` times a grid unit, the trial
and incident mate child `Γ_K` times a grid unit, by `lem:strip`.  Thus `eq:strict-product` gives a
gridded right side before reduction."

* `border_G_congruence` (built content, a restatement of `Windows.profiles_match` and
  `Windows.mates_G_small`): two profiles with equal Schur function and equal proper determinant and
  occurrences of a prime `f` of span `s` have, for every border of the second, a matched border of
  the first, with border boards `L₁`, `L₂` of the same span `m` whose products `G = U^* U` agree
  modulo `f` in every degree `d < m` with `s < m - d`.  This is `eq:normal-border` before the
  identification of `G` of the border board with `U_H U_{Y^*}` (prefix locality of the end inputs).
* `NormalBorderData`: what the argument produces for a least defect `m`: the congruence
  `SmallSeries f m (U_H U_Y - U_L U_R)`, the strip shapes of the two ends and the gridded ratio of
  `eq:strict-product`.
* `exists_gridded_normal_quotient`: the division by `U_T U_Y` (regular coefficients) gives a series
  `B` gridded through `m` with `R - B` small.
* `BorderComparison` is the named input; `normalComparison_of_border` derives
  `NormalComparison` from it.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon PowerSeries MvPolynomial

/-! ### The built content: matched borders have congruent `G` -/

/-- **The `G` of matched border boards agree modulo `f`** (`Windows.profiles_match`,
`Windows.mates_G_small`). -/
theorem border_G_congruence {n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂} {f : Lambda} {s : ℕ}
    (hf : Prime f) (hfs : ∀ u ∈ f.vars, (u : ℕ) ≤ s) (hs : 0 < s)
    (hd : pderiv s.toPNat' f ∉ Ideal.span {f}) (O₁ : ProfileOcc P₁ f s) (O₂ : ProfileOcc P₂ f s)
    (hM : P₁.schur = P₂.schur) (hMne : P₁.schur ∉ Ideal.span {f})
    (hP : (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det) {j : ℕ} (hj : j ≤ O₂.mate.r) :
    ∃ i ≤ O₁.mate.r, ∃ m : ℕ, O₁.mate.e i - O₁.mate.a i = m ∧ O₂.mate.e j - O₂.mate.a j = m ∧
      ∃ (L₁ L₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
        (C₁ I₁ C₂ I₂ : Finset (Fin (m + 1))),
        IsPaddedInverse (mulMat m jtSeries) L₁ C₁ I₁ ∧
        IsPaddedInverse (mulMat m jtSeries) L₂ C₂ I₂ ∧
        ∀ d, d < m → s < m - d →
          FSmall f (coeff d (gOf m jtSeries L₁) - coeff d (gOf m jtSeries L₂)) :=
  mates_G_small hf hfs O₁.mate O₂.mate (profiles_match hf hfs hs hd O₁ O₂ hM hMne hP).2 hj

/-- **`eq:normal-border` from the congruence of the border boards.**  If the border boards
`L₁`, `L₂` of span `mb` have `G` congruent modulo `f` in the degrees `d < mb` with `S < mb - d`, the
products `U_H U_Y` and `U_L U_R` agree with `G(L₁)`, `G(L₂)` through degree `m`, and
`m + S < mb`, then `U_H U_Y - U_L U_R` is small at `f` through degree `m`.  The two agreements are
the identification of the border `G` with the products of the end inputs (prefix locality). -/
theorem smallSeries_border_of_G {f : Lambda} (hf : Prime f) {S mb m : ℕ} (hmb : m + S < mb)
    {L₁ L₂ : Matrix (Fin (mb + 1)) (Fin (mb + 1)) LambdaField}
    {UH UY UL UR : PowerSeries LambdaField}
    (hG : ∀ d, d < mb → S < mb - d →
      FSmall f (coeff d (gOf mb jtSeries L₁) - coeff d (gOf mb jtSeries L₂)))
    (h₁ : AgreeBelow (m + 1) (UH * UY) (gOf mb jtSeries L₁))
    (h₂ : AgreeBelow (m + 1) (UL * UR) (gOf mb jtSeries L₂)) :
    SmallSeries f m (UH * UY - UL * UR) := fun d hd => by
  rw [map_sub, h₁ d (Nat.lt_succ_of_le hd), h₂ d (Nat.lt_succ_of_le hd)]
  exact hG d (by omega) (by omega)

/-! ### The division by `U_{T_K} U_{Y^*}` -/

/-- **The data of the border comparison for a least defect `m`** (`R = U_H / U_T`).  `border` is
`eq:normal-border` (`U_H U_Y ≡ U_L U_R` modulo `f` through degree `m`, `U_Y = U_{Y^*}`);
`srcEnds`, `trialEnds` are the strip shapes of the source ends `Γ_E` and of the trial and incident
child `Γ_K` (each times a grid unit `g₁`, `g₂`); `ratio` is `eq:strict-product`; `locTY` is the
regularity of `U_T U_Y` at `f`. -/
structure NormalBorderData (f : Lambda) (p m : ℕ)
    (R UH UY UL UR UT ΓE ΓK g₁ g₂ : PowerSeries LambdaField) : Prop where
  hR : R = UH * UT⁻¹
  const_UT : constantCoeff UT = 1
  const_UY : constantCoeff UY = 1
  locTY : LocSeries f m (UT * UY)
  border : SmallSeries f m (UH * UY - UL * UR)
  srcEnds : AgreeBelow (m + 1) (UL * UR) (ΓE * g₁)
  trialEnds : AgreeBelow (m + 1) (UT * UY) (ΓK * g₂)
  const_ΓK : constantCoeff ΓK ≠ 0
  const_g₂ : constantCoeff g₂ ≠ 0
  grid₁ : GriddedBelow p (m + 1) g₁
  grid₂ : GriddedBelow p (m + 1) g₂
  ratio : GriddedBelow p (m + 1) (ΓE * ΓK⁻¹)

/-- **The division by `U_{T_K} U_{Y^*}`.**  From `NormalBorderData` there is a series `B`, gridded
through `m`, with `R - B` small at `f` through degree `m`. -/
theorem exists_gridded_normal_quotient {f : Lambda} (hf : Prime f) {p m : ℕ} (hp : p ≠ 0)
    {R UH UY UL UR UT ΓE ΓK g₁ g₂ : PowerSeries LambdaField}
    (D : NormalBorderData f p m R UH UY UL UR UT ΓE ΓK g₁ g₂) :
    ∃ B : PowerSeries LambdaField, GriddedBelow p (m + 1) B ∧ SmallSeries f m (R - B) := by
  have hTY0 : constantCoeff (UT * UY) = 1 := by rw [map_mul, D.const_UT, D.const_UY, one_mul]
  have hTY0' : constantCoeff (UT * UY) ≠ 0 := by rw [hTY0]; exact one_ne_zero
  refine ⟨UL * UR * (UT * UY)⁻¹, ?_, ?_⟩
  · -- gridded
    have hK0 : constantCoeff (ΓK * g₂) ≠ 0 := by
      rw [map_mul]; exact mul_ne_zero D.const_ΓK D.const_g₂
    have h1 : AgreeBelow (m + 1) (UL * UR * (UT * UY)⁻¹) (ΓE * g₁ * (ΓK * g₂)⁻¹) :=
      D.srcEnds.mul (D.trialEnds.inv hTY0' hK0)
    have e : ΓE * g₁ * (ΓK * g₂)⁻¹ = (ΓE * ΓK⁻¹) * (g₁ * g₂⁻¹) := by
      rw [PowerSeries.mul_inv_rev]; ring
    rw [e] at h1
    exact GriddedBelow.of_agree (D.ratio.mul hp (D.grid₁.mul hp (D.grid₂.inv hp D.const_g₂))) h1
  · -- small
    have hUY0 : constantCoeff UY ≠ 0 := by rw [D.const_UY]; exact one_ne_zero
    have hUY : UY * UY⁻¹ = 1 := PowerSeries.mul_inv_cancel UY hUY0
    have e : R - UL * UR * (UT * UY)⁻¹ = (UH * UY - UL * UR) * (UT * UY)⁻¹ := by
      rw [D.hR, PowerSeries.mul_inv_rev]
      calc UH * UT⁻¹ - UL * UR * (UY⁻¹ * UT⁻¹)
          = UH * UT⁻¹ * (UY * UY⁻¹) - UL * UR * (UY⁻¹ * UT⁻¹) := by rw [hUY, mul_one]
        _ = _ := by ring
    rw [e]
    exact SmallSeries.mul hf D.border (LocSeries.inv hf D.locTY hTY0)

/-! ### The named input -/

/-- **The border comparison for every least defect** (named input).  For a least defect `m < t p`
(opposite in the two reads, in no large interval) there are a prime `f = h_S + γ`, a defect that is
a quotient of polynomials free of `h_S`, and the data `NormalBorderData` of the comparison at the
first occurrence of a maximum prime. -/
def BorderComparison (p w t : ℕ) (largeP largeM : ℕ → ℕ → Prop)
    (Rp Rm : PowerSeries LambdaField) : Prop :=
  ∀ m, m < t * p → ¬ p ∣ m → GriddedBelow p m Rp → GriddedBelow p m Rm → coeff m Rp ≠ 0 →
    coeff m Rm ≠ 0 → coeff m Rp + coeff m Rm = 0 →
    (∀ a l, largeP a l → ¬ (a * p ≤ m ∧ m ≤ (a + l) * p + w)) →
    (∀ a l, largeM a l → ¬ (a * p ≤ m ∧ m ≤ (a + l) * p + w)) →
    ∃ (S : ℕ+) (f γ : Lambda) (UH UY UL UR UT ΓE ΓK g₁ g₂ : PowerSeries LambdaField),
      Prime f ∧ f = X S + γ ∧ S ∉ γ.vars ∧ LetterFree S (coeff m Rp) ∧
      NormalBorderData f p m Rp UH UY UL UR UT ΓE ΓK g₁ g₂

/-- **`NormalComparison` from the border comparison.** -/
theorem normalComparison_of_border {p w t : ℕ} (hp : p ≠ 0) {largeP largeM : ℕ → ℕ → Prop}
    {Rp Rm : PowerSeries LambdaField} (h : BorderComparison p w t largeP largeM Rp Rm) :
    NormalComparison p w t largeP largeM Rp Rm := by
  intro m hmt hm hgp hgm hnp hnm hopp hlp hlm
  obtain ⟨S, f, γ, UH, UY, UL, UR, UT, ΓE, ΓK, g₁, g₂, hf, hfγ, hγ, hfree, D⟩ :=
    h m hmt hm hgp hgm hnp hnm hopp hlp hlm
  obtain ⟨B, hB, hsmall⟩ := exists_gridded_normal_quotient hf hp D
  exact ⟨S, f, γ, B, hf, hfγ, hγ, hfree, hsmall m le_rfl, hB⟩

end SkewRestorationClock.Grid
