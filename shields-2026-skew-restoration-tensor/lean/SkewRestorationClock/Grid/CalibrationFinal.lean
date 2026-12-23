/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/CalibrationFinal.lean (dependency closure of the cell admission)
import SkewRestorationClock.Grid.NormalProfiles
import SkewRestorationClock.Grid.TrialCoarseLow

/-!
# `lem:calibration`, assembled

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:calibration`).  `lem_calibration_final` is `lem_calibration_of_profiles` with the border
inputs reduced to `BorderData`, whose fields are the strip shapes and the trial; the field
condition on `U_H` is replaced by a balanced cut of the mate parent through `m`
(`lowCoeffs_parent`).  The docstring of the theorem lists every remaining input.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Compensation PowerSeries MvPolynomial

/-- The border data of one degree `m`: `BorderInputLow'` without the field condition on `U_H`,
which comes from a balanced cut of the mate parent. -/
def BorderData {n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂} {f : Lambda} {s : ℕ}
    (O₁ : ProfileOcc P₁ f s) (O₂ : ProfileOcc P₂ f s) (S : ℕ+) (p m : ℕ)
    (Rp : LambdaField⟦X⟧) : Prop :=
  ∃ (UT ΓE ΓK g₂ : LambdaField⟦X⟧),
    Rp = unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries * UT⁻¹ ∧
    constantCoeff UT = 1 ∧
    LowCoeffs S m UT ∧
    (∀ (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField) (CY IY : Finset (Fin (s + 1))),
      IsChildBoard O₂.mate 0 LY CY IY →
      AgreeBelow (m + 1) (UT * unitU s (antiT LY) jtSeries) (ΓK * g₂)) ∧
    (∀ UL UR : LambdaField⟦X⟧, EndForward O₁ UL → EndTurned O₁ UR →
      ∃ g₁, AgreeBelow (m + 1) (UL * UR) (ΓE * g₁) ∧ GriddedBelow p (m + 1) g₁) ∧
    constantCoeff ΓK ≠ 0 ∧ constantCoeff g₂ ≠ 0 ∧
    GriddedBelow p (m + 1) g₂ ∧ GriddedBelow p (m + 1) (ΓE * ΓK⁻¹)

theorem borderInputLow_of_data {n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂} {f : Lambda}
    {s : ℕ} (O₁ : ProfileOcc P₁ f s) (O₂ : ProfileOcc P₂ f s) {S : ℕ+} {p m : ℕ}
    {Rp : LambdaField⟦X⟧} (h : BorderData O₁ O₂ S p m Rp) {q : ℕ} (hmq : m < q) (hq0 : 0 < q)
    (hbal : Bal (profRows P₂) (profCols P₂) q) (hqs : q ≤ Prof.span P₂ + 1)
    (hqS : q ≤ (S : ℕ)) : BorderInputLow' O₁ O₂ S p m Rp := by
  obtain ⟨UT, ΓE, ΓK, g₂, hR, hUT, hUTl, hend, hsrc, hΓK, hg₂, hg2, hratio⟩ := h
  exact ⟨UT, ΓE, ΓK, g₂, hR, hUT,
    (lowCoeffs_parent P₂ hq0 hbal hqs hqS).mono (by omega), hUTl, hend, hsrc, hΓK, hg₂, hg2,
    hratio⟩

/-- **`lem:calibration`, assembled.**  Let `P₁`, `P₂` be the profiles of the source and the mate
with occurrences `O₁`, `O₂` of a prime `f` of top letter `s` with `∂_s f ∉ (f)`, equal Schur
functions and equal proper determinants, and let `R_±` be the two ratios (constant term one),
gridded below `t p` in the product and extending through every large interval.  Then both ratios are
gridded through `t p`.

Derived here: the maximum prime is `c X_s + r` with `c ≠ 0` and `c`, `r` free of `h_s`; the two
occurrence systems for the minors of `f`; the regularity of `U_{Y*}` at `f`; regularity of the
ratio coefficients from the low coefficients; the normal comparison; the least-defect argument.

Named inputs, by bin.
* Layout (`conditional on the layout`): `hposP`, `hposM` (large intervals open after column zero),
  `hextp`, `hextm` (`ExtendsThrough`: `lem_extension_of_whole_child` and `lem_extension_free_head`,
  whose own inputs are the strip shape of the trial, independence of the coarse letters and the
  height of the child), `hbounds` (`m < s`, `m < a_1`), `hprod` (`strict_product_concrete`).
* Profile data (`conditional on lem:windows`): the nonassociation and equal-determinant facts in
  `O₁`, `O₂`, `hM`, `hMne`, `hP`.
* Balanced cut of the mate parent (`hbal`): a balanced position `q` of the proper flags with
  `m < q ≤ s`; it follows from `mate_cut_after`/`isCut_of_free_head` (free-head cuts, the cuts at
  the ends of large intervals, and `m` outside every large interval).
* `BorderData` (`conditional on lem:strip`): for each `m < t p`, a trial `U_T` with
  `LowCoeffs S m U_T` (`trial_lowCoeffs_of_coarse`, given the coarse square of the child containing
  `m / p`), the strip shapes `U_T U_{Y*} ≡ Γ_K g₂` and `U_L U_R ≡ Γ_E g₁` below `m + 1` for every
  child board and every pair of source ends (`strip_G_agree`, `border_ends_G`,
  `turned_border_agree`), gridded `g₁`, `g₂` and `Γ_E / Γ_K` (`strict_product_concrete`),
  `Γ_K(0) ≠ 0`, `g₂(0) ≠ 0`.
* Not covered: a coarse child that contains `m / p` and ends after `S` (`trial_lowCoeffs_of_coarse`
  needs `(Q + 1) p ≤ S`), and the layout and profile facts above, which are hypotheses here. -/
theorem lem_calibration_final {n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂} {f : Lambda}
    {s : ℕ} (hf : Prime f) (hfs : ∀ u ∈ f.vars, (u : ℕ) ≤ s) (hs : 0 < s)
    (hd : pderiv s.toPNat' f ∉ Ideal.span {f}) (O₁ : ProfileOcc P₁ f s) (O₂ : ProfileOcc P₂ f s)
    (hM : P₁.schur = P₂.schur) (hMne : P₁.schur ∉ Ideal.span {f})
    (hP : (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det) {p w t : ℕ} (hp : p ≠ 0)
    {largeP largeM : ℕ → ℕ → Prop} (hposP : ∀ a l, largeP a l → 0 < a)
    (hposM : ∀ a l, largeM a l → 0 < a) {Rp Rm : PowerSeries LambdaField}
    (hp0 : constantCoeff Rp = 1) (hm0 : constantCoeff Rm = 1)
    (hprod : GriddedBelow p (t * p) (Rp * Rm)) (hextp : ExtendsThrough p w largeP Rp)
    (hextm : ExtendsThrough p w largeM Rm)
    (hbounds : ∀ m, m < t * p → m < s ∧ m < O₂.a 1)
    (hbal : ∀ m, m < t * p → ∃ q, m < q ∧ 0 < q ∧ Bal (profRows P₂) (profCols P₂) q ∧
      q ≤ Prof.span P₂ + 1 ∧ q ≤ s)
    (hdata : ∀ m, m < t * p → BorderData O₁ O₂ s.toPNat' p m Rp) :
    GriddedBelow p (t * p + 1) Rp ∧ GriddedBelow p (t * p + 1) Rm := by
  obtain ⟨c, r, hfe, hc, hcS, hrS⟩ := prime_form_of_profileOcc O₂ hs hd
  have hcoe : ((s.toPNat' : ℕ+) : ℕ) = s := PNat.toPNat'_coe hs
  refine lem_calibration_of_profiles hf hfs hs hd O₁ O₂ hM hMne hP hp hposP hposM hp0 hm0 hprod
    hextp hextm hbounds fun m hm => ?_
  obtain ⟨q, hmq, hq0, hqb, hqs, hqS⟩ := hbal m hm
  exact borderInput_of_low' hf O₁ O₂ hs hd (occ_of_profile O₂ 0 O₂.r_pos) (hbounds m hm).1.le hfe
    hc hcS hrS (borderInputLow_of_data O₁ O₂ (hdata m hm) hmq hq0 hqb hqs (by rw [hcoe]; exact hqS))

end SkewRestorationClock.Grid
