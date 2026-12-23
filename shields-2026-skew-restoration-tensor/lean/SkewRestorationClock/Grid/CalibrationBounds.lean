/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/CalibrationBounds.lean (dependency closure of the cell admission)
import SkewRestorationClock.Grid.CalibrationFinal
import SkewRestorationClock.Grid.LowCut
import SkewRestorationClock.Grid.FreeCutsInputs

/-!
# `lem:calibration` with the bounds `m < s`, `m < a₁` derived

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:calibration`): "By `lem:extension` no large interval contains `m` in either read.  In
particular every maximum starts after `m`."

`lem_calibration_final` takes `∀ m < t p, m < s ∧ m < a₁` as a hypothesis.  The border comparison is
used only at a least defect `m`, where no large interval contains `m` in either read, and
`m < a₁` follows: the first occurrence of the maximum prime opens a large interval of coarse span
`t` at `a₁`, and `m < t p ≤ a₁ + t p`.  `lem_calibration_final'` replaces the hypothesis by
`t p ≤ s` (the span of the maximum whole is `t p + w`) and the layout fact `hmax`: the first
occurrence of the maximum prime in the mate is the opening of a large interval of span `t` in the
forward read.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Compensation PowerSeries MvPolynomial

/-- **`BorderComparisonGen` with `m < a₁` derived at the least defect.** -/
theorem borderComparison_of_inputs_gen' {n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂}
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
    (hts : t * p ≤ s) (hmax : ∃ a, a * p = O₂.a 1 ∧ largeP a t)
    (hin : ∀ m, m < t * p → BorderInput O₁ O₂ s.toPNat' p m Rp) :
    BorderComparisonGen p w t largeP largeM Rp Rm := by
  intro m hmt _ _ _ _ _ _ hlp _
  have hms : m < s := lt_of_lt_of_le hmt hts
  have hma : m < O₂.a 1 := by
    obtain ⟨a, ha, hl⟩ := hmax
    by_contra h
    push_neg at h
    refine hlp a t hl ⟨by rw [ha]; exact h, ?_⟩
    nlinarith [Nat.zero_le w, Nat.zero_le (a * p)]
  obtain ⟨UH, UY, UL, UR, UT, ΓE, ΓK, g₁, g₂, hD, hfree⟩ :=
    normalBorderData_of_inputs hf hfs hs hd O₁ O₂ hM hMne hP hε₁ hε₂ hms hma (hin m hmt)
  exact ⟨s.toPNat', f, c, r, UH, UY, UL, UR, UT, ΓE, ΓK, g₁, g₂, hf, hfe, hc, hcS, hrS, hfree, hD⟩

/-- **`lem:calibration`, assembled, with the bounds derived.** -/
theorem lem_calibration_final' {n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂} {f : Lambda}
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
    (hts : t * p ≤ s) (hmax : ∃ a, a * p = O₂.a 1 ∧ largeP a t)
    (hbal : ∀ m, m < t * p → ∃ q, m < q ∧ 0 < q ∧ Bal (profRows P₂) (profCols P₂) q ∧
      q ≤ Prof.span P₂ + 1 ∧ q ≤ s)
    (hdata : ∀ m, m < t * p → BorderData O₁ O₂ s.toPNat' p m Rp) :
    GriddedBelow p (t * p + 1) Rp ∧ GriddedBelow p (t * p + 1) Rm := by
  obtain ⟨c, r, hfe, hc, hcS, hrS⟩ := prime_form_of_profileOcc O₂ hs hd
  have hcoe : ((s.toPNat' : ℕ+) : ℕ) = s := PNat.toPNat'_coe hs
  have hin : ∀ m, m < t * p → BorderInput O₁ O₂ s.toPNat' p m Rp := fun m hm => by
    obtain ⟨q, hmq, hq0, hqb, hqs, hqS⟩ := hbal m hm
    exact borderInput_of_low' hf O₁ O₂ hs hd (occ_of_profile O₂ 0 O₂.r_pos)
      (lt_of_lt_of_le hm hts).le hfe hc hcS hrS
      (borderInputLow_of_data O₁ O₂ (hdata m hm) hmq hq0 hqb hqs (by rw [hcoe]; exact hqS))
  exact lem_calibration hposP hposM hp0 hm0 hprod hextp hextm
    (defectExcluded_of_border_gen hp
      (borderComparison_of_inputs_gen' (largeP := largeP) (largeM := largeM) (Rm := Rm) (w := w)
        hf hfs hs hd O₁ O₂ hM hMne hP (occ_of_profile O₁) (occ_of_profile O₂) hfe hc hcS hrS hts
        hmax hin))


/-- **The balance of the proper flags at a cut of the proper padded inverse.** -/
theorem bal_of_isCut_profile {n : ℕ} (P : Profile n) {q : ℕ}
    (hcut : IsCut (Prof.properPaddedInverse P) q) : Bal (profRows P) (profCols P) q := by
  have hv : ∀ (A : Finset (Fin (Prof.span P + 1))) (B : Finset ℕ), (∀ c, c ∈ posSet A ↔ c ∈ B) →
      valSet A = B := fun A B h => by
    ext c; rw [mem_valSet, h]
  have hI := hv _ _ (mem_posSet_properRow P)
  have hC := hv _ _ (mem_posSet_properCol P)
  have := card_lt_eq_of_isCut (Prof.isPaddedInverse_properPaddedInverse P) hcut
  rw [← hI, ← hC]
  unfold Bal
  rw [← valSet_filter_lt, ← valSet_filter_lt, card_valSet, card_valSet]
  exact this

/-- **`lem:calibration`, assembled, with the bounds and the balanced cut derived from the layout.**
`hbal` is replaced by the cuts of the layout in the forward read of the mate: the cuts at the two
ends of every large interval and at every free head (`mate_cut_after`), with `t ≤ M`.  `BorderData`
is needed only at a position `m` that lies in no large interval of the forward read: there the
coarse children of the trial end by `m / p` (`children_end_by`), so the low coefficients of the
trial come from `trial_lowCoeffs_of_layout`. -/
theorem lem_calibration_final'' {n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂} {f : Lambda}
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
    (hts : t * p ≤ s) (hspan : s ≤ Prof.span P₂) (hmax : ∃ a, a * p = O₂.a 1 ∧ largeP a t)
    {M : ℕ} (hMt : t ≤ M)
    (hcutH : ∀ a l, largeP a l → IsCut (Prof.properPaddedInverse P₂) (a * p) ∧
      IsCut (Prof.properPaddedInverse P₂) (a * p + (l * p + w + 1)))
    (hfree : FreeHeadCuts (Prof.properPaddedInverse P₂) p w M
      (fun i => ∃ a l, largeP a l ∧ a ≤ i ∧ i ≤ a + l))
    (hdata : ∀ m, m < t * p → (∀ a l, largeP a l → ¬ (a * p ≤ m ∧ m ≤ (a + l) * p + w)) →
      BorderData O₁ O₂ s.toPNat' p m Rp) :
    GriddedBelow p (t * p + 1) Rp ∧ GriddedBelow p (t * p + 1) Rm := by
  obtain ⟨c, r, hfe, hc, hcS, hrS⟩ := prime_form_of_profileOcc O₂ hs hd
  have hcoe : ((s.toPNat' : ℕ+) : ℕ) = s := PNat.toPNat'_coe hs
  have hp0' : 0 < p := Nat.pos_of_ne_zero hp
  refine lem_calibration hposP hposM hp0 hm0 hprod hextp hextm
    (defectExcluded_of_border_gen hp ?_)
  intro m hmt hmd hgp hgm hnp hnm hopp hlp hlm
  have hms : m < s := lt_of_lt_of_le hmt hts
  have hma : m < O₂.a 1 := by
    obtain ⟨a, ha, hl⟩ := hmax
    by_contra h
    push_neg at h
    refine hlp a t hl ⟨by rw [ha]; exact h, ?_⟩
    nlinarith [Nat.zero_le w, Nat.zero_le (a * p)]
  have hi0 : m / p + 1 ≤ M := by
    have : m / p < t := (Nat.div_lt_iff_lt_mul hp0').2 hmt
    omega
  have hcut := mate_cut_after hcutH hfree hp0' hi0 hlp
  have hq : (m / p + 1) * p ≤ t * p := Nat.mul_le_mul_right p (by
    have : m / p < t := (Nat.div_lt_iff_lt_mul hp0').2 hmt
    omega)
  have hmq : m < (m / p + 1) * p := by
    have := Nat.div_add_mod m p
    have := Nat.mod_lt m hp0'
    rw [Nat.add_mul, one_mul]
    nlinarith
  have hin : BorderInput O₁ O₂ s.toPNat' p m Rp :=
    borderInput_of_low' hf O₁ O₂ hs hd (occ_of_profile O₂ 0 O₂.r_pos) hms.le hfe hc hcS hrS
      (borderInputLow_of_data O₁ O₂ (hdata m hmt hlp) hmq (by omega) (bal_of_isCut_profile P₂ hcut)
        (by omega) (by rw [hcoe]; omega))
  obtain ⟨UH, UY, UL, UR, UT, ΓE, ΓK, g₁, g₂, hD, hfree'⟩ :=
    normalBorderData_of_inputs hf hfs hs hd O₁ O₂ hM hMne hP (occ_of_profile O₁)
      (occ_of_profile O₂) hms hma hin
  exact ⟨s.toPNat', f, c, r, UH, UY, UL, UR, UT, ΓE, ΓK, g₁, g₂, hf, hfe, hc, hcS, hrS, hfree', hD⟩

end SkewRestorationClock.Grid
