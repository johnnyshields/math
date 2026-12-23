/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/BorderComparisonAssembly.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Grid.BorderAssembly

/-!
# `BorderComparison` from named inputs

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:calibration`, proof).

`border_small` (`Grid.BorderAssembly`) proves the congruence `U_H U_{Y*} ≡ U_L U_R` modulo `f`
through degree `m`, for the first border of the mate and the matched border of the source.
`BorderInput` records what the rest of `NormalBorderData` needs and the paper takes from `lem:strip`
and from the field of the letters:

* `Rp = U_H / U_T` with `U_T` the forward input of the trial, of constant term one;
* the trial ends `U_T U_{Y*} ≡ Γ_K g₂` and the source ends `U_L U_R ≡ Γ_E g₁` below `m + 1`, with
  `g₁`, `g₂` gridded (`lem:strip`), `Γ_K ≠ 0`, `g₂ ≠ 0` at zero;
* the ratio `Γ_E / Γ_K` gridded (`Grid.strict_product`);
* regularity at `f` of the coefficients of `U_T U_{Y*}` through degree `m` and the field condition
  `LetterFree` of the defect (every relevant proper block ends below `S`).

`borderComparison_of_inputs` is then `BorderComparison` for the plus reading.  Only the first border
of the mate is used; the matched source border `i` is arbitrary.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon PowerSeries MvPolynomial

theorem isChildBoard_const {f : Lambda} {s : ℕ} (D : MateData f s) {k : ℕ} (hk : k < D.r)
    (hs : 0 < s) {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (h : IsChildBoard D k LY CY IY) :
    constantCoeff (unitU s (antiT LY) jtSeries) = 1 := by
  obtain ⟨hY, hCY, hIY⟩ := h
  have hea := D.e_eq k hk
  have hei : D.e k ∉ D.Qr := D.data.e_not_mem k (by omega)
  have hlY : Fin.last s ∉ IY := by
    intro h
    have := (hIY s (by omega)).1 h
    simp only [window, above, Finset.mem_filter] at this
    exact hei (by have h' : D.a (k + 1) + s = D.e k := by omega
                  rw [← h']; exact this.1.1)
  have h0Y : (0 : Fin (s + 1)) ∉ CY := by
    intro h
    have := (hCY 0 (by omega)).1 h
    simp only [window, above, Finset.mem_filter, add_zero] at this
    exact D.data.a_not_mem (k + 1) hk this.1.1
  obtain ⟨hH', h0H', -⟩ := board_antiT hY h0Y hlY
  exact constantCoeff_unitU _ _ (hH'.row_eq_zero 0 h0H')

/-- **The inputs of `BorderComparison` not derived here**, for one degree `m`. -/
def BorderInput {n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂} {f : Lambda} {s : ℕ}
    (O₁ : ProfileOcc P₁ f s) (O₂ : ProfileOcc P₂ f s) (S : ℕ+) (p m : ℕ)
    (Rp : LambdaField⟦X⟧) : Prop :=
  ∃ (UT ΓE ΓK g₂ : LambdaField⟦X⟧),
    Rp = unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries * UT⁻¹ ∧
    constantCoeff UT = 1 ∧
    (∀ (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField) (CY IY : Finset (Fin (s + 1))),
      IsChildBoard O₂.mate 0 LY CY IY →
      LocSeries f m (UT * unitU s (antiT LY) jtSeries) ∧
        AgreeBelow (m + 1) (UT * unitU s (antiT LY) jtSeries) (ΓK * g₂)) ∧
    (∀ UL UR : LambdaField⟦X⟧, EndForward O₁ UL → EndTurned O₁ UR →
      ∃ g₁, AgreeBelow (m + 1) (UL * UR) (ΓE * g₁) ∧ GriddedBelow p (m + 1) g₁) ∧
    constantCoeff ΓK ≠ 0 ∧ constantCoeff g₂ ≠ 0 ∧
    GriddedBelow p (m + 1) g₂ ∧ GriddedBelow p (m + 1) (ΓE * ΓK⁻¹) ∧
    LetterFree S (coeff m Rp)

/-- **`NormalBorderData` for one degree**, from `border_small` and `BorderInput`. -/
theorem normalBorderData_of_inputs {n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂} {f : Lambda}
    {s : ℕ} (hf : Prime f) (hfs : ∀ u ∈ f.vars, (u : ℕ) ≤ s) (hs : 0 < s)
    (hd : pderiv s.toPNat' f ∉ Ideal.span {f}) (O₁ : ProfileOcc P₁ f s) (O₂ : ProfileOcc P₂ f s)
    (hM : P₁.schur = P₂.schur) (hMne : P₁.schur ∉ Ideal.span {f})
    (hP : (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det)
    (hε₁ : ∀ k, k < O₁.r → ∃ ε : ℤˣ, occMinor O₁.mate.Qr O₁.mate.Qc O₁.mate.a O₁.mate.e k =
      ((ε : ℤ) : Lambda) * f)
    (hε₂ : ∀ k, k < O₂.r → ∃ ε : ℤˣ, occMinor O₂.mate.Qr O₂.mate.Qc O₂.mate.a O₂.mate.e k =
      ((ε : ℤ) : Lambda) * f)
    {S : ℕ+} {p m : ℕ} {Rp : LambdaField⟦X⟧} (hms : m < s) (hma : m < O₂.a 1)
    (hin : BorderInput O₁ O₂ S p m Rp) :
    ∃ UH UY UL UR UT ΓE ΓK g₁ g₂ : LambdaField⟦X⟧,
      NormalBorderData f p m Rp UH UY UL UR UT ΓE ΓK g₁ g₂ ∧ LetterFree S (coeff m Rp) := by
  obtain ⟨UT, ΓE, ΓK, g₂, hR, hUT, hend, hsrc, hΓK, hg₂, hg2, hratio, hfree⟩ := hin
  obtain ⟨UL, UR, UY, hUL, hUR, ⟨LY, CY, IY, hY, hUY⟩, hsmall⟩ :=
    border_small hf hfs hs hd O₁ O₂ hM hMne hP hε₁ hε₂ hms hma
  obtain ⟨g₁, hsrc', hg1⟩ := hsrc UL UR hUL hUR
  obtain ⟨hloc, htrial⟩ := hend LY CY IY hY
  have hconst := isChildBoard_const O₂.mate (by have h : 0 < O₂.r := O₂.r_pos; exact h) hs hY
  rw [← hUY] at hloc htrial hconst
  refine ⟨_, UY, UL, UR, UT, ΓE, ΓK, g₁, g₂, ⟨hR, hUT, hconst, hloc, hsmall, hsrc',
    htrial, hΓK, hg₂, hg1, hg2, hratio⟩, hfree⟩

/-- **`BorderComparison` for the plus reading from the named inputs.**  `f = h_S + γ` is monic
linear in its top letter `S = s`, and `m < t p` gives `m < s` and `m < a_1`. -/
theorem borderComparison_of_inputs {n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂} {f γ : Lambda}
    {s : ℕ} (hf : Prime f) (hfs : ∀ u ∈ f.vars, (u : ℕ) ≤ s) (hs : 0 < s)
    (hd : pderiv s.toPNat' f ∉ Ideal.span {f}) (O₁ : ProfileOcc P₁ f s) (O₂ : ProfileOcc P₂ f s)
    (hM : P₁.schur = P₂.schur) (hMne : P₁.schur ∉ Ideal.span {f})
    (hP : (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det)
    (hε₁ : ∀ k, k < O₁.r → ∃ ε : ℤˣ, occMinor O₁.mate.Qr O₁.mate.Qc O₁.mate.a O₁.mate.e k =
      ((ε : ℤ) : Lambda) * f)
    (hε₂ : ∀ k, k < O₂.r → ∃ ε : ℤˣ, occMinor O₂.mate.Qr O₂.mate.Qc O₂.mate.a O₂.mate.e k =
      ((ε : ℤ) : Lambda) * f)
    (hfγ : f = X s.toPNat' + γ) (hγ : s.toPNat' ∉ γ.vars) {p w t : ℕ}
    {largeP largeM : ℕ → ℕ → Prop} {Rp Rm : PowerSeries LambdaField}
    (hbounds : ∀ m, m < t * p → m < s ∧ m < O₂.a 1)
    (hin : ∀ m, m < t * p → BorderInput O₁ O₂ s.toPNat' p m Rp) :
    BorderComparison p w t largeP largeM Rp Rm := by
  intro m hmt _ _ _ _ _ _ _ _
  obtain ⟨hms, hma⟩ := hbounds m hmt
  obtain ⟨UH, UY, UL, UR, UT, ΓE, ΓK, g₁, g₂, hD, hfree⟩ :=
    normalBorderData_of_inputs hf hfs hs hd O₁ O₂ hM hMne hP hε₁ hε₂ hms hma (hin m hmt)
  exact ⟨s.toPNat', f, γ, UH, UY, UL, UR, UT, ΓE, ΓK, g₁, g₂, hf, hfγ, hγ, hfree, hD⟩

/-- **`lem:calibration` over `Frac Λ` from the border inputs.**  The geometric half of the lemma
(`NormalComparison`) is derived from `borderComparison_of_inputs`, so the lemma is conditional only on
the named inputs: the strip shapes (`BorderInput`), `ExtendsThrough`, `eq:strict-product` and the
profile data of the mate and the source. -/
theorem lem_calibration_of_border_inputs {n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂}
    {f γ : Lambda} {s : ℕ} (hf : Prime f) (hfs : ∀ u ∈ f.vars, (u : ℕ) ≤ s) (hs : 0 < s)
    (hd : pderiv s.toPNat' f ∉ Ideal.span {f}) (O₁ : ProfileOcc P₁ f s) (O₂ : ProfileOcc P₂ f s)
    (hM : P₁.schur = P₂.schur) (hMne : P₁.schur ∉ Ideal.span {f})
    (hP : (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det)
    (hε₁ : ∀ k, k < O₁.r → ∃ ε : ℤˣ, occMinor O₁.mate.Qr O₁.mate.Qc O₁.mate.a O₁.mate.e k =
      ((ε : ℤ) : Lambda) * f)
    (hε₂ : ∀ k, k < O₂.r → ∃ ε : ℤˣ, occMinor O₂.mate.Qr O₂.mate.Qc O₂.mate.a O₂.mate.e k =
      ((ε : ℤ) : Lambda) * f)
    (hfγ : f = X s.toPNat' + γ) (hγ : s.toPNat' ∉ γ.vars) {p w t : ℕ} (hp : p ≠ 0)
    {largeP largeM : ℕ → ℕ → Prop} (hposP : ∀ a l, largeP a l → 0 < a)
    (hposM : ∀ a l, largeM a l → 0 < a) {Rp Rm : PowerSeries LambdaField}
    (hp0 : constantCoeff Rp = 1) (hm0 : constantCoeff Rm = 1)
    (hprod : GriddedBelow p (t * p) (Rp * Rm)) (hextp : ExtendsThrough p w largeP Rp)
    (hextm : ExtendsThrough p w largeM Rm)
    (hbounds : ∀ m, m < t * p → m < s ∧ m < O₂.a 1)
    (hin : ∀ m, m < t * p → BorderInput O₁ O₂ s.toPNat' p m Rp) :
    GriddedBelow p (t * p + 1) Rp ∧ GriddedBelow p (t * p + 1) Rm :=
  lem_calibration_of_comparison hposP hposM hp0 hm0 hprod hextp hextm
    (normalComparison_of_border hp
      (borderComparison_of_inputs (largeP := largeP) (largeM := largeM) (Rm := Rm) (w := w) hf hfs
        hs hd O₁ O₂ hM hMne hP hε₁ hε₂ hfγ hγ hbounds hin))

end SkewRestorationClock.Grid
