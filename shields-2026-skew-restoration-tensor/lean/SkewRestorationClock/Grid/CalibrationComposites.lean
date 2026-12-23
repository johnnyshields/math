/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/CalibrationComposites.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Grid.CalibrationBounds
import SkewRestorationClock.Grid.StrictComposites
import SkewRestorationClock.Grid.StripEndsGeneral
import SkewRestorationClock.Grid.RatioConst
import SkewRestorationClock.Grid.BorderDataAssembly

/-!
# `lem:calibration` for a composite source, mate and trial over one legal mark

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:calibration`).

When the source `P₁`, the trial and every component of the occurrences are composites over one
legal mark `ω` with a long row `R`, `lem_calibration_of_composites` derives from `Strip.lem_strip`
the strip shapes behind `hprod` (`strict_product_of_composites`), the ends of the source
(`stripEndsBelow_of_composite`), the turned input of the incident mate child
(`childTurned_of_composite`), the strip shapes of the maximum whole and its counterpart and
`Γ_E / Γ_K` (`gammaRatio_gridded`).  What remains is the layout (`hposP`, `hposM`, `hextp`,
`hextm`, `hmax`, `hcutH`, `hfree`, `hts`, `hspan`), the composite form of the source and of the
components, and the low coefficients of the trial's strip form at a defect (`hlowT`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip PowerSeries

/-- The forward calibration ratio `U_{P₂} / U_{BT}`. -/
noncomputable def ratioP {n : ℕ} (P : Profile n) (BT : Diagram) : LambdaField⟦X⟧ :=
  unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries * (diagU BT)⁻¹

/-- The turned calibration ratio. -/
noncomputable def ratioM {n : ℕ} (P : Profile n) (BT : Diagram) : LambdaField⟦X⟧ :=
  unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries *
    (unitU (Prof.span (cellProfile BT).2) (antiT (bdL BT)) jtSeries)⁻¹

theorem lem_calibration_of_composites {n₁ n₂ : ℕ} {p w s t : ℕ} {f : Lambda}
    {P₁ : Profile n₁} {P₂ : Profile n₂} (S : Setting p w s f P₁ P₂) {ω : MarkedInner}
    (hω : ω.IsLegal) (hper : ω.period = p) (hf2 : 2 ≤ p) {R T AF : Diagram} {N MT MF : ℕ}
    {vF : ℤ × ℤ} (hR : IsConnectedSkew R) (hT : IsConnectedSkew T) (hAF : IsConnectedSkew AF)
    (hspR : span R = N) (hspT : span T = MT) (hspF : span AF = MF)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hTN : MT < N) (hFN : MF < N)
    (hnT : t * p ≤ MT * p) (hnF : t * p ≤ MF * p)
    (hcellsF : P₁.cells = translate vF (ω.compose AF))
    -- the components of the occurrences are composites over `ω`
    (hocc₁ : ∀ k (hk : k < S.O₁.r), ∃ (D : Diagram) (u : ℤ × ℤ) (MD : ℕ), IsConnectedSkew D ∧
      span D = MD ∧ MD < N ∧ t * p ≤ MD * p ∧
      (compProfile (S.O₁.flags.comp k hk)).cells = translate u (ω.compose D))
    (hocc₂ : ∀ k (hk : k < S.O₂.r), ∃ (D : Diagram) (u : ℤ × ℤ) (MD : ℕ), IsConnectedSkew D ∧
      span D = MD ∧ MD < N ∧ t * p ≤ MD * p ∧
      (compProfile (S.O₂.flags.comp k hk)).cells = translate u (ω.compose D))
    {kY : ℕ} (hkY : kY < S.O₂.r)
    -- layout
    {largeP largeM : ℕ → ℕ → Prop} (hposP : ∀ a l, largeP a l → 0 < a)
    (hposM : ∀ a l, largeM a l → 0 < a)
    (hextp : ExtendsThrough p w largeP (ratioP P₂ (ω.compose T)))
    (hextm : ExtendsThrough p w largeM (ratioM P₂ (ω.compose T)))
    (hts : t * p ≤ s) (hspan : s ≤ Prof.span P₂) (hmax : ∃ a, a * p = S.O₂.a 1 ∧ largeP a t)
    {M : ℕ} (hMt : t ≤ M)
    (hcutH : ∀ a l, largeP a l → IsCut (Prof.properPaddedInverse P₂) (a * p) ∧
      IsCut (Prof.properPaddedInverse P₂) (a * p + (l * p + w + 1)))
    (hfree : FreeHeadCuts (Prof.properPaddedInverse P₂) p w M
      (fun i => ∃ a l, largeP a l ∧ a ≤ i ∧ i ≤ a + l))
    -- the low coefficients of the trial's strip form at a defect
    {lT : LambdaField⟦X⟧} (hlT : coeff 0 lT = 1)
    (sT : ∀ k, k < t * p → coeff k (diagU (ω.compose T)) =
      coeff k (diagU (ω.compose R) * gridExpand p lT))
    (hlowT : ∀ m, m < t * p → (∀ a l, largeP a l → ¬ (a * p ≤ m ∧ m ≤ (a + l) * p + w)) →
      LowCoeffs s.toPNat' m (diagU (ω.compose R) * gridExpand p lT)) :
    GriddedBelow p (t * p + 1) (ratioP P₂ (ω.compose T)) ∧
      GriddedBelow p (t * p + 1) (ratioM P₂ (ω.compose T)) := by
  have hp0 : p ≠ 0 := by omega
  have hRC := hω.isConnectedSkew_compose hR
  have hk0 : 0 < S.O₂.r := S.O₂.r_pos
  -- the maximum whole of the mate and its counterpart on the source
  obtain ⟨DY, uY, MY, hDY, hsY, hMYN, hnY, huY⟩ := hocc₂ kY hkY
  obtain ⟨DZ, uZ, MZ, hDZ, hsZ, hMZN, hnZ, huZ⟩ := hocc₁ 0 S.O₁.r_pos
  have hcpY : cellProfile (ω.compose DY) = ⟨_, compProfile (S.O₂.flags.comp kY hkY)⟩ :=
    cellProfile_of_eq_translate (eq_translate_symm huY)
  have hcpZ : cellProfile (ω.compose DZ) = ⟨_, compProfile (S.O₁.flags.comp 0 S.O₁.r_pos)⟩ :=
    cellProfile_of_eq_translate (eq_translate_symm huZ)
  have hsm : Prof.span (cellProfile (ω.compose DY)).2 = s := by
    have := congrArg (fun c : (n : ℕ) × Profile n => Prof.span c.2) hcpY
    exact this.trans (S.span_comp₂ hkY)
  have hss : Prof.span (cellProfile (ω.compose DZ)).2 = s := by
    have := congrArg (fun c : (n : ℕ) × Profile n => Prof.span c.2) hcpZ
    exact this.trans (S.span_comp₁ S.O₁.r_pos)
  have hts' : t * p ≤ s + 1 := by omega
  have h1 : ∃ ε : ℤˣ, (cellProfile (ω.compose DZ)).2.schur = ((ε : ℤ) : Lambda) * f := by
    obtain ⟨ε, he⟩ := compProfile_schur_occ S.O₁ S.O₁.r_pos
    exact ⟨ε, (congrArg (fun c : (n : ℕ) × Profile n => c.2.schur) hcpZ).trans he⟩
  have h2 : ∃ ε : ℤˣ, (cellProfile (ω.compose DY)).2.schur = ((ε : ℤ) : Lambda) * f := by
    obtain ⟨ε, he⟩ := compProfile_schur_occ S.O₂ hkY
    exact ⟨ε, (congrArg (fun c : (n : ℕ) × Profile n => c.2.schur) hcpY).trans he⟩
  -- strip shapes from `lem_strip`
  obtain ⟨lY, lY', -, hlY, hlY', sY, sY', -⟩ :=
    lem_strip hω hper hf2 hDY hR hsY hspR hMYN hRrow
  obtain ⟨lZ, lZ', -, hlZ, hlZ', sZ, sZ', -⟩ :=
    lem_strip hω hper hf2 hDZ hR hsZ hspR hMZN hRrow
  have hG : AgreeBelow (t * p) (pairedG (ω.compose DY)) (pairedG (ω.compose DZ)) :=
    agreeBelow_pairedG_of_schur (f := f) (hsm.trans hss.symm) (by rw [hss]; exact S.hs) h1 h2
      (by omega)
  have hratio : GriddedBelow p (t * p) (pairedG (ω.compose R) * (pairedG (ω.compose R))⁻¹) :=
    gammaRatio_gridded hp0 hRC hRC hlY hlY' hlZ hlZ' (fun k hk => sY k (by omega))
      (fun k hk => sY' k (by omega)) (fun k hk => sZ k (by omega))
      (fun k hk => sZ' k (by omega)) hG
  -- the strict product
  have hprod : GriddedBelow p (t * p) (ratioP P₂ (ω.compose T) * ratioM P₂ (ω.compose T)) := by
    have := strict_product_of_composites (f := f) hf2 (P₁ := P₁) (P₂ := P₂) (n := t * p) S.hM
      (by omega) hω hω hper hper hR hR hAF hT hDY hDZ hspR hspR hspF hspT hsY hsZ hFN hTN hMYN
      hMZN hRrow hRrow hnF hnT hnY hnZ (cellProfile_of_eq_translate (eq_translate_symm hcellsF))
      (hsm.trans hss.symm) (by rw [hss]; exact S.hs) h1 h2 (by omega)
    exact this
  -- the border data at a defect
  obtain ⟨D₀, u₀, M₀, hD₀, hs₀, hM₀N, hn₀, hu₀⟩ := hocc₂ 0 hk0
  obtain ⟨l', hl', hchild⟩ := childTurned_of_composite S hω hper hf2 hk0 hD₀ hR hs₀ hspR hRrow
    hM₀N hn₀ hu₀
  have hends := (stripEndsBelow_of_composite S hω hper hf2 hAF hR hspF hspR hRrow hFN hnF hcellsF
    hocc₁).2
  refine lem_calibration_final'' S.hf S.hfs S.hs S.hd S.O₁ S.O₂ S.hM S.hMne S.hP hp0 hposP hposM
    (ratio_p_const P₂) (ratio_m_const P₂ _) hprod hextp hextm hts hspan hmax hMt hcutH hfree
    (fun m hm hnot => ?_)
  exact borderData_of_strips S.O₁ S.O₂ hp0 (n := t * p) (by omega) hRC hRC rfl hlT hl' sT
    (hlowT m hm hnot) hchild hends (hratio.mono (by omega))

end SkewRestorationClock.Grid
