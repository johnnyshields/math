/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/CalibrationMarks.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Grid.FreeStartCut
import SkewRestorationClock.Grid.CalibrationComposites
import SkewRestorationClock.Grid.StrictComposites

/-!
# `lem:calibration` with the source over `E` and the trial over `K`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:calibration`).  The source is a composite over the mark `ωE` (inner `E`), while the trial
`T_K` and the large components of the mate are composites over a legal mark `ωK` (inner `K`); the
two inners have the same skew Schur function but need not be translates of one another.
`Γ_K / Γ_E` is gridded below `t p` by `gammaRatio_gridded` from the equal intrinsic paired products
of a maximum whole and its counterpart on the source (`eq:strict-product`).

`lem_calibration_of_composites_marks` is `lem_calibration_of_composites` with the two marks
separate; `lem_calibration_of_chart_source_marks` adds the layout inputs derived from the positive
components of the mate and the first clause of `lem:windows` (`LargeComp`, `hmax_of_clause`,
`freeHeadCuts_of_posComp`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip PowerSeries

variable {n₁ n₂ : ℕ} {p w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}

/-- **`lem:calibration` for a source over `ωE` and a mate and trial over `ωK`.** -/
theorem lem_calibration_of_composites_marks {t : ℕ} (S : Setting p w s f P₁ P₂)
    {ωK ωE : MarkedInner} (hωK : ωK.IsLegal) (hωE : ωE.IsLegal) (hperK : ωK.period = p)
    (hperE : ωE.period = p) (hf2 : 2 ≤ p) {R T AF : Diagram} {N MT MF : ℕ}
    {vF : ℤ × ℤ} (hR : IsConnectedSkew R) (hT : IsConnectedSkew T) (hAF : IsConnectedSkew AF)
    (hspR : span R = N) (hspT : span T = MT) (hspF : span AF = MF)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hTN : MT < N) (hFN : MF < N)
    (hnT : t * p ≤ MT * p) (hnF : t * p ≤ MF * p)
    (hcellsF : P₁.cells = translate vF (ωE.compose AF))
    (hocc₁ : ∀ k (hk : k < S.O₁.r), ∃ (D : Diagram) (u : ℤ × ℤ) (MD : ℕ), IsConnectedSkew D ∧
      span D = MD ∧ MD < N ∧ t * p ≤ MD * p ∧
      (compProfile (S.O₁.flags.comp k hk)).cells = translate u (ωE.compose D))
    (hocc₂ : ∀ k (hk : k < S.O₂.r), ∃ (D : Diagram) (u : ℤ × ℤ) (MD : ℕ), IsConnectedSkew D ∧
      span D = MD ∧ MD < N ∧ t * p ≤ MD * p ∧
      (compProfile (S.O₂.flags.comp k hk)).cells = translate u (ωK.compose D))
    {kY : ℕ} (hkY : kY < S.O₂.r)
    {largeP largeM : ℕ → ℕ → Prop} (hposP : ∀ a l, largeP a l → 0 < a)
    (hposM : ∀ a l, largeM a l → 0 < a)
    (hextp : ExtendsThrough p w largeP (ratioP P₂ (ωK.compose T)))
    (hextm : ExtendsThrough p w largeM (ratioM P₂ (ωK.compose T)))
    (hts : t * p ≤ s) (hspan : s ≤ Prof.span P₂) (hmax : ∃ a, a * p = S.O₂.a 1 ∧ largeP a t)
    {M : ℕ} (hMt : t ≤ M)
    (hcutH : ∀ a l, largeP a l → IsCut (Prof.properPaddedInverse P₂) (a * p) ∧
      IsCut (Prof.properPaddedInverse P₂) (a * p + (l * p + w + 1)))
    (hfree : FreeHeadCuts (Prof.properPaddedInverse P₂) p w M
      (fun i => ∃ a l, largeP a l ∧ a ≤ i ∧ i ≤ a + l))
    {lT : LambdaField⟦X⟧} (hlT : coeff 0 lT = 1)
    (sT : ∀ k, k < t * p → coeff k (diagU (ωK.compose T)) =
      coeff k (diagU (ωK.compose R) * gridExpand p lT))
    (hlowT : ∀ m, m < t * p → (∀ a l, largeP a l → ¬ (a * p ≤ m ∧ m ≤ (a + l) * p + w)) →
      LowCoeffs s.toPNat' m (diagU (ωK.compose R) * gridExpand p lT)) :
    GriddedBelow p (t * p + 1) (ratioP P₂ (ωK.compose T)) ∧
      GriddedBelow p (t * p + 1) (ratioM P₂ (ωK.compose T)) := by
  have hp0 : p ≠ 0 := by omega
  have hRCK := hωK.isConnectedSkew_compose hR
  have hRCE := hωE.isConnectedSkew_compose hR
  have hk0 : 0 < S.O₂.r := S.O₂.r_pos
  obtain ⟨DY, uY, MY, hDY, hsY, hMYN, hnY, huY⟩ := hocc₂ kY hkY
  obtain ⟨DZ, uZ, MZ, hDZ, hsZ, hMZN, hnZ, huZ⟩ := hocc₁ 0 S.O₁.r_pos
  have hcpY : cellProfile (ωK.compose DY) = ⟨_, compProfile (S.O₂.flags.comp kY hkY)⟩ :=
    cellProfile_of_eq_translate (eq_translate_symm huY)
  have hcpZ : cellProfile (ωE.compose DZ) = ⟨_, compProfile (S.O₁.flags.comp 0 S.O₁.r_pos)⟩ :=
    cellProfile_of_eq_translate (eq_translate_symm huZ)
  have hsm : Prof.span (cellProfile (ωK.compose DY)).2 = s := by
    have := congrArg (fun c : (n : ℕ) × Profile n => Prof.span c.2) hcpY
    exact this.trans (S.span_comp₂ hkY)
  have hss : Prof.span (cellProfile (ωE.compose DZ)).2 = s := by
    have := congrArg (fun c : (n : ℕ) × Profile n => Prof.span c.2) hcpZ
    exact this.trans (S.span_comp₁ S.O₁.r_pos)
  have hts' : t * p ≤ s + 1 := by omega
  have h1 : ∃ ε : ℤˣ, (cellProfile (ωE.compose DZ)).2.schur = ((ε : ℤ) : Lambda) * f := by
    obtain ⟨ε, he⟩ := compProfile_schur_occ S.O₁ S.O₁.r_pos
    exact ⟨ε, (congrArg (fun c : (n : ℕ) × Profile n => c.2.schur) hcpZ).trans he⟩
  have h2 : ∃ ε : ℤˣ, (cellProfile (ωK.compose DY)).2.schur = ((ε : ℤ) : Lambda) * f := by
    obtain ⟨ε, he⟩ := compProfile_schur_occ S.O₂ hkY
    exact ⟨ε, (congrArg (fun c : (n : ℕ) × Profile n => c.2.schur) hcpY).trans he⟩
  obtain ⟨lY, lY', -, hlY, hlY', sY, sY', -⟩ :=
    lem_strip hωK hperK hf2 hDY hR hsY hspR hMYN hRrow
  obtain ⟨lZ, lZ', -, hlZ, hlZ', sZ, sZ', -⟩ :=
    lem_strip hωE hperE hf2 hDZ hR hsZ hspR hMZN hRrow
  have hG : AgreeBelow (t * p) (pairedG (ωK.compose DY)) (pairedG (ωE.compose DZ)) :=
    agreeBelow_pairedG_of_schur (f := f) (hsm.trans hss.symm) (by rw [hss]; exact S.hs) h1 h2
      (by omega)
  have hratio : GriddedBelow p (t * p)
      (pairedG (ωE.compose R) * (pairedG (ωK.compose R))⁻¹) :=
    gammaRatio_gridded hp0 hRCE hRCK hlY hlY' hlZ hlZ' (fun k hk => sY k (by omega))
      (fun k hk => sY' k (by omega)) (fun k hk => sZ k (by omega))
      (fun k hk => sZ' k (by omega)) hG
  have hprod : GriddedBelow p (t * p) (ratioP P₂ (ωK.compose T) * ratioM P₂ (ωK.compose T)) := by
    have := strict_product_of_composites (f := f) hf2 (P₁ := P₁) (P₂ := P₂) (n := t * p) S.hM
      (by omega) hωK hωE hperK hperE hR hR hAF hT hDY hDZ hspR hspR hspF hspT hsY hsZ hFN hTN
      hMYN hMZN hRrow hRrow hnF hnT hnY hnZ
      (cellProfile_of_eq_translate (eq_translate_symm hcellsF))
      (hsm.trans hss.symm) (by rw [hss]; exact S.hs) h1 h2 (by omega)
    exact this
  obtain ⟨D₀, u₀, M₀, hD₀, hs₀, hM₀N, hn₀, hu₀⟩ := hocc₂ 0 hk0
  obtain ⟨l', hl', hchild⟩ := childTurned_of_composite S hωK hperK hf2 hk0 hD₀ hR hs₀ hspR hRrow
    hM₀N hn₀ hu₀
  have hends := (stripEndsBelow_of_composite S hωE hperE hf2 hAF hR hspF hspR hRrow hFN hnF
    hcellsF hocc₁).2
  refine lem_calibration_final'' S.hf S.hfs S.hs S.hd S.O₁ S.O₂ S.hM S.hMne S.hP hp0 hposP hposM
    (ratio_p_const P₂) (ratio_m_const P₂ _) hprod hextp hextm hts hspan hmax hMt hcutH hfree
    (fun m hm hnot => ?_)
  exact borderData_of_strips S.O₁ S.O₂ hp0 (n := t * p) (by omega) hRCK hRCE rfl hlT hl' sT
    (hlowT m hm hnot) hchild hends (hratio.mono (by omega))

/-- **`lem:calibration` for a chart source over `ωE` and the trial over `ωK`, with the layout
derived from the positive components of the mate.**  The mate is not assumed to be a composite.
The layout inputs are `hextp`, `hextm` (`ExtendsThrough` over the large positive components), the
grid alignment `hgrid` and the size bound `hSmall` (together the cuts at the free heads), and
`hlowT`. -/
theorem lem_calibration_of_chart_source_marks {t : ℕ} (S : Setting p w s f P₁ P₂)
    (hps : p ≤ s) (hwp : w < p) (hst : s = t * p + w)
    (h1 : OpensOnGridClosesAtPhase p w P₂.cells (S.placedCell 1))
    {ωK ωE : MarkedInner} (hωK : ωK.IsLegal) (hωE : ωE.IsLegal) (hperK : ωK.period = p)
    (hperE : ωE.period = p) (hf2 : 2 ≤ p) {R T AF : Diagram} {N MT MF : ℕ}
    {vF : ℤ × ℤ} (hR : IsConnectedSkew R) (hT : IsConnectedSkew T) (hAF : IsConnectedSkew AF)
    (hspR : span R = N) (hspT : span T = MT) (hspF : span AF = MF)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hTN : MT < N) (hFN : MF < N)
    (hnT : t * p ≤ MT * p) (hnF : t * p ≤ MF * p)
    (hcellsF : P₁.cells = translate vF (ωE.compose AF))
    (hocc₁ : ∀ k (hk : k < S.O₁.r), ∃ (D : Diagram) (u : ℤ × ℤ) (MD : ℕ), IsConnectedSkew D ∧
      span D = MD ∧ MD < N ∧ t * p ≤ MD * p ∧
      (compProfile (S.O₁.flags.comp k hk)).cells = translate u (ωE.compose D))
    (hocc₂ : ∀ k (hk : k < S.O₂.r), ∃ (D : Diagram) (u : ℤ × ℤ) (MD : ℕ), IsConnectedSkew D ∧
      span D = MD ∧ MD < N ∧ t * p ≤ MD * p ∧
      (compProfile (S.O₂.flags.comp k hk)).cells = translate u (ωK.compose D))
    {kY : ℕ} (hkY : kY < S.O₂.r)
    (hextp : ExtendsThrough p w (LargeComp P₂ p w) (ratioP P₂ (ωK.compose T)))
    (hextm : ExtendsThrough p w (LargeComp P₂.rotate p w) (ratioM P₂ (ωK.compose T)))
    {M : ℕ} (hM : Prof.span P₂ = M * p + w)
    (hgrid : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A →
      ∃ a l, A = a * p ∧ B = (a + l) * p + w)
    (hSmall : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → B - A < p → ∀ i,
      ¬ (A < i * p ∧ i * p ≤ B) ∧ ¬ (A < i * p + w + 1 ∧ i * p + w + 1 ≤ B))
    {lT : LambdaField⟦X⟧} (hlT : coeff 0 lT = 1)
    (sT : ∀ k, k < t * p → coeff k (diagU (ωK.compose T)) =
      coeff k (diagU (ωK.compose R) * gridExpand p lT))
    (hlowT : ∀ m, m < t * p → (∀ a l, LargeComp P₂ p w a l → ¬ (a * p ≤ m ∧ m ≤ (a + l) * p + w)) →
      LowCoeffs s.toPNat' m (diagU (ωK.compose R) * gridExpand p lT)) :
    GriddedBelow p (t * p + 1) (ratioP P₂ (ωK.compose T)) ∧
      GriddedBelow p (t * p + 1) (ratioM P₂ (ωK.compose T)) := by
  have hp0 : 0 < p := by omega
  obtain ⟨a₁, ha₁, hl₁⟩ := hmax_of_clause S hps hwp hst h1
  have hts : t * p ≤ s := by omega
  have hspan := s_le_span S
  have hMt : t ≤ M := by
    have : t * p ≤ M * p := by omega
    exact Nat.le_of_mul_le_mul_right this hp0
  exact lem_calibration_of_composites_marks S hωK hωE hperK hperE hf2 hR hT hAF hspR hspT hspF
    hRrow hTN hFN hnT hnF hcellsF hocc₁ hocc₂ hkY (largeP := LargeComp P₂ p w)
    (largeM := LargeComp P₂.rotate p w) (fun a l h => h.pos) (fun a l h => h.pos) hextp hextm
    hts hspan ⟨a₁, ha₁, hl₁⟩ hMt (hcutH_of_largeComp P₂ p w)
    (freeHeadCuts_of_posComp P₂ hp0 hwp hM hgrid hSmall) hlT sT hlowT

end SkewRestorationClock.Grid
