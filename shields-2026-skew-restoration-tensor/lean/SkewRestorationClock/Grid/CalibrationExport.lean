/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/CalibrationExport.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Grid.CalibrationFull
import SkewRestorationClock.Grid.FreeCutsSmall

/-!
# `lem:calibration` and `lem:extension` for the same trial

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:extension`, `lem:calibration`), and the use of both in `lem:free-action`: "If `J_t` is covered,
`lem:extension`, `lem:calibration` give grid support through `S` in that reading."

`lem_calibration_extension_chart_source` is `lem_calibration_chart_source` with the conclusion
extended by `ExtendsThrough p w (LargeComp ..)` for both reads of the same trial layout and the same
ratios that it grids through `t p`, so `Compensation.gridded_through_of_covered` applies to each
ratio.  `lem_calibration_extension_chart_source_of_cuts` takes the free-head cuts in place of
`NoSmallCrossing`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Domino PowerSeries

/-- **`lem:calibration` and `lem:extension` for one trial.**  The trial on the layout of the large
components has both ratios gridded through `t p` and `ExtendsThrough` over the large components in
the same read, so `Compensation.gridded_through_of_covered` applies to each ratio. -/
theorem lem_calibration_extension_chart_source {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    (hlarge : ∃ A B, IsPosComp (profRows P₂, profCols P₂) A B ∧ p ≤ B - A)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    {ωK : MarkedInner} (hωK : ωK.IsLegal) (hperK : ωK.period = p) (hKspan : span ωK.E = p + w)
    (hKwin : WindowsAgree p ωK.E P₂.cells)
    (hSmall : NoSmallCrossing P₂ p w) :
    ∃ t : ℕ, 1 ≤ t ∧ (∃ a, LargeComp P₂ p w a t) ∧ (∀ a l, LargeComp P₂ p w a l → l ≤ t) ∧
      ∃ (r' : ℕ) (a : ℕ → ℕ) (Dk : ℕ → Diagram), TrialLayout r' M a Dk ∧
        GriddedBelow p (t * p + 1) (ratioP P₂ (ωK.compose (trialOuter r' M a Dk))) ∧
        GriddedBelow p (t * p + 1) (ratioM P₂ (ωK.compose (trialOuter r' M a Dk))) ∧
        ExtendsThrough p w (LargeComp P₂ p w) (ratioP P₂ (ωK.compose (trialOuter r' M a Dk))) ∧
        ExtendsThrough p w (LargeComp P₂.rotate p w)
          (ratioM P₂ (ωK.compose (trialOuter r' M a Dk))) := by
  classical
  have hω : χ.ω.IsLegal := hχ.2.2.2
  have hωp : χ.ω.period = (p : ℤ) := by rw [← hper]; rfl
  have hD' : IsConnectedSkew χ.D := hχ.1
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hspD, hwid] at hspF
  rw [hwid] at hwp
  rw [hspD] at hM2
  have hp0 : 0 < p := by omega
  have hspP₁ : Prof.span P₁ = M * p + w := by
    have h := Prof.span_cells (P := P₁)
    exact h.symm.trans hspF
  have hspP₂ : Prof.span P₂ = M * p + w :=
    (span_eq_of_schur_eq' P₂ P₁ hS.symm).trans hspP₁
  have hwK : ωK.width = w := by
    have hspE : (span ωK.E : ℤ) = ωK.period + ωK.width := hωK.1.span_eq
    rw [hKspan, hperK] at hspE
    exact_mod_cast (by omega : (ωK.width : ℤ) = w)
  have hωKp : ωK.period = (p : ℤ) := hperK
  obtain ⟨u, hu⟩ := hch
  have hcellsF : P₁.cells = translate u (χ.ω.compose χ.D) := hu
  have hxi : P₁.xi 0 = P₂.xi 0 := by
    have h1 := span_eq_of_cellSchur_eq P₁.isConnectedSkew_cells P₂.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
    rw [Prof.span_cells (P := P₁), Prof.span_cells (P := P₂)] at h1
    have a1 := P₁.xi_pos 0
    have a2 := P₂.xi_pos 0
    have : (P₁.xi 0).toNat = (P₂.xi 0).toNat := h1
    omega
  have hP := Cell.properDet_eq_of_schur_eq hS hxi
  obtain ⟨hgrid, hcharts⟩ := chart_source_children hS hχ ⟨u, hu⟩ hper hwid hspD hIH hωK hperK
    hKspan hKwin
  -- a large positive component of greatest span
  obtain ⟨A₀, B₀, h00, hl0⟩ := hlarge
  let Q : ℕ → Prop := fun n => ∃ A B, IsPosComp (profRows P₂, profCols P₂) A B ∧ p ≤ B - A ∧
    B - A = n
  have hbound : ∀ n, Q n → n ≤ Prof.span P₂ := by
    rintro n ⟨A, B, hc, -, rfl⟩
    have := rows_lt_span P₂ (posComp_b hc).1
    omega
  have hQ0 : Q (Nat.findGreatest Q (Prof.span P₂)) :=
    Nat.findGreatest_spec (P := Q) (hbound _ ⟨A₀, B₀, h00, hl0, rfl⟩) ⟨A₀, B₀, h00, hl0, rfl⟩
  have hQmax : ∀ n, Q n → n ≤ Nat.findGreatest Q (Prof.span P₂) :=
    fun n hn => Nat.le_findGreatest (hbound n hn) hn
  obtain ⟨A, B, h0, hl, hn⟩ := hQ0
  obtain ⟨S, ⟨i0, hi0, hAi0⟩, -⟩ := setting_of_component_of_chart ⟨hχ, hper⟩ hu hwid hS hP h0 hl
  obtain ⟨t, hst⟩ := exists_t_of_setting S hl hwp
  have ht1 : 1 ≤ t := by
    by_contra h
    have : t = 0 := by omega
    subst this
    omega
  have hsle : B - A ≤ Prof.span P₂ := s_le_span S
  have htM : t * p ≤ M * p := by omega
  have htM' : t ≤ M := Nat.le_of_mul_le_mul_right htM hp0
  have h1 : OpensOnGridClosesAtPhase p w P₂.cells (S.placedCell 1) :=
    S.opensOnGridClosesAtPhase S.matchingC (by omega) 1 S.O₂.r_pos
  have hwin : ∀ k ≤ S.O₂.r, WindowsAgree p (S.cellOf k) P₂.cells :=
    windows_of_chart S hχ ⟨u, hu⟩ hper hwid hp2 hM2 hwp hl hspF
      ht1 (by rw [hwid]; exact hst)
  -- the maximum
  have hmaxl : ∀ a l, LargeComp P₂ p w a l → l ≤ t := by
    rintro a l ⟨A', B', hc', hl', hA', hB'⟩
    have := hQmax (B' - A') ⟨A', B', hc', hl', rfl⟩
    have h2 : B' - A' = l * p + w := by rw [hB', hA']; ring_nf; omega
    have : l * p ≤ t * p := by omega
    exact Nat.le_of_mul_le_mul_right this hp0
  have hmaxA : ∃ a, LargeComp P₂ p w a t := by
    obtain ⟨a, l', hA, hB⟩ := hgrid A B h0 hl
    refine ⟨a, A, B, h0, hl, hA, ?_⟩
    have h2 : (a + l') * p = a * p + l' * p := by ring
    have : l' * p = t * p := by omega
    have := Nat.eq_of_mul_eq_mul_right hp0 this
    rw [hB, this]
  -- the components as composites over the mark of `K`
  have hocc₂ := hocc_of_windows S hωK hperK hwp hKspan hKwin hwin (hIH A B h0 hl S)
    (t := t) (N := M + 1) ht1 hst (by omega)
  have hkids := hkids_of_charts (P₂ := P₂) (w := w) hωK hperK hcharts
  obtain ⟨r', a, Dk, hlay, hchd, hchildren⟩ :=
    exists_trial_layout P₂ (ω := ωK) hp0 (by omega) hspP₂ hkids
  have hTc := trialOuter_connected hlay
  have hTs := trialOuter_span hlay
  have hR := rowOuter_connected (M + 1) (by omega)
  have hspR := span_rowOuter (M + 1) (by omega)
  have hRrow : ∀ i, 1 ≤ i → i ≤ M + 1 → wordY (rowOuter (M + 1) (by omega)) i = 0 :=
    fun i hi _ => wordY_rowOuter (M + 1) (by omega) i hi
  have hspP₂K : Prof.span P₂ = M * p + ωK.width := by rw [hwK]; exact hspP₂
  obtain ⟨hextp, hextm⟩ := lem_extension_of_layout (P₂ := P₂) hωK hωKp hp2 hR hlay hspR
    (by omega) hRrow hspP₂K hchd (by rw [hwK]; exact hchildren)
  rw [hwK] at hextp hextm
  obtain ⟨lT, hlT, sT, hlow⟩ := lem_strip_trial_low (P₂ := P₂) (t := t) hωK hωKp hp2 hwK hlay
    hchd hR hspR (by omega) hRrow htM'
  -- the source as a composite over `ωE`
  obtain ⟨s', t', hph⟩ := MarkedInner.IsLegal.exists_hasPhases hω
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
  lift s' to ℕ using hs0
  lift t' to ℕ using ht0
  have hLH : LargeHeights (χ.ω.compose χ.D) p χ.ω.width (Prof.span P₁) := by
    have hh := largeHeights_compose hω hωp hp2 hph hD'
    have hs2 : span (χ.ω.compose χ.D) = Prof.span P₁ := by
      rw [span_compose_nat hω hωp hD', hspD, hwid, hspP₁]
    rwa [hs2] at hh
  have hocc₁ : ∀ k (hk : k < S.O₁.r), ∃ (D : Diagram) (u : ℤ × ℤ) (MD : ℕ), IsConnectedSkew D ∧
      span D = MD ∧ MD < M + 1 ∧ t * p ≤ MD * p ∧
      (compProfile (S.O₁.flags.comp k hk)).cells = translate u (χ.ω.compose D) := by
    intro k hk
    obtain ⟨D, hD, hsD, u', hu'⟩ := exists_composite_occ P₁ S.O₁ hω hωp hp2 hD' hcellsF hLH
      (t := t) ht1 (by rw [hwid]; exact hst) hk
    exact ⟨D, u', t, hD, hsD, by omega, le_rfl, hu'⟩
  refine ⟨t, ht1, hmaxA, hmaxl, r', a, Dk, hlay, ?_⟩
  have hc := lem_calibration_of_chart_source_marks (t := t) S hl hwp hst h1 hωK hω hωKp hωp hp2 hR hTc
    hD' hspR hTs hspD hRrow (by omega) (by omega) htM htM hcellsF hocc₁ hocc₂ S.O₂.r_pos hextp hextm
    hspP₂ hgrid hSmall hlT (fun k hk => sT k (by omega))
    (fun m hm hnot => by rw [hst]; exact hlow m hm hnot)
  exact ⟨hc.1, hc.2, hextp, hextm⟩

/-- The same with the cuts of the free heads in place of the size bound. -/
theorem lem_calibration_extension_chart_source_of_cuts {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    (hlarge : ∃ A B, IsPosComp (profRows P₂, profCols P₂) A B ∧ p ≤ B - A)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    {ωK : MarkedInner} (hωK : ωK.IsLegal) (hperK : ωK.period = p) (hKspan : span ωK.E = p + w)
    (hKwin : WindowsAgree p ωK.E P₂.cells)
    (hfree : FreeHeadCuts (Prof.properPaddedInverse P₂) p w M
      (fun i => ∃ a l, LargeComp P₂ p w a l ∧ a ≤ i ∧ i ≤ a + l)) :
    ∃ t : ℕ, 1 ≤ t ∧ (∃ a, LargeComp P₂ p w a t) ∧ (∀ a l, LargeComp P₂ p w a l → l ≤ t) ∧
      ∃ (r' : ℕ) (a : ℕ → ℕ) (Dk : ℕ → Diagram), TrialLayout r' M a Dk ∧
        GriddedBelow p (t * p + 1) (ratioP P₂ (ωK.compose (trialOuter r' M a Dk))) ∧
        GriddedBelow p (t * p + 1) (ratioM P₂ (ωK.compose (trialOuter r' M a Dk))) ∧
        ExtendsThrough p w (LargeComp P₂ p w) (ratioP P₂ (ωK.compose (trialOuter r' M a Dk))) ∧
        ExtendsThrough p w (LargeComp P₂.rotate p w)
          (ratioM P₂ (ωK.compose (trialOuter r' M a Dk))) := by
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hspD, hwid] at hspF
  rw [hwid] at hwp
  have hspP₁ : Prof.span P₁ = M * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF
  have hspP₂ : Prof.span P₂ = M * p + w :=
    (span_eq_of_schur_eq' P₂ P₁ hS.symm).trans hspP₁
  exact lem_calibration_extension_chart_source hS hχ hch hper hwid hspD hlarge hIH hωK hperK
    hKspan hKwin (noSmallCrossing_of_freeHeadCuts hwp hspP₂ hfree)

end SkewRestorationClock.Grid
