/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/CalibrationFull.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Grid.CalibrationMarks
import SkewRestorationClock.Grid.ChartKids
import SkewRestorationClock.Grid.ChartChildren
import SkewRestorationClock.Grid.TrialFromKids
import SkewRestorationClock.Grid.TrialLowLayout
import SkewRestorationClock.Domino.ChartLargeHeights
import SkewRestorationClock.Strip.WordsExtensionMate
import SkewRestorationClock.Strip.WordsMarkChild

/-!
# `lem:calibration` for a chart source and any Schur mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:calibration`): "Both individual ratios are gridded through `t p`", `S = t p + w` the greatest
large span.

The source is `F = ωE ∘ D` for a proper legal chart `χ` of pitch `p`, width `w`, outer of span `M`.
`H` is any mate (equal skew Schur function) with a large component.  The trial `T_K` is the layout
of the large positive components of the mate on their actual coarse children
(`exists_trial_layout`), a composite over a legal mark `ωK` on `K`.

`lem_calibration_chart_source` derives, from `lem:windows` and the induction hypothesis of the paper
`hIH` for the noncell components:

* the grid alignment of every large component (`Domino.largeOnGrid_of_chart`);
* a `Setting` of the prime of a component of greatest span, with the first clause of `lem:windows`
  (`setting_of_component_of_chart`, `opensOnGridClosesAtPhase`);
* every large component as a child of the trial over `ωK` (`childSetting_of_windows`), and every
  occurrence of the maximum prime as a composite over `ωK` (`hocc_of_windows`);
* `ExtendsThrough` of both ratios (`Strip.lem_extension_of_layout`, `lem:extension`);
* the strip shapes, `eq:strict-product` and the border data (`lem_calibration_of_composites_marks`);
* the low coefficients of the trial's strip form at a defect (`lem_strip_trial_low`).

The inputs that remain: the legal mark `ωK` on a diagram of span `p + w` with the windows of `H`
(the paper's: "all large components of the mate have a common legally marked inner `K`", from the
chart of a noncell component or `prop:admission`), and `NoSmallCrossing` (no small positive
component of the mate crosses the two grid cuts of a head, the content of "free heads have their
two actual cuts").

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Domino PowerSeries

/-- **No positive component of span below `p` crosses the two cuts of a head.**  Together with the
grid alignment of the large components this is "free heads have their two actual cuts"
(`freeHeadCuts_of_posComp`). -/
def NoSmallCrossing {n : ℕ} (P : Profile n) (p w : ℕ) : Prop :=
  ∀ A B, IsPosComp (profRows P, profCols P) A B → B - A < p → ∀ i,
    ¬ (A < i * p ∧ i * p ≤ B) ∧ ¬ (A < i * p + w + 1 ∧ i * p + w + 1 ≤ B)

/-- **`lem:calibration` for a chart source and any Schur mate.**  Both individual ratios of the
trial on the layout of the large components are gridded through `t p`, where `t p + w` is the
greatest large span. -/
theorem lem_calibration_chart_source {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)}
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
        GriddedBelow p (t * p + 1) (ratioM P₂ (ωK.compose (trialOuter r' M a Dk))) := by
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
  exact lem_calibration_of_chart_source_marks (t := t) S hl hwp hst h1 hωK hω hωKp hωp hp2 hR hTc
    hD' hspR hTs hspD hRrow (by omega) (by omega) htM htM hcellsF hocc₁ hocc₂ S.O₂.r_pos hextp hextm
    hspP₂ hgrid hSmall hlT (fun k hk => sT k (by omega))
    (fun m hm hnot => by rw [hst]; exact hlow m hm hnot)

end SkewRestorationClock.Grid
