/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionGriddedS.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.CalibrationMarks
import SkewRestorationClock.Grid.ChartKids
import SkewRestorationClock.Grid.ChartChildren
import SkewRestorationClock.Grid.TrialFromKids
import SkewRestorationClock.Grid.TrialLowLayout
import SkewRestorationClock.Domino.ChartLargeHeights
import SkewRestorationClock.Strip.WordsExtensionMate
import SkewRestorationClock.Strip.WordsMarkChild

import SkewRestorationClock.Grid.ExtensionFull
import SkewRestorationClock.Grid.CalibrationFull
import SkewRestorationClock.Grid.FreeActionGridThrough
import SkewRestorationClock.Domino.RotateStrip

/-!
# `lem:free-action`, second sentence: both ratios are gridded through `S`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`): "If `J_t` is covered in at least one read, both ratios are gridded through `S`."

`lem_calibration_chart_source_ext` is `lem_calibration_chart_source` also returning the extension
`ExtendsThrough` of both ratios for the same trial.  `lem_free_action_gridded` combines it with
`gridded_through_S_both_reads` (`Grid/FreeActionGridThrough`).  The free read enters through the
native head (`FreeNative`): the head `t` of the mate has the words of a composite `ω ∘ A` and the
cut (`extendsThrough_free_mate`), which is the conclusion of the first sentence of the lemma for
that read; the turned read is the forward read of the half-turn
(`ratioM_eq_ratioP_rotate`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Domino PowerSeries

theorem lem_calibration_chart_source_ext {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)}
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
        ExtendsThrough p w (LargeComp P₂ p w) (ratioP P₂ (ωK.compose (trialOuter r' M a Dk))) ∧
        ExtendsThrough p w (LargeComp P₂.rotate p w)
          (ratioM P₂ (ωK.compose (trialOuter r' M a Dk))) ∧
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
  refine ⟨t, ht1, hmaxA, hmaxl, r', a, Dk, hlay, hextp, hextm, ?_⟩
  exact lem_calibration_of_chart_source_marks (t := t) S hl hwp hst h1 hωK hω hωKp hωp hp2 hR hTc
    hD' hspR hTs hspD hRrow (by omega) (by omega) htM htM hcellsF hocc₁ hocc₂ S.O₂.r_pos hextp hextm
    hspP₂ hgrid hSmall hlT (fun k hk => sT k (by omega))
    (fun m hm hnot => by rw [hst]; exact hlow m hm hnot)

/-- The turned calibration ratio is the forward ratio of the half-turn. -/
theorem ratioM_eq_ratioP_rotate {n : ℕ} (P : Profile n) {B : Diagram} (hB : IsConnectedSkew B) :
    ratioP P.rotate (rotate B) = ratioM P B := by
  unfold ratioP ratioM
  rw [Domino.unitU_rotate P, diagU_rotate hB]

/-- **The head `t` of the mate is a native free head** for the mark `ω`: its words are those of a
composite `ω ∘ A` over an outer `A` of span `M` whose bits at `t` agree, and the mate is cut at
`t p + w + 1`.  This is the content of the first sentence of `lem:free-action` for a free head
(native positive rows and native action, `eq:flags`). -/
def FreeNative {n : ℕ} (P : Profile n) (ω : MarkedInner) (p M t : ℕ) : Prop :=
  ∃ A : Diagram, IsConnectedSkew A ∧ span A = M ∧ 0 < t ∧ t < M ∧ t * p + ω.width < Prof.span P ∧
    IsCut (Prof.properPaddedInverse P) (t * p + ω.width + 1) ∧ (wordY A t = 1 ↔ wordX A t = 1) ∧
    ∀ j ≤ ω.width, wordX P.cells (t * p + j) = wordX (ω.compose A) (t * p + j) ∧
      wordY P.cells (t * p + j) = wordY (ω.compose A) (t * p + j)

theorem extends_of_freeNative {n : ℕ} {P : Profile n} {ω : MarkedInner} {p M t : ℕ}
    (hω : ω.IsLegal) (hper : ω.period = p) (hf2 : 2 ≤ p) {T : Diagram} (hT : IsConnectedSkew T)
    (hspT : span T = M) (hnat : FreeNative P ω p M t) :
    ExtendsThrough p ω.width (fun a l => a = t ∧ l = 0) (ratioP P (ω.compose T)) := by
  obtain ⟨A, hA, hspA, ht0, htM, hsp, hcut, hbits, hwords⟩ := hnat
  have hR := rowOuter_connected (M + 1) (by omega)
  have hspR := span_rowOuter (M + 1) (by omega)
  have hRrow : ∀ i, 1 ≤ i → i ≤ M + 1 → wordY (rowOuter (M + 1) (by omega)) i = 0 :=
    fun i hi _ => wordY_rowOuter (M + 1) (by omega) i hi
  exact extendsThrough_free_mate hω hper hf2 hR hT hA hspR hspT hspA (by omega) hRrow
    (fun a l => a = t ∧ l = 0)
    (by rintro a l ⟨rfl, rfl⟩; exact ⟨rfl, ht0, htM, hsp, hcut, hbits, hwords⟩)

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 8000000

/-- **`lem:free-action`, second sentence.**  On a chart source and any Schur mate with the data of
`lem:calibration`, let `t` be the greatest large span.  If `J_t` is covered in the forward read and
the turned read has a native free head `t`, or conversely, or `J_t` is covered in both reads, then
both calibration ratios of the trial are gridded through `S = t p + w`. -/
theorem lem_free_action_gridded {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    (hlarge : ∃ A B, IsPosComp (profRows P₂, profCols P₂) A B ∧ p ≤ B - A)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    {ωK : MarkedInner} (hωK : ωK.IsLegal) (hperK : ωK.period = p) (hKspan : span ωK.E = p + w)
    (hKwin : WindowsAgree p ωK.E P₂.cells) (hSmall : NoSmallCrossing P₂ p w) :
    ∃ t : ℕ, 1 ≤ t ∧ (∃ a, LargeComp P₂ p w a t) ∧ (∀ a l, LargeComp P₂ p w a l → l ≤ t) ∧
      ∃ (r' : ℕ) (a : ℕ → ℕ) (Dk : ℕ → Diagram), TrialLayout r' M a Dk ∧
        ((∃ a l, LargeComp P₂ p w a l ∧ 0 < a ∧ a ≤ t ∧ t ≤ a + l) →
          FreeNative P₂.rotate ωK.rotate p M t →
          GriddedBelow p (t * p + w + 1) (ratioP P₂ (ωK.compose (trialOuter r' M a Dk))) ∧
          GriddedBelow p (t * p + w + 1) (ratioM P₂ (ωK.compose (trialOuter r' M a Dk)))) ∧
        ((∃ a l, LargeComp P₂.rotate p w a l ∧ 0 < a ∧ a ≤ t ∧ t ≤ a + l) →
          FreeNative P₂ ωK p M t →
          GriddedBelow p (t * p + w + 1) (ratioP P₂ (ωK.compose (trialOuter r' M a Dk))) ∧
          GriddedBelow p (t * p + w + 1) (ratioM P₂ (ωK.compose (trialOuter r' M a Dk)))) ∧
        ((∃ a l, LargeComp P₂ p w a l ∧ 0 < a ∧ a ≤ t ∧ t ≤ a + l) →
          (∃ a l, LargeComp P₂.rotate p w a l ∧ 0 < a ∧ a ≤ t ∧ t ≤ a + l) →
          GriddedBelow p (t * p + w + 1) (ratioP P₂ (ωK.compose (trialOuter r' M a Dk))) ∧
          GriddedBelow p (t * p + w + 1) (ratioM P₂ (ωK.compose (trialOuter r' M a Dk)))) := by
  obtain ⟨t, ht1, hmA, hmax, r', a, Dk, hlay, hextp, hextm, hgp, hgm⟩ :=
    lem_calibration_chart_source_ext hS hχ hch hper hwid hspD hlarge hIH hωK hperK hKspan hKwin
      hSmall
  have hwK : ωK.width = w := by
    have hspE : (span ωK.E : ℤ) = ωK.period + ωK.width := hωK.1.span_eq
    rw [hKspan, hperK] at hspE
    obtain ⟨-, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩
      (show χ.IsChartOf P₁.cells from hch)
    exact_mod_cast (by omega : (ωK.width : ℤ) = w)
  have hp2 : 2 ≤ p := by
    obtain ⟨-, -, -, hp2, -⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
    exact hp2
  have hT := trialOuter_connected hlay
  have hspT := trialOuter_span hlay
  have hlegR : ωK.rotate.IsLegal := MarkedInner.isLegal_rotate hωK
  have hperR : ωK.rotate.period = p := by
    have := (MarkedInner.period_rotate ωK).trans hperK
    exact_mod_cast this
  refine ⟨t, ht1, hmA, hmax, r', a, Dk, hlay, ?_, ?_, ?_⟩
  · rintro ⟨a1, l1, hl1, ha0, hat, hta⟩ hnat
    have hfr : ExtendsThrough p w (fun a l => a = t ∧ l = 0)
        (ratioM P₂ (ωK.compose (trialOuter r' M a Dk))) := by
      have h := extends_of_freeNative (P := P₂.rotate) hlegR hperR hp2
        (SkewGluing.isConnectedSkew_rotate hT) (by rw [SkewGluing.span_rotate]; exact hspT) hnat
      rw [MarkedInner.rotate_compose hT.2.1 ωK, ratioM_eq_ratioP_rotate P₂
        (hωK.isConnectedSkew_compose hT), MarkedInner.width_rotate, hwK] at h
      exact h
    exact gridded_through_S_both_reads hextp hl1 ha0 hat hta hfr ⟨rfl, rfl⟩ (by omega) hgp hgm
  · rintro ⟨a1, l1, hl1, ha0, hat, hta⟩ hnat
    have hfr : ExtendsThrough p w (fun a l => a = t ∧ l = 0)
        (ratioP P₂ (ωK.compose (trialOuter r' M a Dk))) := by
      have h := extends_of_freeNative (P := P₂) hωK hperK hp2 hT hspT hnat
      rwa [hwK] at h
    obtain ⟨h1, h2⟩ := gridded_through_S_both_reads hextm hl1 ha0 hat hta hfr ⟨rfl, rfl⟩ (by omega)
      hgm hgp
    exact ⟨h2, h1⟩
  · rintro ⟨a1, l1, hl1, ha0, hat, hta⟩ ⟨a2, l2, hl2, ha0', hat', hta'⟩
    exact ⟨Compensation.gridded_through_of_covered hextp hl1 ha0 hat hta hgp,
      Compensation.gridded_through_of_covered hextm hl2 ha0' hat' hta' hgm⟩

end SkewRestorationClock.Grid
