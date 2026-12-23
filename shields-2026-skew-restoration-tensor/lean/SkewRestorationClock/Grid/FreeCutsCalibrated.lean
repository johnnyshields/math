/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeCutsCalibrated.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Grid.CalibrationNoFree
import SkewRestorationClock.Grid.CoveredFromTrial
import SkewRestorationClock.Grid.TrialBoardTurned
import SkewRestorationClock.Grid.StartCutChart
import SkewRestorationClock.Probes.MixedEnd
import SkewRestorationClock.Grid.ChartMark

/-!
# The cuts of the free heads from the calibration

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, first sentence: "Every free head has both cuts"), with the proof's use of the
preceding comparison: "the contribution from any covering large component" at the cross-band entries
of reach below `p` vanishes.

Given the trial layout and the calibration of `lem_calibration_extension_chart_source_nofree` (both
ratios gridded through `t p`, so through the length of every interval), `freeHeadCuts_of_calibration`
proves `FreeHeadCuts` of the proper board of the mate over the large intervals, for a chart source
and any Schur mate with grid-aligned large components:

* the start cut `i p` of a head not covered in the forward read: by `start_cut_of_chart` when no turned
  interval strictly covers it; otherwise from the `CoveredBlock` of the turned reading on the covering
  interval (`coveredBlock_turned_of_trial`, `CoveredBlock.crossZero`) and `isCut_start_of_turned_zero`;
* the end cut `i p + w + 1`: from the `CoveredBlock` of the forward reading on the interval covering
  the mirror head `M - i` (`isCut_end_of_forward_covered`), or, when no interval covers it, from the
  start cut of the turned board (`isCut_end_of_layouts`).

`calibration_layout_nofree` is `lem_calibration_extension_chart_source_nofree` with the layout exported.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Domino SkewRestorationClock.Compensation
  PowerSeries MvPolynomial

/-- **The end cut of a head from the start cut of the turned board.** -/
theorem isCut_end_of_layouts {m : ℕ} {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (eH : CH ≃ IH)
    (eH' : IH.map Fin.revPerm.toEmbedding ≃ CH.map Fin.revPerm.toEmbedding)
    (heH' : ∀ c d : IH.map Fin.revPerm.toEmbedding, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eH' c : Fin (m + 1)) : ℕ) < ((eH' d : Fin (m + 1)) : ℕ))
    {p w M i j : ℕ} (hp : 0 < p) (hw : w < p) (large large' : ℕ → ℕ → Prop)
    (hlayP : LargeExtremes (projOp m LH jtSeries) large p w)
    (hlayM : LargeExtremes (projOp m (antiT LH) jtSeries) large' p w)
    (hm : m = M * p + w) (hij : i + j = M)
    (hn₁ : ¬ ∃ a l, large' a l ∧ a < j ∧ j ≤ a + l)
    (hn₂ : ¬ ∃ a l, large a l ∧ a < j ∧ j ≤ a + l)
    (hsrc : SourceCrossZero (projOp m LF jtSeries) (projOp m (antiT LF) jtSeries) (j * p) p) :
    IsCut LH (i * p + (w + 1)) := by
  obtain ⟨hF', h0F', hlastF'⟩ := board_antiT hF h0F hlastF
  obtain ⟨hH', h0H', hlastH'⟩ := board_antiT hH h0H hlastH
  have hχ' : coeff m (valueV m (antiT LF) jtSeries) = coeff m (valueV m (antiT LH) jtSeries) := by
    rw [chi_antiT, chi_antiT]; exact hχ
  have hcard : CH.card = IH.card := by
    have := Fintype.card_congr eH
    simpa using this
  obtain ⟨e2, he2⟩ := exists_sorted_pairing (N := m + 1)
    ((CH.map Fin.revPerm.toEmbedding).map Fin.revPerm.toEmbedding)
    ((IH.map Fin.revPerm.toEmbedding).map Fin.revPerm.toEmbedding)
    (by simp [Finset.card_map, hcard])
  have hcut : IsCut (antiT LH) (j * p) := by
    refine isCut_start_of_layouts hF' hH' h0F' h0H' hlastF' hlastH' hχ' eH' heH' e2 he2 hp hw
      large' large hlayM ?_ hn₁ hn₂ ?_
    · rw [antiT_antiT]; exact hlayP
    · intro a b ha hb hr
      rw [antiT_antiT]
      exact ⟨(hsrc a b ha hb hr).2, (hsrc a b ha hb hr).1⟩
  have hd : i * p + (w + 1) ≤ m + 1 := by
    have : i * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
    omega
  have e : m + 1 - (i * p + (w + 1)) = j * p := by
    have : (i + j) * p = i * p + j * p := by ring
    rw [hij] at this
    omega
  have := isCut_antiT_of (antiT LH) hd (by rw [e]; exact hcut)
  rwa [antiT_antiT] at this


variable {n₁ n₂ : ℕ}

/-- **`calibration_nofree` exporting the layout**: the trial layout, the `ChildData` of every child
and the identification of the large components with the children. -/
theorem calibration_layout_nofree {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)}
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
    :
    ∃ t : ℕ, 1 ≤ t ∧ (∃ a, LargeComp P₂ p w a t) ∧ (∀ a l, LargeComp P₂ p w a l → l ≤ t) ∧
      ∃ (r' : ℕ) (a : ℕ → ℕ) (Dk : ℕ → Diagram), TrialLayout r' M a Dk ∧
        (∀ i, i < r' → ChildData P₂ ωK p (Dk i) (a i)) ∧
        (∀ a' l, LargeComp P₂ p w a' l → ∃ i, i < r' ∧ a i = a' ∧ span (Dk i) = l) ∧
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
  have hstart : ∀ i ≤ M, ¬ (∃ a l, LargeComp P₂ p w a l ∧ a ≤ i ∧ i ≤ a + l) →
      ¬ (∃ a l, LargeComp P₂.rotate p w a l ∧ a < i ∧ i ≤ a + l) →
      IsCut (Prof.properPaddedInverse P₂) (i * p) := fun i hi h1 h2 =>
    start_cut_of_chart hS hχ ⟨u, hu⟩ hper hwid hspD hgrid hi
      (fun ⟨a', l', hl', x, y⟩ => h1 ⟨a', l', hl', by omega, y⟩) h2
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
  refine ⟨t, ht1, hmaxA, hmaxl, r', a, Dk, hlay, hchd, hchildren, ?_⟩
  have hc := lem_calibration_of_chart_source_marks_nofree (t := t) S hl hwp hst h1 hωK hω hωKp hωp hp2 hR hTc
    hD' hspR hTs hspD hRrow (by omega) (by omega) htM htM hcellsF hocc₁ hocc₂ S.O₂.r_pos hextp hextm
    hspP₂ hstart hlT (fun k hk => sT k (by omega))
    (fun m hm hnot => by rw [hst]; exact hlow m hm hnot)
  exact ⟨hc.1, hc.2, hextp, hextm⟩



/-- **The cuts of the free heads from the trial and the calibrated ratios.**  `FreeHeadCuts` of the
proper board of a Schur mate of a chart source over the large positive components, from a trial on the
layout of the mate (`hlay`, `hchd`, `hchildren`) whose two ratios are gridded through `t p`, `t` the
greatest coarse span of a large component. -/
theorem freeHeadCuts_of_calibration {r p w M t r' : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    (hgrid : LargeOnGrid P₂ p w) {ωK : MarkedInner} (hωK : ωK.IsLegal) (hperK : ωK.period = p)
    (hwK : ωK.width = w) {a : ℕ → ℕ} {Dk : ℕ → Diagram} (hlay : TrialLayout r' M a Dk)
    (hchd : ∀ i, i < r' → ChildData P₂ ωK p (Dk i) (a i))
    (hchildren : ∀ a' l, LargeComp P₂ p w a' l → ∃ i, i < r' ∧ a i = a' ∧ span (Dk i) = l)
    (hmaxl : ∀ a' l, LargeComp P₂ p w a' l → l ≤ t)
    (hgP : GriddedBelow p (t * p + 1) (ratioP P₂ (ωK.compose (trialOuter r' M a Dk))))
    (hgM : GriddedBelow p (t * p + 1) (ratioM P₂ (ωK.compose (trialOuter r' M a Dk)))) :
    FreeHeadCuts (Prof.properPaddedInverse P₂) p w M
      (fun i => ∃ a l, LargeComp P₂ p w a l ∧ a ≤ i ∧ i ≤ a + l) := by
  classical
  subst hwK
  have hω : χ.ω.IsLegal := hχ.2.2.2
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hspD, hwid] at hspF
  rw [hwid] at hwp
  rw [hspD] at hM2
  have hp0 : 0 < p := by omega
  have hspP₁ : Prof.span P₁ = M * p + ωK.width := (Prof.span_cells (P := P₁)).symm.trans hspF
  have hspP₂ : Prof.span P₂ = M * p + ωK.width :=
    (span_eq_of_schur_eq' P₂ P₁ hS.symm).trans hspP₁
  have hm0 : 0 < Prof.span P₂ := by
    have : 1 * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
    omega
  have hωKp : ωK.period = (p : ℤ) := hperK
  obtain ⟨LF, CF, IF, hF, h0F, hlastF, hχ', hsrc⟩ :=
    source_start_facts hS hχ hch hper hwid hspD (Prof.span P₂) (hspP₁.trans hspP₂.symm) rfl hm0
  obtain ⟨⟨eH, heH⟩, ⟨eH', heH'⟩⟩ := exists_sorted_pairings P₂
  have hH := Prof.isPaddedInverse_properPaddedInverse (P := P₂)
  have h0H := Prof.properPadded_zero_notMem P₂
  have hlastH := Prof.properPadded_last_notMem P₂
  have hlayP : LargeExtremes (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
      (LargeComp P₂ p ωK.width) p ωK.width := by
    intro a₀ b₀ hne hreach
    have hab : (a₀ : ℕ) < b₀ := by omega
    obtain ⟨A, B, hAB, h1, h2⟩ := posComp_of_projOp_ne_zero P₂ a₀ b₀ hab hne
    obtain ⟨a1, l1, rfl, rfl⟩ := hgrid A B hAB (by omega)
    exact ⟨a1, l1, ⟨a1 * p, (a1 + l1) * p + ωK.width, hAB, by omega, rfl, rfl⟩, h1, h2⟩
  have hlayM : LargeExtremes
      (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
      (compLarge P₂.rotate p ωK.width) p ωK.width :=
    largeExtremes_projOp_antiT_of_onGrid P₂ hp0 hspP₂ hgrid
  -- the trial board
  have hA := trialOuter_connected hlay
  have hTs := trialOuter_span hlay
  have hR := rowOuter_connected (M + 1) (by omega)
  have hspR := span_rowOuter (M + 1) (by omega)
  have hRrow : ∀ i, 1 ≤ i → i ≤ M + 1 → wordY (rowOuter (M + 1) (by omega)) i = 0 :=
    fun i hi _ => wordY_rowOuter (M + 1) (by omega) i hi
  obtain ⟨lT, lT', -, hlT, hlT', sT, sT', -⟩ := lem_strip hωK hωKp hp2 hA hR hTs hspR
    (by omega) hRrow
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases hωK
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hωK hph
  lift s0 to ℕ using hs0
  lift t0 to ℕ using ht0
  obtain ⟨s1, t1, hph'⟩ := MarkedInner.IsLegal.exists_hasPhases (MarkedInner.isLegal_rotate hωK)
  obtain ⟨⟨hs1, -, ht1, -⟩, -⟩ := MarkedInner.HasPhases.facts (MarkedInner.isLegal_rotate hωK) hph'
  lift s1 to ℕ using hs1
  lift t1 to ℕ using ht1
  obtain ⟨LT, CT, IT, hT, h0T, hlastT, hUT, hUT', hUe, hUe', hcutT, hselT, -, hRw, hPer, -, hRwT,
    hPerT⟩ := trialBoardTurned_of_mate P₂ hωK hperK hp2 hph hph' hlay hspP₂
      (fun i hi => (hchd i hi).1) hR hspR (by omega) hRrow hlT hlT' sT sT'
  -- the gauge ratios
  have hBT0 : constantCoeff (diagU (ωK.compose (trialOuter r' M a Dk))) = 1 := constantCoeff_diagU _
  have hRrel : unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries =
      ratioP P₂ (ωK.compose (trialOuter r' M a Dk)) * unitU (Prof.span P₂) LT jtSeries := by
    unfold ratioP
    rw [hUe, mul_assoc, PowerSeries.inv_mul_cancel _ (by rw [hBT0]; exact one_ne_zero), mul_one]
  have hRrel' : unitU (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries =
      ratioM P₂ (ωK.compose (trialOuter r' M a Dk)) * unitU (Prof.span P₂) (antiT LT) jtSeries := by
    unfold ratioM
    rw [hUe', mul_assoc, PowerSeries.inv_mul_cancel _ (by rw [← hUe']; exact hUT'), mul_one]
  have hP0 := ratio_p_const P₂ (BT := ωK.compose (trialOuter r' M a Dk))
  have hM0 := ratio_m_const P₂ (ωK.compose (trialOuter r' M a Dk))
  have hgPl : ∀ l, l ≤ t → GriddedBelow p (l * p) (ratioP P₂ (ωK.compose (trialOuter r' M a Dk))) :=
    fun l hl => hgP.mono (by nlinarith [Nat.mul_le_mul_right p hl])
  have hgPi : ∀ l, l ≤ t → GriddedBelow p (l * p)
      (ratioP P₂ (ωK.compose (trialOuter r' M a Dk)))⁻¹ := fun l hl =>
    ((hgP.inv hp0.ne' (by unfold ratioP; rw [hP0]; exact one_ne_zero))).mono (by nlinarith [Nat.mul_le_mul_right p hl])
  have hgMl : ∀ l, l ≤ t → GriddedBelow p (l * p) (ratioM P₂ (ωK.compose (trialOuter r' M a Dk))) :=
    fun l hl => hgM.mono (by nlinarith [Nat.mul_le_mul_right p hl])
  have hgMi : ∀ l, l ≤ t → GriddedBelow p (l * p)
      (ratioM P₂ (ωK.compose (trialOuter r' M a Dk)))⁻¹ := fun l hl =>
    ((hgM.inv hp0.ne' (by unfold ratioM; rw [hM0]; exact one_ne_zero))).mono (by nlinarith [Nat.mul_le_mul_right p hl])
  -- the forward block of an interval, and the turned one
  have fwdBlock : ∀ a0 l, LargeComp P₂ p ωK.width a0 l →
      CoveredBlock (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
        (projOp (Prof.span P₂) LT jtSeries)
        (ratioP P₂ (ωK.compose (trialOuter r' M a Dk)))⁻¹
        (ratioP P₂ (ωK.compose (trialOuter r' M a Dk))) p a0 l ωK.width M := by
    intro a0 l hl
    obtain ⟨i0, hi0, hai, hsp⟩ := hchildren a0 l hl
    have hl' : LargeComp P₂ p ωK.width (a i0) (span (Dk i0)) := by rw [hai, hsp]; exact hl
    have hc := hcutT i0 hi0
    have hlt := hl.lt_M hp0 hspP₂
    have hcb := coveredBlock_of_trial hH hT h0H h0T hlastH hlastT hp0 (by omega) hspP₂
      (by rw [hai, hsp]; omega)
      (hcutH_of_largeComp P₂ p ωK.width _ _ hl').1 (hcutH_of_largeComp P₂ p ωK.width _ _ hl').2
      hc.1 hc.2 (fun hw => hselT i0 hi0 hw) hRrel hP0 (hgPl _ (hmaxl _ _ hl'))
      (hgPi _ (hmaxl _ _ hl')) hRw hPer
    rw [hai, hsp] at hcb
    exact hcb
  have turnBlock : ∀ a' l, LargeComp P₂.rotate p ωK.width a' l →
      ∃ a0, LargeComp P₂ p ωK.width a0 l ∧ a0 + l + a' = M ∧
      CoveredBlock (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
        (projOp (Prof.span P₂) (antiT LT) jtSeries)
        (ratioM P₂ (ωK.compose (trialOuter r' M a Dk)))⁻¹
        (ratioM P₂ (ωK.compose (trialOuter r' M a Dk))) p a' l ωK.width M := by
    intro a' l hl
    obtain ⟨hle, hlf⟩ := largeComp_rotate hspP₂ hl
    obtain ⟨i0, hi0, hai, hsp⟩ := hchildren _ _ hlf
    have hpos := hlf.pos
    have hltM := hlf.lt_M hp0 hspP₂
    have hl' : LargeComp P₂ p ωK.width (a i0) (span (Dk i0)) := by rw [hai, hsp]; exact hlf
    have hc := hcutT i0 hi0
    have hrefl : a i0 + span (Dk i0) + a' = M := by rw [hai, hsp]; omega
    refine ⟨M - a' - l, hlf, by omega, ?_⟩
    have hcb := coveredBlock_turned_of_trial hH hT h0H h0T hlastH hlastT hp0 (by omega) hspP₂ hrefl
      (by rw [hsp]; omega)
      (hcutH_of_largeComp P₂ p ωK.width _ _ hl').1 (hcutH_of_largeComp P₂ p ωK.width _ _ hl').2
      hc.1 hc.2 (fun hw => hselT i0 hi0 hw) hRrel' hM0 (hgMl _ (hmaxl _ _ hl'))
      (hgMi _ (hmaxl _ _ hl')) hRwT hPerT
    rw [hsp] at hcb
    exact hcb
  intro i hi hnc
  have hn₁ : ¬ ∃ a l, LargeComp P₂ p ωK.width a l ∧ a < i ∧ i ≤ a + l :=
    fun ⟨a1, l1, hl1, h1, h2⟩ => hnc ⟨a1, l1, hl1, by omega, h2⟩
  have hsrcStart := hsrc
  -- the reflected head
  have hturnj : ¬ ∃ a1 l1, compLarge P₂.rotate p ωK.width a1 l1 ∧ a1 < M - i ∧ M - i ≤ a1 + l1 := by
    rintro ⟨a1, l1, hc1, h1, h2⟩
    have hlc : LargeComp P₂.rotate p ωK.width a1 l1 := by
      refine ⟨a1 * p, (a1 + l1) * p + ωK.width, hc1, ?_, rfl, rfl⟩
      have : p ≤ l1 * p := Nat.le_mul_of_pos_left p (by omega)
      have e : (a1 + l1) * p = a1 * p + l1 * p := Nat.add_mul _ _ _
      omega
    obtain ⟨hle, hlf⟩ := largeComp_rotate hspP₂ hlc
    exact hnc ⟨M - a1 - l1, l1, hlf, by omega, by omega⟩
  have hmM : Prof.span P₂ = M * p + ωK.width := hspP₂
  refine ⟨?_, ?_⟩
  · -- the start cut
    by_cases hturn : ∃ a' l, LargeComp P₂.rotate p ωK.width a' l ∧ a' < i ∧ i ≤ a' + l
    · obtain ⟨a', l, hl, h1, h2⟩ := hturn
      obtain ⟨a0, hlf, hsum, hC⟩ := turnBlock a' l hl
      refine isCut_start_of_turned_zero hF hH h0F h0H hlastF hlastH hχ' (i * p) p
        (hsmall_start_strict hp0 hwp hlayP hn₁) ?_ (hsrc i hi)
      intro a1 b hab hb hr
      have := hC.crossZero (i := i) (by omega) h2 (k := a1) (j := b) hab hb hr
      rwa [Operators.ext_fin] at this
    · exact start_cut_of_chart hS hχ hch hper hwid hspD hgrid hi hn₁ hturn
  · -- the end cut
    by_cases hcovj : ∃ a0 l, LargeComp P₂ p ωK.width a0 l ∧ a0 ≤ M - i ∧ M - i ≤ a0 + l
    · obtain ⟨a0, l, hl, h1, h2⟩ := hcovj
      exact isCut_end_of_forward_covered hF hH h0F h0H hlastF hlastH hχ' hmM (i := i) (j := M - i)
        (by omega) (hsmall_start_strict hp0 hwp hlayM hturnj) (fwdBlock a0 l hl) h1 h2
        (hsrc (M - i) (by omega))
    · exact isCut_end_of_layouts hF hH h0F h0H hlastF hlastH hχ' eH eH' heH' hp0 hwp
        (LargeComp P₂ p ωK.width) (compLarge P₂.rotate p ωK.width) hlayP hlayM hmM (i := i)
        (j := M - i) (by omega) hturnj
        (fun ⟨a1, l1, hl1, h1, h2⟩ => hcovj ⟨a1, l1, hl1, by omega, h2⟩) (hsrc (M - i) (by omega))


/-- **`lem:private-return`, first claim, for a chart source and any Schur mate**: every head outside
the large intervals has both cuts.  The inputs are `hIH`, `hlarge` and the legal mark `ωK` on `K`; the
trial and the calibration are obtained from `calibration_layout_nofree`. -/
theorem freeHeadCuts_chart_source {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    (hlarge : ∃ A B, IsPosComp (profRows P₂, profCols P₂) A B ∧ p ≤ B - A)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    {ωK : MarkedInner} (hωK : ωK.IsLegal) (hperK : ωK.period = p) (hKspan : span ωK.E = p + w)
    (hKwin : WindowsAgree p ωK.E P₂.cells) :
    FreeHeadCuts (Prof.properPaddedInverse P₂) p w M
      (fun i => ∃ a l, LargeComp P₂ p w a l ∧ a ≤ i ∧ i ≤ a + l) := by
  have hwK : ωK.width = w := by
    have hspE : (span ωK.E : ℤ) = ωK.period + ωK.width := hωK.1.span_eq
    rw [hKspan, hperK] at hspE
    exact_mod_cast (by omega : (ωK.width : ℤ) = w)
  obtain ⟨hgrid, -⟩ := chart_source_children hS hχ hch hper hwid hspD hIH hωK hperK hKspan hKwin
  obtain ⟨t, ht1, hmaxA, hmaxl, r', a, Dk, hlay, hchd, hchildren, hgP, hgM, -, -⟩ :=
    calibration_layout_nofree hS hχ hch hper hwid hspD hlarge hIH hωK hperK hKspan hKwin
  exact freeHeadCuts_of_calibration hS hχ hch hper hwid hspD hgrid hωK hperK hwK hlay hchd
    hchildren hmaxl hgP hgM

/-- **The same for a mate with a noncell large component**: `hIH` is the only hypothesis on the
layout. -/
theorem freeHeadCuts_chart_source_noncell {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    (hnc : ∃ a l, LargeComp P₂ p w a l ∧ 2 ≤ l) :
    FreeHeadCuts (Prof.properPaddedInverse P₂) p w M
      (fun i => ∃ a l, LargeComp P₂ p w a l ∧ a ≤ i ∧ i ≤ a + l) := by
  obtain ⟨ωK, hωK, hperK, hKspan, hKwin⟩ :=
    exists_mark_of_noncell hS hχ hch hper hwid hspD hIH hnc
  obtain ⟨a, l, ⟨A', B', h0', hl', -, -⟩, -⟩ := hnc
  exact freeHeadCuts_chart_source hS hχ hch hper hwid hspD ⟨A', B', h0', hl'⟩ hIH hωK hperK hKspan
    hKwin

end SkewRestorationClock.Grid
