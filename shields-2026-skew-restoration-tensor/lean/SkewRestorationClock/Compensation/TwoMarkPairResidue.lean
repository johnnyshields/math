/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/TwoMarkPairResidue.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.TwoMarkPairCaps
import SkewRestorationClock.Grid.CoveredTurnedFinalK

/-!
# Two-mark `lem:native-pair` assembly: `NativePairResidueIndK` and `FreeHeadDevFreeK`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:native-pair`) under the true two-mark interface: the mate `H` has its own legal mark
`ωK` (`ωK.IsLegal`, `ωK.period = p`, `ωK.width = w`, `WindowsAgree p ωK.E H`), rather than
forcing `WindowsAgree p χ.ω.E H`.

* `TwoSpanningProdK`: two-mark `TwoSpanningProd`, proved unconditionally as `twoSpanningProdK`.
* `CoveredOppositeDevAllIndK`, `CoveredOppositeDevIndK`: two-mark covered-opposite clauses with
  the `thm:pitch` induction hypothesis, derived from `Grid.CoveredTurnedDevIndK`
  (`coveredOppositeDevAllIndK_of_turned`).
* `NativePairPlainIndK`, `NativePairTurnedIndK`, `NativePairResidueIndK`: two-mark plain, turned,
  and combined residue statements, proved from `Grid.CoveredTurnedDevIndK`
  (`nativePairResidueIndK_of_coveredTurnedK`).
* `FreeZeroCornerDevIndK`, `FreeHeadDevFreeK`: two-mark zero-corner and full free-head deviation
  statements, with `freeHeadDevFreeK_of_inputs : CoveredTurnedDevIndK → FreeZeroCornerDevIndK →
  FreeHeadDevFreeK`.

Sorry-free.
-/

open scoped Matrix BigOperators

namespace SkewRestorationClock.Compensation

open Polynomial PowerSeries SkewRestorationClock.Operators SkewAreaInduction
  SkewRestorationClock.Ribbon SkewGluing SkewRestorationClock.Words SkewRestorationClock.Probes
  SkewRestorationClock.Windows SkewRestorationClock.Grid SkewRestorationClock.Strip

/-- **Two-mark `TwoSpanningProd`** at a doubly free head of a mate of a chart source (`k = 2`). -/
def TwoSpanningProdK : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    ∀ (ωK : MarkedInner), ωK.IsLegal → ωK.period = p → WindowsAgree p ωK.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w → ωK.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) →
      IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p) →
      IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p + (w + 1)) →
      blk (Prof.properPaddedInverse PH) (j * p) (j * p) (w + 1) 0 (Fin.last w) ≠ 0 →
      blk (antiT (Prof.properPaddedInverse PH)) (j * p) (j * p) (w + 1) 0
        (Fin.last w) ≠ 0 →
      ProdCondition PH (j * p) w

/-- **`TwoSpanningProdK` holds unconditionally.** -/
theorem twoSpanningProdK : TwoSpanningProdK := by
  classical
  intro F χ p hχ hF hD H hH hS ωK hωK hperK hwinK r PH v hHv w hwid hwK M' hM' j hj1 hjM c1 c2
    m1 m2 hcor hcor2
  subst hwid
  by_cases hw0 : χ.ω.width = 0
  · rw [hw0]; exact prodCondition_zero _ _
  have hw : 0 < χ.ω.width := Nat.pos_of_ne_zero hw0
  obtain ⟨m, PF, u, hu⟩ := exists_profile_succ_of_chart hχ hF hD
  have hS' : PF.schur = PH.schur := by
    have h1 : cellSchur H = PH.schur := by rw [hHv, cellSchur_translate, cellSchur_cells]
    have h2 : cellSchur F = PF.schur := by rw [hu, cellSchur_translate, cellSchur_cells]
    rw [← h1, ← h2]; exact hS.symm
  have hm : m + 1 = r + 1 := profile_index_eq PF PH hS'
  obtain rfl : m = r := by omega
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  have hsp : Prof.span PH = (M' + 1) * p + χ.ω.width := by
    rw [span_mate_of_chart hχ hF hD hS PH v hHv, hM']
  have hch : χ.IsChartOf PF.cells := Cell.isChartOf_cells hF PF u hu
  have hN : SkewGluing.span PF.cells = (M' + 1) * p + χ.ω.width := by
    rw [← SkewGluing.span_translate u, ← hu, hspF, hM']
  obtain ⟨⟨c0H, c0Ha⟩, -⟩ := Grid.chart_source_end_cuts_of_lt (P₁ := PF) (P₂ := PH) hS' hχ.1 hch
    hχ.2 rfl hp2 (by omega) hwp hN
  have hjp : (M' + 1 - j) * p + j * p = (M' + 1) * p := by
    rw [← Nat.add_mul]; congr 1; omega
  have hjp1 : (j + 1) * p ≤ (M' + 1) * p := Nat.mul_le_mul_right p (by omega)
  have hjp2 : (j + 1) * p = j * p + p := by ring
  have hwinB : j * p + (χ.ω.width + 1) ≤ Prof.span PH + 1 := by omega
  have cHa : IsCut (antiT (Prof.properPaddedInverse PH)) (j * p) := by
    refine Ribbon.isCut_antiT_of _ (by omega) ?_
    have : Prof.span PH + 1 - j * p = (M' + 1 - j) * p + (χ.ω.width + 1) := by omega
    rw [this]; exact m2
  have cHa' : IsCut (antiT (Prof.properPaddedInverse PH)) (j * p + (χ.ω.width + 1)) := by
    refine Ribbon.isCut_antiT_of _ (by omega) ?_
    have : Prof.span PH + 1 - (j * p + (χ.ω.width + 1)) = (M' + 1 - j) * p := by omega
    rw [this]; exact m1
  exact prodCondition_of_spanning PH hw hwinB c1 c2 cHa cHa' c0H c0Ha hcor hcor2

/-- Two-mark `NativePairPlainInd`. -/
def NativePairPlainIndK : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    ∀ (ωK : MarkedInner), ωK.IsLegal → ωK.period = p → WindowsAgree p ωK.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w → ωK.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) →
      blk (Prof.properPaddedInverse PH) (j * p) (j * p) (w + 1) 0 (Fin.last w) ≠ 0 →
      Cell.headDev (Prof.properPaddedInverse PH) p w j = 0

/-- Two-mark `NativePairTurnedInd`. -/
def NativePairTurnedIndK : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    ∀ (ωK : MarkedInner), ωK.IsLegal → ωK.period = p → WindowsAgree p ωK.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w → ωK.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) →
      blk (Prof.properPaddedInverse PH) (j * p) (j * p) (w + 1) 0 (Fin.last w) ≠ 0 →
      Cell.headDev (antiT (Prof.properPaddedInverse PH)) p w (M' + 1 - j) = 0

/-- Two-mark `CoveredOppositeDevInd`. -/
def CoveredOppositeDevIndK : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    ∀ (ωK : MarkedInner), ωK.IsLegal → ωK.period = p → WindowsAgree p ωK.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w → ωK.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) →
      ¬ (IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p) ∧
        IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p + (w + 1))) →
      blk (Prof.properPaddedInverse PH) (j * p) (j * p) (w + 1) 0 (Fin.last w) ≠ 0 →
      Cell.headDev (Prof.properPaddedInverse PH) p w j = 0

/-- Two-mark `CoveredOppositeDevAllInd`. -/
def CoveredOppositeDevAllIndK : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    ∀ (ωK : MarkedInner), ωK.IsLegal → ωK.period = p → WindowsAgree p ωK.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w → ωK.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) →
      ¬ (IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p) ∧
        IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p + (w + 1))) →
      Cell.headDev (Prof.properPaddedInverse PH) p w j = 0

/-- Two-mark `Cell.NativePairResidue` with the induction hypothesis. -/
def NativePairResidueIndK : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    ∀ (ωK : MarkedInner), ωK.IsLegal → ωK.period = p → ωK.width = χ.ω.width →
      WindowsAgree p ωK.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {M' : ℕ}, span χ.D = M' + 1 →
    ∀ j, 1 ≤ j → j < M' + 1 →
      (IsCut (Prof.properPaddedInverse PH) (j * p) ∧
        IsCut (Prof.properPaddedInverse PH) (j * p + (χ.ω.width + 1)) ∧
        IsCut (antiT (Prof.properPaddedInverse PH)) ((M' + 1 - j) * p) ∧
        IsCut (antiT (Prof.properPaddedInverse PH)) ((M' + 1 - j) * p + (χ.ω.width + 1))) →
      (Operators.blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
          (j * p) (j * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) ≠ 0 ∨
        Operators.blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
          ((M' + 1 - j) * p) ((M' + 1 - j) * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) ≠ 0) →
      Cell.headDev (Prof.properPaddedInverse PH) p χ.ω.width j = 0 ∧
        Cell.headDev (antiT (Prof.properPaddedInverse PH)) p χ.ω.width (M' + 1 - j) = 0

/-- Two-mark `FreeZeroCornerDevInd`. -/
def FreeZeroCornerDevIndK : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    ∀ (ωK : MarkedInner), ωK.IsLegal → ωK.period = p → ωK.width = χ.ω.width →
      WindowsAgree p ωK.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      (∀ a l, Domino.LargeMateComp H p χ.ω.width a l → ¬ (a ≤ j ∧ j ≤ a + l)) →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (χ.ω.width + 1)) →
      Operators.blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
          (j * p) (j * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0 →
      Operators.blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
          ((M' + 1 - j) * p) ((M' + 1 - j) * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0 →
      Cell.headDev (Prof.properPaddedInverse PH) p χ.ω.width j = 0

/-- Two-mark `Grid.FreeHeadDevFree` with the mate's legal mark `ωK` (`lem:windows`). -/
def FreeHeadDevFreeK : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D → ∀ H : Diagram, IsConnectedSkew H → cellSchur H = cellSchur F →
      ∀ (ωK : MarkedInner), ωK.IsLegal → ωK.period = p → ωK.width = χ.ω.width →
        WindowsAgree p ωK.E H →
      ∀ j, 1 ≤ j → j < span χ.D →
        (∀ a l, Domino.LargeMateComp H p χ.ω.width a l → ¬ (a ≤ j ∧ j ≤ a + l)) →
        ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
          Prof.span PH = span χ.D * p + χ.ω.width →
          ∀ (cs : AttachCase) (s t : ℕ) (R C : Finset ℕ), IsBase cs s t R C →
            headLists (wordX PH.cells) (wordY PH.cells) p χ.ω.width 0 = slotHead cs s t R C 0 1 →
            headLists (wordX PH.cells) (wordY PH.cells) p χ.ω.width (span χ.D) =
              slotHead cs s t R C 1 0 →
            IsCut (Prof.properPaddedInverse PH) (j * p) →
            IsCut (Prof.properPaddedInverse PH) (j * p + (χ.ω.width + 1)) →
            Cell.headDev (Prof.properPaddedInverse PH) p χ.ω.width j = 0

/-- **`CoveredOppositeDevAllIndK` from `Grid.CoveredTurnedDevIndK`.** -/
theorem coveredOppositeDevAllIndK_of_turned (hT : CoveredTurnedDevIndK) :
    CoveredOppositeDevAllIndK := by
  classical
  intro n ih F χ p hχ hF hn hD H hH hS ωK hωK hperK hwinK r PH v hHv w hwid hwK M' hM' j hj1
    hjM c1 c2 hmir
  subst hwid
  obtain ⟨m, PF, u, hu⟩ := exists_profile_succ_of_chart hχ hF hD
  have hS' : PF.schur = PH.schur := by
    have h1 : cellSchur H = PH.schur := by rw [hHv, cellSchur_translate, cellSchur_cells]
    have h2 : cellSchur F = PF.schur := by rw [hu, cellSchur_translate, cellSchur_cells]
    rw [← h1, ← h2]; exact hS.symm
  have hm : m + 1 = r + 1 := profile_index_eq PF PH hS'
  obtain rfl : m = r := by omega
  have hch : χ.IsChartOf PF.cells := Cell.isChartOf_cells hF PF u hu
  have hspH := span_mate_of_chart hχ hF hD hS PH v hHv
  have hmm : Prof.span PH = Prof.span PF := by
    have := span_eq_of_cellSchur_eq PF.isConnectedSkew_cells PH.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS')
    rw [Prof.span_cells (P := PF), Prof.span_cells (P := PH)] at this
    exact this.symm
  obtain ⟨-, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  have hw0 : 0 < Prof.span PF := by
    rw [← hmm, hspH, hM']
    have : 1 ≤ p := by omega
    nlinarith
  obtain ⟨hs, hs'⟩ := source_headDev_zero (P₁ := PF) hχ.1 hχ.2 hch hj1 (by omega)
  exact headDev_zero_of_pairedSum (pairedSumAt_of_profiles hS' hmm hw0 p _ 0)
    (pairedSumAt_of_profiles hS' hmm hw0 p _ j) hs hs'
    (hT n ih F χ p hχ hF hn hD H hH hS ωK hωK hperK hwinK PH v hHv rfl hwK hM' j hj1 hjM c1 c2
      hmir)

/-- **`CoveredOppositeDevIndK` from `CoveredOppositeDevAllIndK`.** -/
theorem coveredOppositeDevIndK_of_all (h : CoveredOppositeDevAllIndK) : CoveredOppositeDevIndK := by
  intro n ih F χ p hχ hF hn hD H hH hS ωK hωK hperK hwinK r PH v hHv w hw hwK M' hM' j hj1 hjM
    c1 c2 hmir _
  exact h n ih F χ p hχ hF hn hD H hH hS ωK hωK hperK hwinK PH v hHv hw hwK hM' j hj1 hjM
    c1 c2 hmir

/-- **`NativePairPlainIndK` from `TwoSpanningProdK` and `CoveredOppositeDevIndK`.** -/
theorem nativePairPlainIndK_of_inputs (hP : TwoSpanningProdK) (hC : CoveredOppositeDevIndK) :
    NativePairPlainIndK := by
  classical
  intro n ih F χ p hχ hF hn hD H hH hS ωK hωK hperK hwinK r PH v hHv w hwid hwK M' hM' j hj1
    hjM c1 c2 hcorner
  subst hwid
  obtain ⟨m, PF, u, hu⟩ := exists_profile_succ_of_chart hχ hF hD
  have hS' : PF.schur = PH.schur := by
    have h1 : cellSchur H = PH.schur := by rw [hHv, cellSchur_translate, cellSchur_cells]
    have h2 : cellSchur F = PF.schur := by rw [hu, cellSchur_translate, cellSchur_cells]
    rw [← h1, ← h2]; exact hS.symm
  have hm : m + 1 = r + 1 := profile_index_eq PF PH hS'
  obtain rfl : m = r := by omega
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  have hwinH : WindowsAgree p ωK.E PH.cells := by
    have h2 := Domino.windowsAgree_translate_right hH.2.1 (-v) hwinK
    rwa [hHv, translate_translate_eq, neg_add_cancel, translate_zero] at h2
  have hsp : Prof.span PH = (M' + 1) * p + χ.ω.width := by
    have hN : SkewGluing.span PF.cells = span χ.D * p + χ.ω.width := by
      rw [← SkewGluing.span_translate u, ← hu, hspF]
    have hsF : Prof.span PF = span χ.D * p + χ.ω.width := (Prof.span_cells (P := PF)).symm.trans hN
    have hmm : Prof.span PH = Prof.span PF := by
      have := span_eq_of_cellSchur_eq PF.isConnectedSkew_cells PH.isConnectedSkew_cells
        (by rw [cellSchur_cells, cellSchur_cells]; exact hS')
      rw [Prof.span_cells (P := PF), Prof.span_cells (P := PH)] at this
      exact this.symm
    rw [hmm, hsF, hM']
  by_cases hw0' : χ.ω.width = 0
  · rw [hw0']; exact headDev_width_zero _ p j
  by_cases hmir : IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p) ∧
      IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p + (χ.ω.width + 1))
  · obtain ⟨m1, m2⟩ := hmir
    have hjp : (M' + 1 - j) * p + j * p = (M' + 1) * p := by
      rw [← Nat.add_mul]; congr 1; omega
    have cHa : IsCut (antiT (Prof.properPaddedInverse PH)) (j * p) := by
      refine Ribbon.isCut_antiT_of _ (by omega) ?_
      have : Prof.span PH + 1 - j * p = (M' + 1 - j) * p + (χ.ω.width + 1) := by omega
      rw [this]; exact m2
    have cHa' : IsCut (antiT (Prof.properPaddedInverse PH)) (j * p + (χ.ω.width + 1)) := by
      refine Ribbon.isCut_antiT_of _ (by omega) ?_
      have : Prof.span PH + 1 - (j * p + (χ.ω.width + 1)) = (M' + 1 - j) * p := by omega
      rw [this]; exact m1
    have hFeq : F = translate u PF.cells := hu
    have hw0 : 0 < χ.ω.width := Nat.pos_of_ne_zero hw0'
    by_cases hc2 : blk (antiT (Prof.properPaddedInverse PH)) (j * p) (j * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0
    · exact native_pair_chart_free_one_twoMark hχ hF PF PH hS' u hFeq hωK (by exact_mod_cast hperK)
        hwinH rfl hwK rfl hj1 (by omega) hw0 c1 c2 cHa cHa' hcorner hc2
    · exact native_pair_chart_free_twoMark hχ hF PF PH hS' u hFeq hωK (by exact_mod_cast hperK)
        hwinH rfl hwK rfl hj1 (by omega) hw0 c1 c2 cHa cHa' hcorner
        (hP F χ p hχ hF hD H hH hS ωK hωK hperK hwinK PH v hHv rfl hwK hM' j hj1 hjM c1 c2 m1 m2
          hcorner hc2)
  · exact hC n ih F χ p hχ hF hn hD H hH hS ωK hωK hperK hwinK PH v hHv rfl hwK hM' j hj1 hjM c1 c2
      hmir hcorner

/-- **`NativePairTurnedIndK` from `NativePairPlainIndK`**, by half-turning the chart, mate, and
mark \(\omega_K\). -/
theorem nativePairTurnedIndK_of_plain (hP : NativePairPlainIndK) : NativePairTurnedIndK := by
  classical
  intro n ih F χ p hχ hF hn hD H hH hS ωK hωK hperK hwinK r PH v hHv w hwid hwK M' hM' j hj1
    hjM c1 c2 hLc
  subst hwid
  have hsp : Prof.span PH = (M' + 1) * p + χ.ω.width := by
    rw [span_mate_of_chart hχ hF hD hS PH v hHv, hM']
  obtain ⟨-, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  have hjp : (M' + 1 - j) * p + j * p = (M' + 1) * p := by
    rw [← Nat.add_mul]; congr 1; omega
  have t1 : IsCut (antiT (Prof.properPaddedInverse PH)) ((M' + 1 - j) * p) := by
    refine Ribbon.isCut_antiT_of _ (by omega) ?_
    have : Prof.span PH + 1 - (M' + 1 - j) * p = j * p + (χ.ω.width + 1) := by omega
    rw [this]; exact c2
  have t2 : IsCut (antiT (Prof.properPaddedInverse PH)) ((M' + 1 - j) * p + (χ.ω.width + 1)) := by
    refine Ribbon.isCut_antiT_of _ (by omega) ?_
    have : Prof.span PH + 1 - ((M' + 1 - j) * p + (χ.ω.width + 1)) = j * p := by omega
    rw [this]; exact c1
  have hχ' : IsProperLegalOfPitch χ.rotate p := ⟨hχ.1.rotate, hχ.2⟩
  have hF' : χ.rotate.IsChartOf (SkewGluing.rotate F) := TwoRoots.chart_rotate hχ.1 hF
  have hD' : ¬ Ribbon.IsRibbon χ.rotate.D := by
    intro h
    apply hD
    have := Operators.isRibbon_rotate h
    rwa [show (SkewGluing.rotate χ.rotate.D) = χ.D from SkewGluing.rotate_rotate] at this
  have hS' : cellSchur (SkewGluing.rotate H) = cellSchur (SkewGluing.rotate F) := by
    rw [cellSchur_rotate, cellSchur_rotate]; exact hS
  obtain ⟨v', hHv'⟩ := rotate_mate_cells PH hHv
  have hM'' : span χ.rotate.D = M' + 1 := by
    change span (SkewGluing.rotate χ.D) = M' + 1
    rw [span_rotate]; exact hM'
  have hcorT : blk (antiT (Prof.properPaddedInverse PH)) ((M' + 1 - j) * p) ((M' + 1 - j) * p)
      (χ.ω.width + 1) 0 (Fin.last χ.ω.width) ≠ 0 := by
    rw [corner_blk_antiT (a := j * p) (by omega)]; exact hLc
  have hn' : (SkewGluing.rotate F).card = n := by
    rw [← hn]; exact card_rotate_diagram F
  have hωK' : ωK.rotate.IsLegal := MarkedInner.isLegal_rotate hωK
  have hperK' : ωK.rotate.period = p := by
    have h1 : ωK.rotate.period = ωK.period := MarkedInner.period_rotate _
    omega
  have hwK' : ωK.rotate.width = χ.ω.width := by
    rw [← hwK]; exact MarkedInner.width_rotate _
  have key := hP n ih (SkewGluing.rotate F) χ.rotate p hχ' hF' hn' hD' (SkewGluing.rotate H)
    (isConnectedSkew_rotate hH) hS' ωK.rotate hωK' hperK'
    (windowsAgree_rotate hωK.1.1 hH hwinK)
    PH.rotate v' hHv' (w := χ.ω.width) (MarkedInner.width_rotate _) hwK' hM'' (M' + 1 - j)
    (by omega) (by omega) ((isCut_rotate_iff PH _).mpr t1) ((isCut_rotate_iff PH _).mpr t2)
    (by rw [blk_rotate]; exact hcorT)
  rw [headDev_rotate] at key
  exact key

/-- **`NativePairResidueIndK` from `TwoSpanningProdK` and `CoveredOppositeDevIndK`.** -/
theorem nativePairResidueIndK_of_inputs (hP : TwoSpanningProdK) (hC : CoveredOppositeDevIndK) :
    NativePairResidueIndK := by
  classical
  have hPl := nativePairPlainIndK_of_inputs hP hC
  have hTu := nativePairTurnedIndK_of_plain hPl
  intro n ih F χ p hχ hF hn hD H hH hS ωK hωK hperK hwK hwinK r PH v hHv M' hM' j hj1 hjM
    hcuts hcor
  obtain ⟨c1, c2, t1, t2⟩ := hcuts
  have hsp : Prof.span PH = (M' + 1) * p + χ.ω.width := by
    rw [span_mate_of_chart hχ hF hD hS PH v hHv, hM']
  obtain ⟨-, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  have hLc := corner_of_npr_hyp PH hsp hjM hwp c1 c2 t1 t2 hcor
  exact ⟨hPl n ih F χ p hχ hF hn hD H hH hS ωK hωK hperK hwinK PH v hHv rfl hwK hM' j hj1 hjM
      c1 c2 hLc,
    hTu n ih F χ p hχ hF hn hD H hH hS ωK hωK hperK hwinK PH v hHv rfl hwK hM' j hj1 hjM
      c1 c2 hLc⟩

/-- **`NativePairResidueIndK` from `Grid.CoveredTurnedDevIndK` alone.** -/
theorem nativePairResidueIndK_of_coveredTurnedK (hT : CoveredTurnedDevIndK) :
    NativePairResidueIndK :=
  nativePairResidueIndK_of_inputs twoSpanningProdK
    (coveredOppositeDevIndK_of_all (coveredOppositeDevAllIndK_of_turned hT))

/-- **`FreeHeadDevFreeK` from `NativePairResidueIndK` and `FreeZeroCornerDevIndK`.** -/
theorem freeHeadDevFreeK_of_cases (hN : NativePairResidueIndK) (hZ : FreeZeroCornerDevIndK) :
    FreeHeadDevFreeK := by
  intro n ih F χ p hχ hF hn hD H hH hS ωK hωK hperK hwK hwinK j hj1 hjM hfree r PH v hHv
    hspP cs s t R C hb hI hT c1 c2
  obtain ⟨-, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  obtain ⟨M', hM'⟩ : ∃ M', span χ.D = M' + 1 := ⟨span χ.D - 1, by omega⟩
  by_cases hc : Operators.blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
      (j * p) (j * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0 ∧
    Operators.blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
      ((M' + 1 - j) * p) ((M' + 1 - j) * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0
  · exact hZ n ih F χ p hχ hF hn hD H hH hS ωK hωK hperK hwK hwinK PH v hHv hM' j hj1
      (by omega) hfree c1 c2 hc.1 hc.2
  · have hsp' : Prof.span PH = (M' + 1) * p + χ.ω.width := by rw [hspP, hM']
    obtain ⟨t1, t2⟩ := antiT_cuts_of_free_cuts PH hsp' (by omega) c1 c2
    refine (hN n ih F χ p hχ hF hn hD H hH hS ωK hωK hperK hwK hwinK PH v hHv hM' j hj1
      (by omega) ⟨c1, c2, t1, t2⟩ ?_).1
    by_contra hcon
    exact hc (by simpa only [not_or, not_not] using hcon)

/-- **`FreeHeadDevFreeK` from `CoveredTurnedDevIndK` and `FreeZeroCornerDevIndK` alone.** -/
theorem freeHeadDevFreeK_of_inputs (hT : CoveredTurnedDevIndK) (hZ : FreeZeroCornerDevIndK) :
    FreeHeadDevFreeK :=
  freeHeadDevFreeK_of_cases (nativePairResidueIndK_of_coveredTurnedK hT) hZ

end SkewRestorationClock.Compensation
