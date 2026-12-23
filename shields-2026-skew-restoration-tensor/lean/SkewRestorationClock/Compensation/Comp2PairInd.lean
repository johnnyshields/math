/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairInd.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2PairInputsFinal
import SkewRestorationClock.Compensation.Comp2FreeHeadInstance

/-!
# The residual inputs of `lem:native-pair` with the induction hypothesis of `thm:pitch`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:native-pair`, `lem:free-action`, `lem:windows`, `lem:fixed-mark`).

`Grid.FreeHeadDevFree`, `FreeHeadIsNative` and `FreeHeadCutsAction` are indexed by the area `n` of the
source and the induction hypothesis `∀ m < n, ThmPitchAt m`.  The statements here are the same inputs
indexed the same way: `MateMarkChoiceInd`, `CoveredTurnedDevInd`, `CoveredOppositeDev(All)Ind`,
`NativePairPlainInd`, `NativePairTurnedInd`, `NativePairResidueInd`, `FreeZeroCornerDevInd`.  Each is
implied by its unindexed form and is the weaker input.

* `nativePairResidueInd_of_inputs_final`: `NativePairResidueInd` from `MateMarkChoiceInd` and
  `CoveredTurnedDevInd`.
* `freeHeadDevFree_of_cases_ind`: `Grid.FreeHeadDevFree` from `NativePairResidueInd` and
  `FreeZeroCornerDevInd`; `n`, the hypothesis and `F.card = n` are in scope at the consumer.
* `freeHeadDevFree_of_inputs_final_ind`: `Grid.FreeHeadDevFree` from `MateMarkChoiceInd`,
  `CoveredTurnedDevInd` and `FreeZeroCornerDevInd`.

Sorry-free.
-/

open scoped Matrix BigOperators

namespace SkewRestorationClock.Compensation

open Polynomial PowerSeries SkewRestorationClock.Operators SkewAreaInduction
  SkewRestorationClock.Ribbon SkewGluing SkewRestorationClock.Words SkewRestorationClock.Probes
  SkewRestorationClock.Windows SkewRestorationClock.Grid SkewRestorationClock.Strip

theorem card_rotate_diagram (F : Diagram) : (SkewGluing.rotate F).card = F.card := by
  unfold SkewGluing.rotate
  exact Finset.card_image_of_injective _ neg_injective

/-- `MateMarkChoice` with the induction hypothesis of `thm:pitch` below the area of the source. -/
def MateMarkChoiceInd : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
      WindowsAgree p χ.ω.E H ∨ WindowsAgree p χ.ω.rotate.E H

/-- `NativePairPlain` with the induction hypothesis. -/
def NativePairPlainInd : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    WindowsAgree p χ.ω.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) →
      blk (Prof.properPaddedInverse PH) (j * p) (j * p) (w + 1) 0 (Fin.last w) ≠ 0 →
      Cell.headDev (Prof.properPaddedInverse PH) p w j = 0

/-- `NativePairTurned` with the induction hypothesis. -/
def NativePairTurnedInd : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    WindowsAgree p χ.ω.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) →
      blk (Prof.properPaddedInverse PH) (j * p) (j * p) (w + 1) 0 (Fin.last w) ≠ 0 →
      Cell.headDev (antiT (Prof.properPaddedInverse PH)) p w (M' + 1 - j) = 0

/-- `CoveredOppositeDev` with the induction hypothesis. -/
def CoveredOppositeDevInd : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    WindowsAgree p χ.ω.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) →
      ¬ (IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p) ∧
        IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p + (w + 1))) →
      blk (Prof.properPaddedInverse PH) (j * p) (j * p) (w + 1) 0 (Fin.last w) ≠ 0 →
      Cell.headDev (Prof.properPaddedInverse PH) p w j = 0

/-- `CoveredOppositeDevAll` with the induction hypothesis. -/
def CoveredOppositeDevAllInd : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    WindowsAgree p χ.ω.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) →
      ¬ (IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p) ∧
        IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p + (w + 1))) →
      Cell.headDev (Prof.properPaddedInverse PH) p w j = 0

/-- `CoveredTurnedDev` with the induction hypothesis. -/
def CoveredTurnedDevInd : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    WindowsAgree p χ.ω.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) →
      ¬ (IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p) ∧
        IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p + (w + 1))) →
      Cell.headDev (antiT (Prof.properPaddedInverse PH)) p w j = 0

/-- `Cell.NativePairResidue` with the induction hypothesis. -/
def NativePairResidueInd : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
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

/-- `Grid.FreeZeroCornerDev` with the induction hypothesis. -/
def FreeZeroCornerDevInd : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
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

theorem coveredOppositeDevAllInd_of_turned (hT : CoveredTurnedDevInd) :
    CoveredOppositeDevAllInd := by
  classical
  intro n ih F χ p hχ hF hn hD H hH hS hwin r PH v hHv w hwid M' hM' j hj1 hjM c1 c2 hmir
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
    (hT n ih F χ p hχ hF hn hD H hH hS hwin PH v hHv rfl hM' j hj1 hjM c1 c2 hmir)

/-- `CoveredOppositeDevInd` from `CoveredOppositeDevAllInd`. -/
theorem coveredOppositeDevInd_of_all (h : CoveredOppositeDevAllInd) : CoveredOppositeDevInd := by
  intro n ih F χ p hχ hF hn hD H hH hS hwin r PH v hHv w hw M' hM' j hj1 hjM c1 c2 hmir _
  exact h n ih F χ p hχ hF hn hD H hH hS hwin PH v hHv hw hM' j hj1 hjM c1 c2 hmir

/-- `NativePairPlain` from `TwoSpanningProd` and the covered-opposite clause, with the induction
hypothesis. -/
theorem nativePairPlainInd_of_inputs (hP : TwoSpanningProd) (hC : CoveredOppositeDevInd) :
    NativePairPlainInd := by
  classical
  intro n ih F χ p hχ hF hn hD H hH hS hwin r PH v hHv w hwid M' hM' j hj1 hjM c1 c2 hcorner
  subst hwid
  obtain ⟨m, PF, u, hu⟩ := exists_profile_succ_of_chart hχ hF hD
  have hS' : PF.schur = PH.schur := by
    have h1 : cellSchur H = PH.schur := by rw [hHv, cellSchur_translate, cellSchur_cells]
    have h2 : cellSchur F = PF.schur := by rw [hu, cellSchur_translate, cellSchur_cells]
    rw [← h1, ← h2]; exact hS.symm
  have hm : m + 1 = r + 1 := profile_index_eq PF PH hS'
  obtain rfl : m = r := by omega
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  have hwinH : WindowsAgree p χ.ω.E PH.cells := by
    have h1 := hwin
    have h2 := Domino.windowsAgree_translate_right hH.2.1 (-v) h1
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
    have hch : χ.IsChartOf F := hF
    have hFeq : F = translate u PF.cells := hu
    have hw0 : 0 < χ.ω.width := Nat.pos_of_ne_zero hw0'
    by_cases hc2 : blk (antiT (Prof.properPaddedInverse PH)) (j * p) (j * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0
    · exact native_pair_chart_free_one hχ hF PF PH hS' u hFeq hwinH rfl rfl hj1 (by omega) hw0 c1 c2
        cHa cHa' hcorner hc2
    · exact native_pair_chart_free hχ hF PF PH hS' u hFeq hwinH rfl rfl hj1 (by omega) hw0 c1 c2
        cHa cHa' hcorner
        (hP F χ p hχ hF hD H hH hS hwin PH v hHv rfl hM' j hj1 hjM c1 c2 m1 m2 hcorner hc2)
  · exact hC n ih F χ p hχ hF hn hD H hH hS hwin PH v hHv rfl hM' j hj1 hjM c1 c2 hmir hcorner

/-- `NativePairTurnedInd` from `NativePairPlainInd`. -/
theorem nativePairTurnedInd_of_plain (hP : NativePairPlainInd) : NativePairTurnedInd := by
  classical
  intro n ih F χ p hχ hF hn hD H hH hS hwin r PH v hHv w hwid M' hM' j hj1 hjM c1 c2 hLc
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
  have key := hP n ih (SkewGluing.rotate F) χ.rotate p hχ' hF' hn' hD' (SkewGluing.rotate H)
    (isConnectedSkew_rotate hH) hS'
    (windowsAgree_rotate (hχ.1.2.2.2).1.1 hH hwin)
    PH.rotate v' hHv' (w := χ.ω.width) (MarkedInner.width_rotate _) hM'' (M' + 1 - j) (by omega)
    (by omega) ((isCut_rotate_iff PH _).mpr t1) ((isCut_rotate_iff PH _).mpr t2)
    (by rw [blk_rotate]; exact hcorT)
  rw [headDev_rotate] at key
  exact key

/-- `NativePairResidueInd` from the fixed-mark choice, `TwoSpanningProd` and the covered-opposite
clause, with the induction hypothesis. -/
theorem nativePairResidueInd_of_inputs (hMC : MateMarkChoiceInd) (hP : TwoSpanningProd)
    (hC : CoveredOppositeDevInd) : NativePairResidueInd := by
  classical
  have hPl := nativePairPlainInd_of_inputs hP hC
  have hTu := nativePairTurnedInd_of_plain hPl
  intro n ih F χ p hχ hF hn hD H hH hS r PH v hHv M' hM' j hj1 hjM hcuts hcor
  obtain ⟨c1, c2, t1, t2⟩ := hcuts
  have hsp : Prof.span PH = (M' + 1) * p + χ.ω.width := by
    rw [span_mate_of_chart hχ hF hD hS PH v hHv, hM']
  obtain ⟨-, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  have hLc := corner_of_npr_hyp PH hsp hjM hwp c1 c2 t1 t2 hcor
  rcases hMC n ih F χ p hχ hF hn hD H hH hS with hwin | hwin
  · exact ⟨hPl n ih F χ p hχ hF hn hD H hH hS hwin PH v hHv rfl hM' j hj1 hjM c1 c2 hLc,
      hTu n ih F χ p hχ hF hn hD H hH hS hwin PH v hHv rfl hM' j hj1 hjM c1 c2 hLc⟩
  · -- the half-turned mate has the windows of the mark
    have hH' : IsConnectedSkew (SkewGluing.rotate H) := isConnectedSkew_rotate hH
    have hS' : cellSchur (SkewGluing.rotate H) = cellSchur F := by rw [cellSchur_rotate]; exact hS
    obtain ⟨v', hHv'⟩ := rotate_mate_cells PH hHv
    have hwin' : WindowsAgree p χ.ω.E (SkewGluing.rotate H) := by
      have hEc : IsConnectedSkew χ.ω.E := (hχ.1.2.2.2).1.1
      have := windowsAgree_rotate (Y := χ.ω.rotate.E) (isConnectedSkew_rotate hEc) hH hwin
      change WindowsAgree p (SkewGluing.rotate (SkewGluing.rotate χ.ω.E)) _ at this
      rwa [SkewGluing.rotate_rotate] at this
    have hjp : (M' + 1 - j) * p + j * p = (M' + 1) * p := by
      rw [← Nat.add_mul]; congr 1; omega
    have hcut1 := (isCut_rotate_iff PH ((M' + 1 - j) * p)).mpr t1
    have hcut2 := (isCut_rotate_iff PH ((M' + 1 - j) * p + (χ.ω.width + 1))).mpr t2
    have hcorR : blk (Prof.properPaddedInverse PH.rotate) ((M' + 1 - j) * p) ((M' + 1 - j) * p)
        (χ.ω.width + 1) 0 (Fin.last χ.ω.width) ≠ 0 := by
      rw [blk_rotate, corner_blk_antiT (a := j * p) (by omega)]; exact hLc
    have k1 := hPl n ih F χ p hχ hF hn hD (SkewGluing.rotate H) hH' hS' hwin' PH.rotate v' hHv' rfl hM'
      (M' + 1 - j) (by omega) (by omega) hcut1 hcut2 hcorR
    have k2 := hTu n ih F χ p hχ hF hn hD (SkewGluing.rotate H) hH' hS' hwin' PH.rotate v' hHv' rfl hM'
      (M' + 1 - j) (by omega) (by omega) hcut1 hcut2 hcorR
    rw [headDev_rotate] at k1
    have e : M' + 1 - (M' + 1 - j) = j := by omega
    have e2 := headDev_rotate PH.rotate p χ.ω.width j
    rw [Profile.rotate_rotate] at e2
    rw [e, ← e2] at k2
    exact ⟨k2, k1⟩

/-- **`NativePairResidueInd` from the fixed-mark choice and the covered head, with the induction
hypothesis.** -/
theorem nativePairResidueInd_of_inputs_final (hMC : MateMarkChoiceInd) (hT : CoveredTurnedDevInd) :
    NativePairResidueInd :=
  nativePairResidueInd_of_inputs hMC twoSpanningProd
    (coveredOppositeDevInd_of_all (coveredOppositeDevAllInd_of_turned hT))

/-- **`Grid.FreeHeadDevFree` from `NativePairResidueInd` and the zero-corner statement**, the
induction hypothesis and the area of the source being in scope at the consumer. -/
theorem freeHeadDevFree_of_cases_ind (hN : NativePairResidueInd) (hZ : FreeZeroCornerDevInd) :
    FreeHeadDevFree := by
  intro n ih F χ p hχ hF hn hD H hH hS j hj1 hjM hfree r PH v hHv hspP cs s t R C hb hI hT c1 c2
  obtain ⟨-, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  obtain ⟨M', hM'⟩ : ∃ M', span χ.D = M' + 1 := ⟨span χ.D - 1, by omega⟩
  by_cases hc : Operators.blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
      (j * p) (j * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0 ∧
    Operators.blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
      ((M' + 1 - j) * p) ((M' + 1 - j) * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0
  · exact hZ n ih F χ p hχ hF hn hD H hH hS PH v hHv hM' j hj1 (by omega) hfree c1 c2 hc.1 hc.2
  · have hsp' : Prof.span PH = (M' + 1) * p + χ.ω.width := by rw [hspP, hM']
    obtain ⟨t1, t2⟩ := antiT_cuts_of_free_cuts PH hsp' (by omega) c1 c2
    refine (hN n ih F χ p hχ hF hn hD H hH hS PH v hHv hM' j hj1 (by omega)
      ⟨c1, c2, t1, t2⟩ ?_).1
    by_contra hcon
    exact hc (by simpa only [not_or, not_not] using hcon)

/-- **`Grid.FreeHeadDevFree` from the three residual inputs, each with the induction hypothesis.** -/
theorem freeHeadDevFree_of_inputs_final_ind (hMC : MateMarkChoiceInd) (hT : CoveredTurnedDevInd)
    (hZ : FreeZeroCornerDevInd) : FreeHeadDevFree :=
  freeHeadDevFree_of_cases_ind (nativePairResidueInd_of_inputs_final hMC hT) hZ

end SkewRestorationClock.Compensation
