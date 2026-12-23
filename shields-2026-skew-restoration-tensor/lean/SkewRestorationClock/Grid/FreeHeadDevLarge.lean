/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeHeadDevLarge.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.FreeActionIndLarge
import SkewRestorationClock.Grid.CoveredTurnedStart
import SkewRestorationClock.Compensation.Comp2PairInd

/-!
# The deviation of a free head at `j = 1` and at the spans of large components

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, `lem:native-pair`).

Restricted copies of the intermediate statements of `Compensation/Comp2PairInd` to the heads `j = 1` and
`j` the span of a large component of the profile `PH` (the heads `a = 1`, `a = t` of `lem:free-action`).
Every step is pointwise in `j` (the mark choice and the half-turn act on the pair of one mate, and the
index `M - j` of the half-turned read is the index `j` of the mate again), so the restriction composes:

* `coveredOppositeDevAllIndLarge`: from `coveredTurnedDevInd_at`; no covered-turned input;
* `nativePairPlainIndLarge`, `nativePairTurnedIndLarge`: with `TwoSpanningProd`;
* `nativePairResidueIndLarge_fst`: the plain deviation of `NativePairResidueInd`, from `MateMarkChoiceInd`;
* `freeHeadDevFreeLarge_of_inputs`: `FreeHeadDevFreeLarge` from `MateMarkChoiceInd` and
  `FreeZeroCornerDevIndLarge` alone.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open Polynomial PowerSeries SkewRestorationClock.Operators SkewAreaInduction
  SkewRestorationClock.Ribbon SkewGluing SkewRestorationClock.Words SkewRestorationClock.Probes
  SkewRestorationClock.Windows SkewRestorationClock.Strip SkewRestorationClock.Compensation
  SkewRestorationClock.Cell SkewRestorationClock.Domino

set_option maxHeartbeats 3200000

def NativePairPlainIndLarge : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    WindowsAgree p χ.ω.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      (j = 1 ∨ ∃ a₁, LargeComp PH p w a₁ j) →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) →
      blk (Prof.properPaddedInverse PH) (j * p) (j * p) (w + 1) 0 (Fin.last w) ≠ 0 →
      Cell.headDev (Prof.properPaddedInverse PH) p w j = 0


def NativePairTurnedIndLarge : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    WindowsAgree p χ.ω.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      (M' + 1 - j = 1 ∨ ∃ a₁, LargeComp PH.rotate p w a₁ (M' + 1 - j)) →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) →
      blk (Prof.properPaddedInverse PH) (j * p) (j * p) (w + 1) 0 (Fin.last w) ≠ 0 →
      Cell.headDev (antiT (Prof.properPaddedInverse PH)) p w (M' + 1 - j) = 0


def CoveredOppositeDevIndLarge : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    WindowsAgree p χ.ω.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      (j = 1 ∨ ∃ a₁, LargeComp PH p w a₁ j) →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) →
      ¬ (IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p) ∧
        IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p + (w + 1))) →
      blk (Prof.properPaddedInverse PH) (j * p) (j * p) (w + 1) 0 (Fin.last w) ≠ 0 →
      Cell.headDev (Prof.properPaddedInverse PH) p w j = 0


def CoveredOppositeDevAllIndLarge : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    WindowsAgree p χ.ω.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      (j = 1 ∨ ∃ a₁, LargeComp PH p w a₁ j) →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) →
      ¬ (IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p) ∧
        IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p + (w + 1))) →
      Cell.headDev (Prof.properPaddedInverse PH) p w j = 0


def FreeZeroCornerDevIndLarge : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      (j = 1 ∨ ∃ a₁, LargeComp PH p χ.ω.width a₁ j) →
      (∀ a l, Domino.LargeMateComp H p χ.ω.width a l → ¬ (a ≤ j ∧ j ≤ a + l)) →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (χ.ω.width + 1)) →
      Operators.blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
          (j * p) (j * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0 →
      Operators.blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
          ((M' + 1 - j) * p) ((M' + 1 - j) * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0 →
      Cell.headDev (Prof.properPaddedInverse PH) p χ.ω.width j = 0

theorem coveredOppositeDevAllIndLarge : CoveredOppositeDevAllIndLarge := by
  classical
  intro n ih F χ p hχ hF hn hD H hH hS hwin r PH v hHv w hwid M' hM' j hj1 hjM hL c1 c2 hmir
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
    (coveredTurnedDevInd_at n ih F χ p hχ hF hn hD H hH hS hwin PH v hHv rfl hM' j hj1 hjM hL c1 c2 hmir)


theorem coveredOppositeDevIndLarge : CoveredOppositeDevIndLarge := by
  intro n ih F χ p hχ hF hn hD H hH hS hwin r PH v hHv w hw M' hM' j hj1 hjM hL c1 c2 hmir _
  exact coveredOppositeDevAllIndLarge n ih F χ p hχ hF hn hD H hH hS hwin PH v hHv hw hM' j hj1 hjM hL c1 c2 hmir

theorem nativePairPlainIndLarge : NativePairPlainIndLarge := by
  classical
  intro n ih F χ p hχ hF hn hD H hH hS hwin r PH v hHv w hwid M' hM' j hj1 hjM hL c1 c2 hcorner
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
        (twoSpanningProd F χ p hχ hF hD H hH hS hwin PH v hHv rfl hM' j hj1 hjM c1 c2 m1 m2 hcorner hc2)
  · exact coveredOppositeDevIndLarge n ih F χ p hχ hF hn hD H hH hS hwin PH v hHv rfl hM' j hj1 hjM hL c1 c2 hmir hcorner

theorem nativePairTurnedIndLarge : NativePairTurnedIndLarge := by
  classical
  intro n ih F χ p hχ hF hn hD H hH hS hwin r PH v hHv w hwid M' hM' j hj1 hjM hL c1 c2 hLc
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
  have key := nativePairPlainIndLarge n ih (SkewGluing.rotate F) χ.rotate p hχ' hF' hn' hD' (SkewGluing.rotate H)
    (isConnectedSkew_rotate hH) hS'
    (windowsAgree_rotate (hχ.1.2.2.2).1.1 hH hwin)
    PH.rotate v' hHv' (w := χ.ω.width) (MarkedInner.width_rotate _) hM'' (M' + 1 - j) (by omega)
    (by omega) hL ((isCut_rotate_iff PH _).mpr t1) ((isCut_rotate_iff PH _).mpr t2)
    (by rw [blk_rotate]; exact hcorT)
  rw [headDev_rotate] at key
  exact key

theorem nativePairResidueIndLarge_fst (hMC : MateMarkChoiceInd) :
    ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {M' : ℕ}, span χ.D = M' + 1 →
    ∀ j, 1 ≤ j → j < M' + 1 →
      (j = 1 ∨ ∃ a₁, LargeComp PH p χ.ω.width a₁ j) →
      (IsCut (Prof.properPaddedInverse PH) (j * p) ∧
        IsCut (Prof.properPaddedInverse PH) (j * p + (χ.ω.width + 1)) ∧
        IsCut (antiT (Prof.properPaddedInverse PH)) ((M' + 1 - j) * p) ∧
        IsCut (antiT (Prof.properPaddedInverse PH)) ((M' + 1 - j) * p + (χ.ω.width + 1))) →
      (Operators.blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
          (j * p) (j * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) ≠ 0 ∨
        Operators.blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
          ((M' + 1 - j) * p) ((M' + 1 - j) * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) ≠ 0) →
      Cell.headDev (Prof.properPaddedInverse PH) p χ.ω.width j = 0 := by
  classical
  have hPl := nativePairPlainIndLarge
  have hTu := nativePairTurnedIndLarge
  intro n ih F χ p hχ hF hn hD H hH hS r PH v hHv M' hM' j hj1 hjM hL hcuts hcor
  obtain ⟨c1, c2, t1, t2⟩ := hcuts
  have hsp : Prof.span PH = (M' + 1) * p + χ.ω.width := by
    rw [span_mate_of_chart hχ hF hD hS PH v hHv, hM']
  obtain ⟨-, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  have hLc := corner_of_npr_hyp PH hsp hjM hwp c1 c2 t1 t2 hcor
  rcases hMC n ih F χ p hχ hF hn hD H hH hS with hwin | hwin
  · exact hPl n ih F χ p hχ hF hn hD H hH hS hwin PH v hHv rfl hM' j hj1 hjM hL c1 c2 hLc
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
    have hL2 : (M' + 1 - (M' + 1 - j) = 1 ∨ ∃ a₁, LargeComp PH.rotate.rotate p χ.ω.width a₁
        (M' + 1 - (M' + 1 - j))) := by
      have e0 : M' + 1 - (M' + 1 - j) = j := by omega
      rw [e0, Profile.rotate_rotate]; exact hL
    have k2 := hTu n ih F χ p hχ hF hn hD (SkewGluing.rotate H) hH' hS' hwin' PH.rotate v' hHv' rfl hM'
      (M' + 1 - j) (by omega) (by omega) hL2 hcut1 hcut2 hcorR
    have e : M' + 1 - (M' + 1 - j) = j := by omega
    have e2 := headDev_rotate PH.rotate p χ.ω.width j
    rw [Profile.rotate_rotate] at e2
    rw [e, ← e2] at k2
    exact k2

theorem freeHeadDevFreeLarge_of_inputs (hMC : MateMarkChoiceInd) (hZ : FreeZeroCornerDevIndLarge) :
    FreeHeadDevFreeLarge := by
  intro n ih F χ p hχ hF hn hD H hH hS j hj1 hjM hfree r PH v hHv hL hspP cs s t R C hb hI hT c1 c2
  obtain ⟨-, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  obtain ⟨M', hM'⟩ : ∃ M', span χ.D = M' + 1 := ⟨span χ.D - 1, by omega⟩
  by_cases hc : Operators.blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
      (j * p) (j * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0 ∧
    Operators.blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
      ((M' + 1 - j) * p) ((M' + 1 - j) * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0
  · exact hZ n ih F χ p hχ hF hn hD H hH hS PH v hHv hM' j hj1 (by omega) hL hfree c1 c2 hc.1 hc.2
  · have hsp' : Prof.span PH = (M' + 1) * p + χ.ω.width := by rw [hspP, hM']
    obtain ⟨t1, t2⟩ := antiT_cuts_of_free_cuts PH hsp' (by omega) c1 c2
    refine nativePairResidueIndLarge_fst hMC n ih F χ p hχ hF hn hD H hH hS PH v hHv hM' j hj1
      (by omega) hL ⟨c1, c2, t1, t2⟩ ?_
    by_contra hcon
    exact hc (by simpa only [not_or, not_not] using hcon)

end SkewRestorationClock.Grid
