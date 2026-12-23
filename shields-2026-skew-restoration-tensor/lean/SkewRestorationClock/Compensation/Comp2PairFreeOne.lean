/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairFreeOne.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2PairFreeDev

/-!
# `lem:native-pair` at a doubly free head of a chart source, one spanning member

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`).

* `freeHead_dev_of_chart_one`: `freeHead_dev_of_chart` with the product condition `hprod` replaced
  by the zero corner of the turned head at the same window: the turned `-K` then has no pole
  (`hprod_of_corner_zero`), so the condition is vacuous.

Sorry-free.
-/

open scoped Matrix BigOperators

namespace SkewRestorationClock.Compensation

open Polynomial PowerSeries SkewRestorationClock.Operators SkewAreaInduction
  SkewRestorationClock.Ribbon SkewGluing SkewRestorationClock.Words SkewRestorationClock.Probes
  SkewRestorationClock.Windows

/-- **The product condition of `lem:native-pair`** for two spanning readings at the window
`[a, a + w]` of the proper board of a mate: two readings with a pole at one root have equal products
of their series modulo `z^{w + 1}`. -/
def ProdCondition {n : ℕ} (PH : Profile n) (a w : ℕ) : Prop :=
  ∀ (α : markedCapLowerField w) (u₁ v₁ u₂ v₂ : PowerSeries (markedCapLowerField w)),
    PowerSeries.constantCoeff u₁ = 1 → PowerSeries.constantCoeff v₁ = 1 →
    PowerSeries.constantCoeff u₂ = 1 → PowerSeries.constantCoeff v₂ = 1 →
    HasClearedLiveMatrix (markedCapRawEval w) α
      (kHead w (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
        (unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
        (blk (Prof.properPaddedInverse PH) a a (w + 1))) (-coframeTensor w u₁ v₁) →
    HasClearedLiveMatrix (markedCapRawEval w) α
      (kHead w (unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
        (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
        (blk (antiT (Prof.properPaddedInverse PH)) a a (w + 1))) (-coframeTensor w u₂ v₂) →
    PowerSeries.trunc (w + 1) (u₁ * v₁) = PowerSeries.trunc (w + 1) (u₂ * v₂)

/-- **The product condition is vacuous when the turned head has zero corner** (chart source). -/
theorem prodCondition_of_turned_corner_zero {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) {r : ℕ} (PF PH : Profile (r + 1))
    (hS : PF.schur = PH.schur) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    {t w a : ℕ} (hwid : χ.ω.width = w) (hat : a = t * p) (ht1 : 1 ≤ t) (htM : t < span χ.D)
    (hw : 0 < w)
    (cHa : IsCut (antiT (Prof.properPaddedInverse PH)) a)
    (cHa' : IsCut (antiT (Prof.properPaddedInverse PH)) (a + (w + 1)))
    (hcorner2 : blk (antiT (Prof.properPaddedInverse PH)) a a (w + 1) 0 (Fin.last w) = 0) :
    ProdCondition PH a w := by
  classical
  intro α u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ h1 h2
  exfalso
  subst hwid hat
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  have hN : SkewGluing.span PF.cells = span χ.D * p + χ.ω.width := by
    rw [← SkewGluing.span_translate v, ← hFeq, hspanF]
  have hm : Prof.span PH = Prof.span PF := by
    have := span_eq_of_cellSchur_eq PF.isConnectedSkew_cells PH.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
    rw [Prof.span_cells (P := PF), Prof.span_cells (P := PH)] at this
    exact this.symm
  have htp : t * p + p ≤ span χ.D * p := by
    have := Nat.mul_le_mul_right p (show t + 1 ≤ span χ.D by omega)
    rw [Nat.succ_mul] at this
    exact this
  have hsp : Prof.span PF = span χ.D * p + χ.ω.width :=
    (Prof.span_cells (P := PF)).symm.trans hN
  have hwinH : t * p + (χ.ω.width + 1) ≤ Prof.span PH + 1 := by omega
  have hch : χ.IsChartOf PF.cells := Cell.isChartOf_cells hF PF v hFeq
  obtain ⟨M', hM'⟩ : ∃ M', span χ.D = M' + 1 := ⟨span χ.D - 1, by omega⟩
  have hN' : SkewGluing.span PF.cells = (M' + 1) * p + χ.ω.width := by rw [hN, hM']
  obtain ⟨⟨c0H, c0Ha⟩, -⟩ := Grid.chart_source_end_cuts_of_lt (P₁ := PF) (P₂ := PH) hS hχ.1 hch
    hχ.2 rfl hp (by omega) hwp hN'
  have hH2 := isPaddedInverse_blk (properBoardPair PH).turn.hL hwinH cHa cHa'
  have hw1 : χ.ω.width + 1 ≤ Prof.span PH + 1 := by omega
  exact hprod_of_corner_zero hw hH2 hcorner2 (properBoardPair PH).turn.hL
    (properBoardPair PH).turn.h0 hw1 c0Ha (properBoardPair PH).hL (properBoardPair PH).h0 hw1 c0H
    α u₂ v₂ hu₂ hv₂ h2

/-- **`lem:native-pair` at a doubly free head of a chart source, one spanning member.**  As
`freeHead_dev_of_chart`, with `hprod` replaced by the zero corner of the turned head at the window. -/
theorem freeHead_dev_of_chart_one {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) {r : ℕ} (PF PH : Profile (r + 1)) (hS : PF.schur = PH.schur)
    (v : ℤ × ℤ) (hFeq : F = translate v PF.cells) (hwin : WindowsAgree p PF.cells PH.cells)
    {t w a : ℕ} (hwid : χ.ω.width = w) (hat : a = t * p) (ht1 : 1 ≤ t) (htM : t < span χ.D)
    (hw : 0 < w)
    {cs : SkewGluing.AttachCase} {s t' : ℕ} {R Cb : Finset ℕ} (hbase : IsBase cs s t' R Cb)
    (hI : headLists (wordX PH.cells) (wordY PH.cells) p w 0 = slotHead cs s t' R Cb 0 1)
    (hT : headLists (wordX PH.cells) (wordY PH.cells) p w (span χ.D) = slotHead cs s t' R Cb 1 0)
    (cH : IsCut (Prof.properPaddedInverse PH) a)
    (cH' : IsCut (Prof.properPaddedInverse PH) (a + (w + 1)))
    (cHa : IsCut (antiT (Prof.properPaddedInverse PH)) a)
    (cHa' : IsCut (antiT (Prof.properPaddedInverse PH)) (a + (w + 1)))
    (hcorner : blk (Prof.properPaddedInverse PH) a a (w + 1) 0 (Fin.last w) ≠ 0)
    (hcorner2 : blk (antiT (Prof.properPaddedInverse PH)) a a (w + 1) 0 (Fin.last w) = 0)
    (hZ0 : ∃ (Z : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
      (CZ IZ : Finset (Fin (w + 1))), IsPaddedInverse (mulMat w jtSeries) Z CZ IZ ∧
        (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s t' R Cb 0 0)
    (hZ1 : ∃ (Z : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
      (CZ IZ : Finset (Fin (w + 1))), IsPaddedInverse (mulMat w jtSeries) Z CZ IZ ∧
        (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s t' R Cb 1 1) :
    Cell.headDev (Prof.properPaddedInverse PH) p w t = 0 :=
  freeHead_dev_of_chart hχ hF PF PH hS v hFeq hwin hwid hat ht1 htM hw hbase hI hT cH cH' cHa cHa'
    hcorner (prodCondition_of_turned_corner_zero hχ hF PF PH hS v hFeq hwid hat ht1 htM hw cHa
      cHa' hcorner2) hZ0 hZ1

end SkewRestorationClock.Compensation
