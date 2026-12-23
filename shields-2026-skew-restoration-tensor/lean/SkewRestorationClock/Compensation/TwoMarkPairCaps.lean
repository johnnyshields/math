/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/TwoMarkPairCaps.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2PairResidue
import SkewRestorationClock.Compensation.Comp2PairProdCond
import SkewRestorationClock.Compensation.Comp2PairExact

/-!
# Two-mark cap table and `lem:native-pair` spanning deviation on a chart source

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`, first sentence) using the mate's own legal mark \(\omega_K\) (`lem:windows`)
instead of requiring `WindowsAgree p χ.ω.E PH.cells`.

* `chart_neutral_data_twoMark`: builds the cap table \((cs, s, t', R, Cb)\) of the mate and the
  two neutral padded inverses from a legal mark \(\omega_K\) satisfying
  `WindowsAgree p ωK.E PH.cells`, without assuming `WindowsAgree p PF.cells PH.cells`.
* `freeHead_dev_of_chart_twoMark`: `Cell.headDev = 0` at a doubly free head with a spanning plain
  member, directly from `native_pair_spanning_free` and `headDev_zero_of_native_window`, without
  equating the first window blocks of source and mate.
* `native_pair_chart_free_twoMark`, `native_pair_chart_free_one_twoMark`,
  `native_pair_chart_free_prod_twoMark`: the two-mark chart-source wrappers, the last discharging
  both \(k = 1\) (`prodCondition_of_turned_corner_zero`) and \(k = 2\)
  (`prodCondition_of_spanning`) unconditionally.

Sorry-free.
-/

open scoped Matrix BigOperators

namespace SkewRestorationClock.Compensation

open Polynomial PowerSeries SkewRestorationClock.Operators SkewAreaInduction
  SkewRestorationClock.Ribbon SkewGluing SkewRestorationClock.Words SkewRestorationClock.Probes
  SkewRestorationClock.Windows SkewRestorationClock.Grid

/-- **The cap table data of a Schur mate of a chart source from the mate's own legal mark
\(\omega_K\)** (`lem:windows`).  Constructs the base of the cap table, the end-head
identifications of the mate, and the two neutral padded inverses without assuming that the source
and mate share the same inner mark. -/
theorem chart_neutral_data_twoMark {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) {r : ℕ} (PF PH : Profile (r + 1))
    (hS : PF.schur = PH.schur) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    {ωK : MarkedInner} (hωK : ωK.IsLegal) (hperK : ωK.period = (p : ℤ))
    (hwinK : WindowsAgree p ωK.E PH.cells)
    {t w : ℕ} (hwid : χ.ω.width = w) (hwK : ωK.width = w)
    (ht1 : 1 ≤ t) (htM : t < span χ.D) :
    ∃ (cs : SkewGluing.AttachCase) (s t' : ℕ) (R Cb : Finset ℕ), IsBase cs s t' R Cb ∧
      headLists (wordX PH.cells) (wordY PH.cells) p w 0 = slotHead cs s t' R Cb 0 1 ∧
      headLists (wordX PH.cells) (wordY PH.cells) p w (span χ.D) = slotHead cs s t' R Cb 1 0 ∧
      (∃ (Z : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
        (CZ IZ : Finset (Fin (w + 1))), IsPaddedInverse (mulMat w jtSeries) Z CZ IZ ∧
          (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s t' R Cb 0 0) ∧
      (∃ (Z : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
        (CZ IZ : Finset (Fin (w + 1))), IsPaddedInverse (mulMat w jtSeries) Z CZ IZ ∧
          (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s t' R Cb 1 1) := by
  classical
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  have hN : SkewGluing.span PF.cells = span χ.D * p + χ.ω.width := by
    rw [← SkewGluing.span_translate v, ← hFeq, hspanF]
  have hsp : Prof.span PF = span χ.D * p + χ.ω.width :=
    (Prof.span_cells (P := PF)).symm.trans hN
  have hm : Prof.span PH = Prof.span PF := by
    have := span_eq_of_cellSchur_eq PF.isConnectedSkew_cells PH.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
    rw [Prof.span_cells (P := PF), Prof.span_cells (P := PH)] at this
    exact this.symm
  have hsH : SkewGluing.span PH.cells = span χ.D * p + w := by
    have e : Prof.span PH = span χ.D * p + w := by rw [hm, hsp, hwid]
    exact (Prof.span_cells (P := PH)).trans e
  have hch : χ.IsChartOf PF.cells := Cell.isChartOf_cells hF PF v hFeq
  have hspE' : span ωK.E = p + w := by
    have h : (span ωK.E : ℤ) = ωK.period + ωK.width := hωK.1.span_eq
    rw [hperK, hwK] at h
    exact_mod_cast h
  obtain ⟨cs, s, t', R, Cb, hbase, hI, hT, hs, ht', hR, hC⟩ :=
    capIdentification_of_mark_bdd hωK hperK hspE' hp PH.isConnectedSkew_cells hsH
      (by omega) hwinK
  obtain ⟨M', hM'⟩ : ∃ M', span χ.D = M' + 1 := ⟨span χ.D - 1, by omega⟩
  have hN' : SkewGluing.span PF.cells = (M' + 1) * p + χ.ω.width := by rw [hN, hM']
  obtain ⟨⟨c0H, -⟩, -⟩ := Grid.chart_source_end_cuts_of_lt (P₁ := PF) (P₂ := PH) hS hχ.1 hch
    hχ.2 rfl hp (by omega) hwp hN'
  have hspH : w + 1 ≤ Prof.span PH := by
    have : t * p + p ≤ span χ.D * p := by
      have := Nat.mul_le_mul_right p (show t + 1 ≤ span χ.D by omega)
      rw [Nat.succ_mul] at this
      exact this
    have h1 : Prof.span PH = span χ.D * p + w := by rw [hm, hsp, hwid]
    have : 1 * p ≤ t * p := Nat.mul_le_mul_right p ht1
    omega
  have hh : heightB PH.cells w = 1 := by
    have := (Domino.isCut_iff_heightB PH (by omega) hspH).mp (by rw [hwid] at c0H; exact c0H)
    simpa using this
  obtain ⟨hcI, hfI⟩ := capInit_feasible PH.isConnectedSkew_cells p
    (by rw [hsH]; nlinarith) hh
  rw [hI] at hcI hfI
  obtain ⟨hZ0, hZ1⟩ := exists_neutral_padded_images (w := w) hbase hR hC hs ht' hcI hfI
  exact ⟨cs, s, t', R, Cb, hbase, hI, hT, hZ0, hZ1⟩

/-- **`lem:native-pair` plain deviation at a doubly free head with a spanning plain member,
without equating source and mate end windows.** -/
theorem freeHead_dev_of_chart_twoMark {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) {r : ℕ} (PF PH : Profile (r + 1))
    (hS : PF.schur = PH.schur) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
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
    (hprod : ProdCondition PH a w)
    (hZ1 : ∃ (Z : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
      (CZ IZ : Finset (Fin (w + 1))), IsPaddedInverse (mulMat w jtSeries) Z CZ IZ ∧
        (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s t' R Cb 1 1) :
    Cell.headDev (Prof.properPaddedInverse PH) p w t = 0 := by
  classical
  subst hwid hat
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  have hN : SkewGluing.span PF.cells = span χ.D * p + χ.ω.width := by
    rw [← SkewGluing.span_translate v, ← hFeq, hspanF]
  have hsp : Prof.span PF = span χ.D * p + χ.ω.width := (Prof.span_cells (P := PF)).symm.trans hN
  have hm : Prof.span PH = Prof.span PF := by
    have := span_eq_of_cellSchur_eq PF.isConnectedSkew_cells PH.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
    rw [Prof.span_cells (P := PF), Prof.span_cells (P := PH)] at this
    exact this.symm
  have htp : t * p + p ≤ span χ.D * p := by
    have := Nat.mul_le_mul_right p (show t + 1 ≤ span χ.D by omega)
    rw [Nat.succ_mul] at this
    exact this
  have hw0 : 0 < Prof.span PF := by omega
  have hwin1 : t * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by omega
  have hwinH : t * p + (χ.ω.width + 1) ≤ Prof.span PH + 1 := by omega
  have ha : t * p + (χ.ω.width + 1) + (Prof.span PF + 1 - (t * p + (χ.ω.width + 1))) =
      Prof.span PF + 1 := by omega
  have hch : χ.IsChartOf PF.cells := Cell.isChartOf_cells hF PF v hFeq
  obtain ⟨M', hM'⟩ : ∃ M', span χ.D = M' + 1 := ⟨span χ.D - 1, by omega⟩
  have hN' : SkewGluing.span PF.cells = (M' + 1) * p + χ.ω.width := by rw [hN, hM']
  obtain ⟨⟨c0, c0a⟩, -⟩ := Grid.chart_source_end_cuts_of_lt (P₁ := PF) (P₂ := PF) rfl hχ.1 hch
    hχ.2 rfl hp (by omega) hwp hN'
  obtain ⟨⟨c0H, c0Ha⟩, -⟩ := Grid.chart_source_end_cuts_of_lt (P₁ := PF) (P₂ := PH) hS hχ.1 hch
    hχ.2 rfl hp (by omega) hwp hN'
  obtain ⟨cF, cFa⟩ := mate_cuts_of_source_cuts PH PF hS.symm cH cHa
  obtain ⟨cF', cFa'⟩ := mate_cuts_of_source_cuts PH PF hS.symm cH' cHa'
  obtain ⟨hIp, hIp', hIm, hIm'⟩ := Domino.chart_hsrcIncl hχ hF PF v hFeq ht1 htM hsp hwin1
    (properBoardPair PF).C (properBoardPair PF).I (properBoardPair PF).hL
  have hw0H : 0 + (χ.ω.width + 1) ≤ Prof.span PH + 1 := by omega
  have hwlt : χ.ω.width < Prof.span PH := by omega
  have hMp : span χ.D * p + χ.ω.width = Prof.span PH := by omega
  have hI' := cap_initial_of_headLists PH hwlt hI
  have hT' := cap_terminal_of_headLists PH hwlt hMp hT
  have hbal := hbal_of_neutral hbase hZ1
  obtain ⟨e, he, hfl, -⟩ := native_pair_spanning_free PF PH hm hS hw0 hw ha cF cF' c0 cFa cFa' c0a
    cH cH' c0H cHa cHa' c0Ha hIp hIp' hIm hIm' hcorner hprod
    (mem_winSel_zero hw0H _) (mem_winSel_zero hw0H _) (mem_winSel_zero hw0H _)
    (mem_winSel_zero hw0H _) hbase hbal hI' hT'
  exact headDev_zero_of_native_window (properBoardPair PH) hw0H hwinH c0H cH cH' hbase
    (mem_winSel_zero hw0H _) (mem_winSel_zero hw0H _) hI' he hfl

/-- **`freeHead_dev_of_chart_twoMark` with `hprod` replaced by the zero corner of the turned
head.** -/
theorem freeHead_dev_of_chart_one_twoMark {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) {r : ℕ} (PF PH : Profile (r + 1))
    (hS : PF.schur = PH.schur) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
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
    (hZ1 : ∃ (Z : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
      (CZ IZ : Finset (Fin (w + 1))), IsPaddedInverse (mulMat w jtSeries) Z CZ IZ ∧
        (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s t' R Cb 1 1) :
    Cell.headDev (Prof.properPaddedInverse PH) p w t = 0 :=
  freeHead_dev_of_chart_twoMark hχ hF PF PH hS v hFeq hwid hat ht1 htM hw hbase hI hT cH cH' cHa
    cHa' hcorner (prodCondition_of_turned_corner_zero hχ hF PF PH hS v hFeq hwid hat ht1 htM hw
      cHa cHa' hcorner2) hZ1

/-- **Two-mark `native_pair_chart_free`**: `Cell.headDev = 0` at a doubly free head with a spanning
plain member, from the mate's legal mark \(\omega_K\) and `hprod`. -/
theorem native_pair_chart_free_twoMark {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) {r : ℕ} (PF PH : Profile (r + 1))
    (hS : PF.schur = PH.schur) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    {ωK : MarkedInner} (hωK : ωK.IsLegal) (hperK : ωK.period = (p : ℤ))
    (hwinK : WindowsAgree p ωK.E PH.cells)
    {t w a : ℕ} (hwid : χ.ω.width = w) (hwK : ωK.width = w) (hat : a = t * p)
    (ht1 : 1 ≤ t) (htM : t < span χ.D) (hw : 0 < w)
    (cH : IsCut (Prof.properPaddedInverse PH) a)
    (cH' : IsCut (Prof.properPaddedInverse PH) (a + (w + 1)))
    (cHa : IsCut (antiT (Prof.properPaddedInverse PH)) a)
    (cHa' : IsCut (antiT (Prof.properPaddedInverse PH)) (a + (w + 1)))
    (hcorner : blk (Prof.properPaddedInverse PH) a a (w + 1) 0 (Fin.last w) ≠ 0)
    (hprod : ProdCondition PH a w) :
    Cell.headDev (Prof.properPaddedInverse PH) p w t = 0 := by
  obtain ⟨cs, s, t', R, Cb, hbase, hI, hT, -, hZ1⟩ :=
    chart_neutral_data_twoMark hχ hF PF PH hS v hFeq hωK hperK hwinK hwid hwK ht1 htM
  exact freeHead_dev_of_chart_twoMark hχ hF PF PH hS v hFeq hwid hat ht1 htM hw hbase hI hT cH cH'
    cHa cHa' hcorner hprod hZ1

/-- **Two-mark `native_pair_chart_free_one`**: `k = 1` (turned head nonspanning). -/
theorem native_pair_chart_free_one_twoMark {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) {r : ℕ} (PF PH : Profile (r + 1))
    (hS : PF.schur = PH.schur) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    {ωK : MarkedInner} (hωK : ωK.IsLegal) (hperK : ωK.period = (p : ℤ))
    (hwinK : WindowsAgree p ωK.E PH.cells)
    {t w a : ℕ} (hwid : χ.ω.width = w) (hwK : ωK.width = w) (hat : a = t * p)
    (ht1 : 1 ≤ t) (htM : t < span χ.D) (hw : 0 < w)
    (cH : IsCut (Prof.properPaddedInverse PH) a)
    (cH' : IsCut (Prof.properPaddedInverse PH) (a + (w + 1)))
    (cHa : IsCut (antiT (Prof.properPaddedInverse PH)) a)
    (cHa' : IsCut (antiT (Prof.properPaddedInverse PH)) (a + (w + 1)))
    (hcorner : blk (Prof.properPaddedInverse PH) a a (w + 1) 0 (Fin.last w) ≠ 0)
    (hcorner2 : blk (antiT (Prof.properPaddedInverse PH)) a a (w + 1) 0 (Fin.last w) = 0) :
    Cell.headDev (Prof.properPaddedInverse PH) p w t = 0 := by
  obtain ⟨cs, s, t', R, Cb, hbase, hI, hT, -, hZ1⟩ :=
    chart_neutral_data_twoMark hχ hF PF PH hS v hFeq hωK hperK hwinK hwid hwK ht1 htM
  exact freeHead_dev_of_chart_one_twoMark hχ hF PF PH hS v hFeq hwid hat ht1 htM hw hbase hI hT
    cH cH' cHa cHa' hcorner hcorner2 hZ1

/-- **Two-mark `lem:native-pair` spanning deviation with both \(k = 1\) and \(k = 2\) discharged.**
Requires no `hprod` and no condition on the turned corner. -/
theorem native_pair_chart_free_prod_twoMark {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) {r : ℕ} (PF PH : Profile (r + 1))
    (hS : PF.schur = PH.schur) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    {ωK : MarkedInner} (hωK : ωK.IsLegal) (hperK : ωK.period = (p : ℤ))
    (hwinK : WindowsAgree p ωK.E PH.cells)
    {t w a : ℕ} (hwid : χ.ω.width = w) (hwK : ωK.width = w) (hat : a = t * p)
    (ht1 : 1 ≤ t) (htM : t < span χ.D) (hw : 0 < w)
    (cH : IsCut (Prof.properPaddedInverse PH) a)
    (cH' : IsCut (Prof.properPaddedInverse PH) (a + (w + 1)))
    (cHa : IsCut (antiT (Prof.properPaddedInverse PH)) a)
    (cHa' : IsCut (antiT (Prof.properPaddedInverse PH)) (a + (w + 1)))
    (hcorner : blk (Prof.properPaddedInverse PH) a a (w + 1) 0 (Fin.last w) ≠ 0) :
    Cell.headDev (Prof.properPaddedInverse PH) p w t = 0 := by
  by_cases hc2 : blk (antiT (Prof.properPaddedInverse PH)) a a (w + 1) 0 (Fin.last w) = 0
  · exact native_pair_chart_free_one_twoMark hχ hF PF PH hS v hFeq hωK hperK hwinK hwid hwK hat
      ht1 htM hw cH cH' cHa cHa' hcorner hc2
  · subst hwid hat
    obtain ⟨hspanF, -, hM, hp, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
    have hN : SkewGluing.span PF.cells = span χ.D * p + χ.ω.width := by
      rw [← SkewGluing.span_translate v, ← hFeq, hspanF]
    have hsp : Prof.span PF = span χ.D * p + χ.ω.width :=
      (Prof.span_cells (P := PF)).symm.trans hN
    have hm : Prof.span PH = Prof.span PF := by
      have := span_eq_of_cellSchur_eq PF.isConnectedSkew_cells PH.isConnectedSkew_cells
        (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
      rw [Prof.span_cells (P := PF), Prof.span_cells (P := PH)] at this
      exact this.symm
    have htp : t * p + p ≤ span χ.D * p := by
      have := Nat.mul_le_mul_right p (show t + 1 ≤ span χ.D by omega)
      rw [Nat.succ_mul] at this
      exact this
    have hwinH : t * p + (χ.ω.width + 1) ≤ Prof.span PH + 1 := by omega
    have hch : χ.IsChartOf PF.cells := Cell.isChartOf_cells hF PF v hFeq
    obtain ⟨M', hM'⟩ : ∃ M', span χ.D = M' + 1 := ⟨span χ.D - 1, by omega⟩
    have hN' : SkewGluing.span PF.cells = (M' + 1) * p + χ.ω.width := by rw [hN, hM']
    obtain ⟨⟨c0H, c0Ha⟩, -⟩ := Grid.chart_source_end_cuts_of_lt (P₁ := PF) (P₂ := PH) hS hχ.1 hch
      hχ.2 rfl hp (by omega) hwp hN'
    exact native_pair_chart_free_twoMark hχ hF PF PH hS v hFeq hωK hperK hwinK rfl hwK rfl ht1
      htM hw cH cH' cHa cHa' hcorner
      (prodCondition_of_spanning PH hw hwinH cH cH' cHa cHa' c0H c0Ha hcorner hc2)

end SkewRestorationClock.Compensation
