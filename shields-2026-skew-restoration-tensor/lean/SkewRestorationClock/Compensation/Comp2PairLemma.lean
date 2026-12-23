/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairLemma.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2PairResidue
import SkewRestorationClock.Compensation.Comp2PairExact

/-!
# `lem:native-pair` on a chart source, in the paper's form

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`).

`lem_native_pair_chart` states the lemma on the proper boards of a Schur mate `PH` of a chart source
(profile `PF`, pitch `p`, width `w`, outer `D`) at an internal head `t`, `a = t p`, whose mirror
window is a free square in the mate (the free square and its mirror are cut in both readings of
the mate).  There is a base `(cs, s, t', R, Cb)` of the cap table of the mate such that:

* first sentence: if the plain head has a nonzero corner (a spanning member), the plain head and the
  turned head are native: their window flags are those of a neutral choice
  `slotHead cs s t' R Cb e e` and every gauged head is that of any padded inverse with those flags;
* third sentence: if both corners of the mate vanish and `Z` is a neutral choice of zero corner, the
  projection blocks of the two readings are `A + X` and `B - X`, with `A` the projection of `Z` and
  `B` that of its turn in the actual gauges, and `X[0, w] = 0`.

Inputs: the windows of the mark of the chart against the mate (`hwinE`, `lem:windows`) and, when
both readings span, the product condition `hprod` (`ProdCondition`).  The second sentence (one of the two
native choices is nonspanning) enters through the neutral choice `Z` of the third sentence; its
algebra is `not_both_native_spanning_boards`.

Sorry-free.
-/

open scoped Matrix BigOperators

namespace SkewRestorationClock.Compensation

open Polynomial PowerSeries SkewRestorationClock.Operators SkewAreaInduction
  SkewRestorationClock.Ribbon SkewGluing SkewRestorationClock.Words SkewRestorationClock.Probes
  SkewRestorationClock.Windows SkewRestorationClock.Grid

/-- **The window `[a, a + w]` fits in the mate.** -/
theorem window_le_span_of_chart {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) {r : ℕ} (PF PH : Profile (r + 1)) (hS : PF.schur = PH.schur)
    (v : ℤ × ℤ) (hFeq : F = translate v PF.cells) {t w a : ℕ} (hwid : χ.ω.width = w)
    (hat : a = t * p) (htM : t < span χ.D) : a + (w + 1) ≤ Prof.span PH + 1 := by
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
  subst hat hwid
  omega

/-- **`lem:native-pair` on a chart source.**  See the module docstring. -/
theorem lem_native_pair_chart {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) {r : ℕ} (PF PH : Profile (r + 1)) (hS : PF.schur = PH.schur)
    (v : ℤ × ℤ) (hFeq : F = translate v PF.cells) (hwinE : WindowsAgree p χ.ω.E PH.cells)
    {t w a : ℕ} (hwid : χ.ω.width = w) (hat : a = t * p) (ht1 : 1 ≤ t) (htM : t < span χ.D)
    (hw : 0 < w)
    (cH : IsCut (Prof.properPaddedInverse PH) a)
    (cH' : IsCut (Prof.properPaddedInverse PH) (a + (w + 1)))
    (cHa : IsCut (antiT (Prof.properPaddedInverse PH)) a)
    (cHa' : IsCut (antiT (Prof.properPaddedInverse PH)) (a + (w + 1)))
    (hprod : blk (Prof.properPaddedInverse PH) a a (w + 1) 0 (Fin.last w) ≠ 0 →
      blk (antiT (Prof.properPaddedInverse PH)) a a (w + 1) 0 (Fin.last w) ≠ 0 →
      ProdCondition PH a w) :
    ∃ (cs : SkewGluing.AttachCase) (s t' : ℕ) (R Cb : Finset ℕ), IsBase cs s t' R Cb ∧
      (blk (Prof.properPaddedInverse PH) a a (w + 1) 0 (Fin.last w) ≠ 0 →
        (∃ e : ℤ, (e = 0 ∨ e = 1) ∧
          ((winSel a w (window_le_span_of_chart hχ hF PF PH hS v hFeq hwid hat htM)
              (properBoardPair PH).I).image Fin.val,
            (winSel a w (window_le_span_of_chart hχ hF PF PH hS v hFeq hwid hat htM)
              (properBoardPair PH).C).image Fin.val) = slotHead cs s t' R Cb e e ∧
          ∀ (Ln : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
            (Cn In : Finset (Fin (w + 1))),
            IsPaddedInverse (mulMat w jtSeries) Ln Cn In →
            In.image Fin.val = (slotHead cs s t' R Cb e e).1 →
            Cn.image Fin.val = (slotHead cs s t' R Cb e e).2 →
            blk (Prof.properPaddedInverse PH) a a (w + 1) = Ln ∧ ∀ g : PhysicalCoframeField⟦X⟧,
              gaugedHead jtSeries g (blk (Prof.properPaddedInverse PH) a a (w + 1)) =
                gaugedHead jtSeries g Ln) ∧
        ∃ e' : ℤ, (e' = 0 ∨ e' = 1) ∧
          ∀ (Zn : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
            (Cn In : Finset (Fin (w + 1))),
            IsPaddedInverse (mulMat w jtSeries) Zn Cn In →
            (In.image Fin.val, Cn.image Fin.val) = slotHead cs s t' R Cb e' e' →
            blk (antiT (Prof.properPaddedInverse PH)) a a (w + 1) = antiT Zn ∧
              ∀ g : PhysicalCoframeField⟦X⟧,
                gaugedHead jtSeries g (blk (antiT (Prof.properPaddedInverse PH)) a a (w + 1)) =
                  gaugedHead jtSeries g (antiT Zn)) ∧
      (∀ {x : ℤ}, (x = 0 ∨ x = 1) →
        ∀ {Z : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
          {CZ IZ : Finset (Fin (w + 1))},
          IsPaddedInverse (mulMat w jtSeries) Z CZ IZ →
          (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s t' R Cb x x →
          Z 0 (Fin.last w) = 0 →
          blk (Prof.properPaddedInverse PH) a a (w + 1) 0 (Fin.last w) = 0 →
          blk (antiT (Prof.properPaddedInverse PH)) a a (w + 1) 0 (Fin.last w) = 0 →
          ∃ Xm : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField,
            blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) a a (w + 1) =
                twoSided w (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) Z *
                  mulMat w jtSeries + Xm ∧
              blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries) a a
                  (w + 1) =
                twoSided w (unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
                    (antiT Z) * mulMat w jtSeries - Xm ∧
              Xm 0 (Fin.last w) = 0) := by
  classical
  obtain ⟨hwin, cs, s, t', R, Cb, hbase, hI, hT, hZ0, hZ1⟩ :=
    chart_neutral_data hχ hF PF PH hS v hFeq hwinE hwid ht1 htM
  refine ⟨cs, s, t', R, Cb, hbase, ?_, ?_⟩
  all_goals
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
    subst hwid hat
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
    have hpF : p ≤ SkewGluing.span PF.cells := by omega
    have hpH : p ≤ SkewGluing.span PH.cells := by
      have e1 : SkewGluing.span PH.cells = SkewGluing.span PF.cells :=
        (Prof.span_cells (P := PH)).trans (hm.trans (Prof.span_cells (P := PF)).symm)
      rw [e1]; exact hpF
    obtain ⟨hini, hterm⟩ := words_eq_of_windowsAgree PF.isConnectedSkew_cells
      PH.isConnectedSkew_cells hwp hpF hpH hwin
    rw [Prof.span_cells (P := PF), Prof.span_cells (P := PH)] at hterm
    obtain ⟨hF0, hF0t⟩ := first_window_blocks_eq_of_words PF PH hm (w := χ.ω.width) (by omega)
      c0 c0a c0H c0Ha hini hterm
    have hw0H : 0 + (χ.ω.width + 1) ≤ Prof.span PH + 1 := by omega
    have hwlt : χ.ω.width < Prof.span PH := by omega
    have hMp : span χ.D * p + χ.ω.width = Prof.span PH := by omega
    have hI' := cap_initial_of_headLists PH hwlt hI
    have hT' := cap_terminal_of_headLists PH hwlt hMp hT
    have hbal := hbal_of_neutral hbase hZ1
  · intro hcorner
    exact native_pair_both_free PF PH hm hS hw0 hw ha cF cF' c0 cFa cFa' c0a
      cH cH' c0H cHa cHa' c0Ha hIp hIp' hIm hIm' hcorner
      (by
        by_cases hc2 : blk (antiT (Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
            (Fin.last χ.ω.width) = 0
        · exact prodCondition_of_turned_corner_zero hχ hF PF PH hS v hFeq rfl rfl ht1 htM hw cHa
            cHa' hc2
        · exact hprod hcorner hc2)
      hF0 hF0t
      (mem_winSel_zero hw0H _) (mem_winSel_zero hw0H _) (mem_winSel_zero hw0H _)
      (mem_winSel_zero hw0H _) hbase hbal hI' hT' hZ0 hZ1
  · intro x hx Z CZ IZ hZ hflZ hZc hH1c hH2c
    exact native_pair_exact_projections PF PH hm hS hw0 ha cF cF' c0 cFa cFa' c0a
      cH cH' c0H cHa cHa' c0Ha hIp hIp' hIm hIm' hF0 hF0t
      (mem_winSel_zero hw0H _) (mem_winSel_zero hw0H _) (mem_winSel_zero hw0H _)
      (mem_winSel_zero hw0H _) hbase hI' hT' hx hZ hflZ hZc hH1c hH2c

end SkewRestorationClock.Compensation
