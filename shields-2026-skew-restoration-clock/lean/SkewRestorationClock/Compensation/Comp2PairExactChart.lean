/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Compensation.Comp2PairSentence2

/-!
# `lem:native-pair`, third sentence on a chart source, with the neutral choice supplied

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`): "With this choice for `A, B`, each unreturned doubly free pair has exact
projections `A + X_i`, `B - X_i`, with `X_i[0, w] = 0`."

`lem_native_pair_chart_exact`: at a doubly free head of a Schur mate of a chart source whose two
corners vanish, one of the two neutral padded inverses of the cap table has corner zero (by
`not_both_native_spanning_actual`, the second sentence), and with that choice the projection blocks of
the two readings are `A + X` and `B - X`, `X[0, w] = 0` (`native_pair_exact_projections`).

Sorry-free.
-/

open scoped Matrix BigOperators

namespace SkewRestorationClock.Compensation

open Polynomial PowerSeries SkewRestorationClock.Operators SkewAreaInduction
  SkewRestorationClock.Ribbon SkewGluing SkewRestorationClock.Words SkewRestorationClock.Probes
  SkewRestorationClock.Windows SkewRestorationClock.Grid

theorem lem_native_pair_chart_exact {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) {r : ℕ} (PF PH : Profile (r + 1)) (hS : PF.schur = PH.schur)
    (v : ℤ × ℤ) (hFeq : F = translate v PF.cells) (hwinE : WindowsAgree p χ.ω.E PH.cells)
    {t w a : ℕ} (hwid : χ.ω.width = w) (hat : a = t * p) (ht1 : 1 ≤ t) (htM : t < span χ.D)
    (hw : 0 < w)
    (cH : IsCut (Prof.properPaddedInverse PH) a)
    (cH' : IsCut (Prof.properPaddedInverse PH) (a + (w + 1)))
    (cHa : IsCut (antiT (Prof.properPaddedInverse PH)) a)
    (cHa' : IsCut (antiT (Prof.properPaddedInverse PH)) (a + (w + 1)))
    (hz1 : blk (Prof.properPaddedInverse PH) a a (w + 1) 0 (Fin.last w) = 0)
    (hz2 : blk (antiT (Prof.properPaddedInverse PH)) a a (w + 1) 0 (Fin.last w) = 0) :
    ∃ (cs : SkewGluing.AttachCase) (s t' : ℕ) (R Cb : Finset ℕ), IsBase cs s t' R Cb ∧
      ∃ x : ℤ, (x = 0 ∨ x = 1) ∧
        ∃ (Z : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
          (CZ IZ : Finset (Fin (w + 1))),
          IsPaddedInverse (mulMat w jtSeries) Z CZ IZ ∧
          (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s t' R Cb x x ∧
          Z 0 (Fin.last w) = 0 ∧
          ∃ Xm : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField,
            blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) a a (w + 1) =
                twoSided w (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) Z *
                  mulMat w jtSeries + Xm ∧
              blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries) a a
                  (w + 1) =
                twoSided w (unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
                    (antiT Z) * mulMat w jtSeries - Xm ∧
              Xm 0 (Fin.last w) = 0 := by
  classical
  obtain ⟨hwin, cs, s, t', R, Cb, hbase, hI, hT, hZ0ex, hZ1ex⟩ :=
    chart_neutral_data hχ hF PF PH hS v hFeq hwinE hwid ht1 htM
  obtain ⟨Z0, CZ0, IZ0, hZ0', hf0⟩ := hZ0ex
  obtain ⟨Z1, CZ1, IZ1, hZ1', hf1⟩ := hZ1ex
  refine ⟨cs, s, t', R, Cb, hbase, ?_⟩
  subst hwid hat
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
  have hbal := hbal_of_neutral hbase ⟨Z1, CZ1, IZ1, hZ1', hf1⟩
  have hUne : PowerSeries.constantCoeff (unitU (Prof.span PH) (Prof.properPaddedInverse PH)
      jtSeries) = 1 := unitU_const (properBoardPair PH).hL (properBoardPair PH).h0
  have hU'ne : PowerSeries.constantCoeff (unitU (Prof.span PH)
      (antiT (Prof.properPaddedInverse PH)) jtSeries) = 1 :=
    unitU_const (properBoardPair PH).turn.hL (properBoardPair PH).turn.h0
  have hX0 := paired_sum_cross PF PH hm hS hw0 ha cF cF' c0 cFa cFa' c0a cH cH' c0H cHa cHa' c0Ha
    hIp hIp' hIm hIm' hF0 hF0t (mem_winSel_zero hw0H _) (mem_winSel_zero hw0H _)
    (mem_winSel_zero hw0H _) (mem_winSel_zero hw0H _) hbase hI' hT' (x := 0) (Or.inl rfl) hZ0' hf0
  have hX1 := paired_sum_cross PF PH hm hS hw0 ha cF cF' c0 cFa cFa' c0a cH cH' c0H cHa cHa' c0Ha
    hIp hIp' hIm hIm' hF0 hF0t (mem_winSel_zero hw0H _) (mem_winSel_zero hw0H _)
    (mem_winSel_zero hw0H _) (mem_winSel_zero hw0H _) hbase hI' hT' (x := 1) (Or.inr rfl) hZ1' hf1
  obtain ⟨e0, he0⟩ := hX0
  obtain ⟨e1, he1⟩ := hX1
  have hH1 := isPaddedInverse_blk (properBoardPair PH).hL hwinH cH cH'
  have hH2 := isPaddedInverse_blk (properBoardPair PH).turn.hL hwinH cHa cHa'
  set U := unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries with hUdef
  set U' := unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries with hU'def
  have hUn : PowerSeries.constantCoeff U ≠ 0 := by rw [hUne]; exact one_ne_zero
  have hU'n : PowerSeries.constantCoeff U' ≠ 0 := by rw [hU'ne]; exact one_ne_zero
  have hrel : ∀ (Z : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) PhysicalCoframeField) (e : PhysicalCoframeField),
      kBlock χ.ω.width U U' (blk (Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1)) +
        kBlock χ.ω.width U' U (blk (antiT (Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1)) =
      kBlock χ.ω.width U U' Z + kBlock χ.ω.width U' U (antiT Z) + e • cornerUnit χ.ω.width →
      gaugedHead jtSeries U (blk (Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1)) +
        gaugedHead jtSeries U' (blk (antiT (Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1)) =
      (gaugedHead jtSeries U Z + gaugedHead jtSeries U' (antiT Z)) +
        e • (cornerUnit χ.ω.width * mulMat χ.ω.width (jtSeries * U * U')) := by
    intro Z e h
    rw [gaugedHead_eq_kBlock_mul U U' hU'n, gaugedHead_eq_kBlock_mul U' U hUn,
      gaugedHead_eq_kBlock_mul U U' hU'n, gaugedHead_eq_kBlock_mul U' U hUn,
      show jtSeries * U' * U = jtSeries * U * U' by ring, ← Matrix.add_mul, h, Matrix.add_mul,
      Matrix.add_mul, Matrix.smul_mul]
  by_cases c0z : Z0 0 (Fin.last χ.ω.width) = 0
  · exact ⟨0, Or.inl rfl, Z0, CZ0, IZ0, hZ0', hf0, c0z, native_pair_exact_projections PF PH hm hS hw0
      ha cF cF' c0 cFa cFa' c0a cH cH' c0H cHa cHa' c0Ha hIp hIp' hIm hIm' hF0 hF0t
      (mem_winSel_zero hw0H _) (mem_winSel_zero hw0H _) (mem_winSel_zero hw0H _)
      (mem_winSel_zero hw0H _) hbase hI' hT' (Or.inl rfl) hZ0' hf0 c0z hz1 hz2⟩
  by_cases c1z : Z1 0 (Fin.last χ.ω.width) = 0
  · exact ⟨1, Or.inr rfl, Z1, CZ1, IZ1, hZ1', hf1, c1z, native_pair_exact_projections PF PH hm hS hw0
      ha cF cF' c0 cFa cFa' c0a cH cH' c0H cHa cHa' c0Ha hIp hIp' hIm hIm' hF0 hF0t
      (mem_winSel_zero hw0H _) (mem_winSel_zero hw0H _) (mem_winSel_zero hw0H _)
      (mem_winSel_zero hw0H _) hbase hI' hT' (Or.inr rfl) hZ1' hf1 c1z hz1 hz2⟩
  exfalso
  refine not_both_native_spanning_actual hw hbase hZ0' hf0 c0z hZ1' hf1 c1z hUne hU'ne hH1 hH2 hz1
    hz2 (cornerUnit χ.ω.width * mulMat χ.ω.width (jtSeries * U * U')) ?_ e0 e1 (hrel Z0 e0 he0)
    (hrel Z1 e1 he1)
  rw [cornerUnit_mul_corner]
  simp [hUne, hU'ne, constantCoeff_jtSeries]

end SkewRestorationClock.Compensation
