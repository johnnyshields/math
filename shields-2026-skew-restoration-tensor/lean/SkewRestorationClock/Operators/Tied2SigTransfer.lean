/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2SigTransfer.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2InclSig

/-!
# The signature of the source at every internal head

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, nonspanning heads and `lem:tied`): "On the source all these heads are then one neutral
choice and its turn in the other direction" and "In each source read the leading interval is stationary
at sites `1, …, M`".

`tied_sig_transfer`: the heights `1` of the source word at `j p + d` and `j p + (w - d - 1)`, the nonzero
equal corners of the source window blocks `[j p, j p + d]` of both readings, hold at every internal head
`j` once they hold at one internal head `t`: the source heads are one neutral choice
(`source_heads_eq_of_nospan`), the heights follow along the neutral heads (`tied_chart_facts`) and the
source windows at `t` and `j` have equal selections (`lead_sel_eq`), hence equal blocks
(`blk_eq_of_winSel`).  `tied_sig_hsep` is the first half of `lem_tied_chart_incl_sig`: `2 d + 1 ≤ w` and
the cuts of the mate.  `lem_tied_chart_incl_sig_all` states the tied case once, at the paper's uniform
case: the four inclusions at every internal head `j`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Ribbon.Homog

/-- **`2 d + 1 ≤ w` and the cuts of the mate from the source signature.** -/
theorem tied_sig_hsep {F : Diagram} {χ : Chart} {p : ℕ}
    (hchart : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {t d : ℕ} (ht1 : 1 ≤ t)
    (ht : t < span χ.D) (hd0 : 0 < d) (hdle : d ≤ χ.ω.width)
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0)
    (hsigH : heightB PF.cells (t * p + d) = 1 ∧
      heightB PF.cells (Prof.span PF - (t * p + (d + 1))) = 1)
    (hsa : blk (Prof.properPaddedInverse PF) (t * p) (t * p) (d + 1) 0 (Fin.last d) ≠ 0)
    (hsb : blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (d + 1) 0 (Fin.last d) ≠ 0)
    (hcolor : blk (Prof.properPaddedInverse PF) (t * p) (t * p) (d + 1) 0 (Fin.last d) =
      blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (d + 1) 0 (Fin.last d)) :
    2 * d + 1 ≤ χ.ω.width ∧ (IsCut (hm ▸ Prof.properPaddedInverse PH) (t * p + (d + 1)) ∧
      IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p + (d + 1))) := by
  have hw0' : 0 < χ.ω.width := by omega
  have hneutral := source_heads_eq_of_nospan hchart hF' hD PF PH v hFeq hS hm hw0' hnosp
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := hchart.span_data hF'
  have hFc : IsConnectedSkew F := by
    obtain ⟨t, rfl⟩ := hF'
    exact isConnectedSkew_translate t (hchart.1.2.2.2.isConnectedSkew_compose hchart.1.1)
  obtain ⟨-, -, -, -, hfacts⟩ := chart_facts hFc hchart.1 hF' hchart.2 rfl hp hM hwp hspanF
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  have hhF : ∀ k, k ≤ Prof.span PF → heightB PF.cells k = heightB F k := by
    intro k hk
    rw [hFeq, heightB_translate PF.isConnectedSkew_cells v (by
      unfold Prof.span at hk; rw [Prof.span_cells]; exact hk)]
  have h1 : ∀ j, j < span χ.D → heightB PF.cells (j * p + χ.ω.width) = 1 := by
    intro j hj
    obtain ⟨e1, -, -⟩ := hfacts j hj
    rw [hhF _ (by
      have := Nat.mul_le_mul_right p (show j + 1 ≤ span χ.D by omega)
      nlinarith), ← e1]
    exact hD.2 j hj
  have h2 : ∀ j, j < span χ.D → heightB PF.cells ((j + 1) * p - 1) = 1 := by
    intro j hj
    obtain ⟨e1, e2, -⟩ := hfacts j hj
    rw [hhF _ (by
      have := Nat.mul_le_mul_right p (show j + 1 ≤ span χ.D by omega)
      omega), ← e2, ← e1]
    exact hD.2 j hj
  have hB := PF.isConnectedSkew_cells
  have hcw := closedWord_wordX_wordY hB
  have hN' : SkewGluing.span PF.cells = span χ.D * p + χ.ω.width := by
    rw [Prof.span_cells]; exact hspanP
  have hbin : ∀ k, k ≤ span χ.D * p + χ.ω.width →
      (wordX PF.cells k = 0 ∨ wordX PF.cells k = 1) ∧ (wordY PF.cells k = 0 ∨ wordY PF.cells k = 1) :=
    fun k hk => hcw.binary_le (by rw [hN']; exact hk)
  have hpos : ∀ k, k < span χ.D * p + χ.ω.width →
      0 < wordHeight (wordX PF.cells) (wordY PF.cells) k :=
    fun k hk => hcw.height_pos k (by rw [hN']; exact hk)
  have htp : t * p ≤ span χ.D * p := Nat.mul_le_mul_right p ht.le
  have hMt : (t + 1) * p ≤ span χ.D * p := Nat.mul_le_mul_right p ht
  have hMt1 : (t + 1) * p = t * p + p := by ring
  have hbound : t * p + (d + 1) ≤ Prof.span PF + 1 := by omega
  have hq : t * p + (d + 1) ≤ Prof.span PF := by omega
  have hpos1 : 1 ≤ t * p := Nat.mul_pos ht1 (by omega)
  have hcutM := mate_cuts_of_source_heights PF PH hS hm hq hsigH.1 hsigH.2
  have wct : WinCuts PF PH hm (t * p) (t * p + (d + 1)) := by
    refine winCuts_of_heights PF PH hS hm (Or.inr ⟨hpos1, by omega, ?_, ?_⟩)
      ⟨by omega, by omega, ?_, ?_⟩
    · have := h2 (t - 1) (by omega)
      have e : (t - 1 + 1) * p = t * p := by congr 1; omega
      rwa [e] at this
    · have hMi : span χ.D * p = t * p + (span χ.D - t) * p := by
        rw [← add_mul]; congr 1; omega
      have e : Prof.span PF - t * p = (span χ.D - t) * p + χ.ω.width := by omega
      rw [e]; exact h1 (span χ.D - t) (by omega)
    · simpa [Nat.add_assoc] using hsigH.1
    · exact hsigH.2
  obtain ⟨hct, hctm, hcct⟩ := tied_mate_corners PF PH hS hm hd0 hbound wct hsa hsb hcolor
  have hspanp : ∀ (hw : t * p + (d + 1) ≤ Prof.span PF + 1) (CH IH : Finset (Fin (Prof.span PF + 1))),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (0 : Fin (d + 1)) ∈ winSel (t * p) d hw CH ∧ Fin.last d ∈ winSel (t * p) d hw IH ∧
        NoStart (winSel (t * p) d hw CH) (winSel (t * p) d hw IH) :=
    fun hw => tied_hspan_of_corner PF PH hm hd0 hw wct.2.1 wct.2.2.1 hct
  have hspanm : ∀ (hw : t * p + (d + 1) ≤ Prof.span PF + 1) (CH' IH' : Finset (Fin (Prof.span PF + 1))),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (antiT (hm ▸ Prof.properPaddedInverse PH))
        CH' IH' →
      (0 : Fin (d + 1)) ∈ winSel (t * p) d hw CH' ∧ Fin.last d ∈ winSel (t * p) d hw IH' ∧
        NoStart (winSel (t * p) d hw CH') (winSel (t * p) d hw IH') :=
    fun hw => tied_hspan_of_corner_minus PF PH hm hd0 hw wct.2.2.2.1 wct.2.2.2.2 hctm
  have hw' : 2 * d + 1 ≤ χ.ω.width :=
    tied_hsep hchart hF' hD PF PH v hFeq hS hm ht1 ht hd0 hdle hnosp hcutM hspanp hspanm
  exact ⟨hw', hcutM⟩

/-- **The signature of the source at one internal head is the signature at every internal head.** -/
theorem tied_sig_transfer {F : Diagram} {χ : Chart} {p : ℕ}
    (hchart : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {t d : ℕ} (ht1 : 1 ≤ t)
    (ht : t < span χ.D) (hd0 : 0 < d) (hdle : d ≤ χ.ω.width)
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0)
    (hsigH : heightB PF.cells (t * p + d) = 1 ∧
      heightB PF.cells (Prof.span PF - (t * p + (d + 1))) = 1)
    (hsa : blk (Prof.properPaddedInverse PF) (t * p) (t * p) (d + 1) 0 (Fin.last d) ≠ 0)
    (hsb : blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (d + 1) 0 (Fin.last d) ≠ 0)
    (hcolor : blk (Prof.properPaddedInverse PF) (t * p) (t * p) (d + 1) 0 (Fin.last d) =
      blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (d + 1) 0 (Fin.last d)) :
    ∀ j, 1 ≤ j → j < span χ.D →
      (heightB PF.cells (j * p + d) = 1 ∧
        heightB PF.cells (Prof.span PF - (j * p + (d + 1))) = 1) ∧
      blk (Prof.properPaddedInverse PF) (j * p) (j * p) (d + 1) 0 (Fin.last d) ≠ 0 ∧
      blk (antiT (Prof.properPaddedInverse PF)) (j * p) (j * p) (d + 1) 0 (Fin.last d) ≠ 0 ∧
      blk (Prof.properPaddedInverse PF) (j * p) (j * p) (d + 1) 0 (Fin.last d) =
        blk (antiT (Prof.properPaddedInverse PF)) (j * p) (j * p) (d + 1) 0 (Fin.last d) := by
  obtain ⟨hw', hcutM⟩ := tied_sig_hsep hchart hF' hD PF PH v hFeq hS hm ht1 ht hd0 hdle hnosp hsigH hsa hsb hcolor
  have hdw : d + 1 ≤ χ.ω.width := by omega
  obtain ⟨hspanP, h1, h2, hall, hneutral, hLM, hL0⟩ := tied_chart_facts hchart hF' hD PF PH v hFeq hS
    hm ht1 ht hd0 hw' hnosp hcutM
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := hchart.span_data hF'
  have hp1 : 1 ≤ p := by omega
  have hMp : ∀ i, i ≤ span χ.D → i * p ≤ span χ.D * p := fun i hi => Nat.mul_le_mul_right p hi
  have hF := Prof.isPaddedInverse_properPaddedInverse PF
  obtain ⟨hF', h0F', -⟩ := board_antiT hF (Prof.properPadded_zero_notMem PF)
    (Prof.properPadded_last_notMem PF)
  intro j hj1 hjM
  have hwj : j * p + (d + 1) ≤ Prof.span PF + 1 := by have := hMp j hjM.le; omega
  have hwt : t * p + (d + 1) ≤ Prof.span PF + 1 := by have := hMp t ht.le; omega
  have wcj := winCuts_lead PF PH hS hm hp1 hspanP hdw hj1 hjM.le h1 h2 hall
  have wct := winCuts_lead PF PH hS hm hp1 hspanP hdw ht1 ht.le h1 h2 hall
  obtain ⟨⟨f1, f2, f3, f4⟩, -⟩ := id wct
  obtain ⟨⟨g1, g2, g3, g4⟩, -⟩ := id wcj
  obtain ⟨sC, sI, sCt, sIt⟩ := lead_sel_eq PF hspanP hw' ht1 ht.le hj1 hjM.le hneutral hLM hL0 hp1 hwt
    hwj _ _ rfl rfl
  have eA : blk (Prof.properPaddedInverse PF) (t * p) (t * p) (d + 1) =
      blk (Prof.properPaddedInverse PF) (j * p) (j * p) (d + 1) :=
    blk_eq_of_winSel hF hwt hwj f1 f2 g1 g2 sC sI
  have eB : blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (d + 1) =
      blk (antiT (Prof.properPaddedInverse PF)) (j * p) (j * p) (d + 1) :=
    blk_eq_of_winSel hF' hwt hwj f3 f4 g3 g4 sIt sCt
  have cA := congrFun (congrFun eA 0) (Fin.last d)
  have cB := congrFun (congrFun eB 0) (Fin.last d)
  have hMi : (span χ.D - j) * p + j * p = span χ.D * p := by
    rw [← Nat.add_mul]; congr 1; omega
  refine ⟨⟨(hall j hjM.le).1, ?_⟩, by rw [← cA]; exact hsa, by rw [← cB]; exact hsb, ?_⟩
  · have e : Prof.span PF - (j * p + (d + 1)) = (span χ.D - j) * p + (χ.ω.width - d - 1) := by
      rw [hspanP]; omega
    rw [e]; exact (hall (span χ.D - j) (by omega)).2
  · rw [← cA, ← cB]; exact hcolor

/-- **`lem:tied` at every internal head from the signature at one head.** -/
theorem lem_tied_chart_incl_sig_all {F : Diagram} {χ : Chart} {p : ℕ}
    (hchart : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {t d : ℕ} (ht1 : 1 ≤ t)
    (ht : t < span χ.D) (hd0 : 0 < d) (hdle : d ≤ χ.ω.width)
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0)
    (hsigH : heightB PF.cells (t * p + d) = 1 ∧
      heightB PF.cells (Prof.span PF - (t * p + (d + 1))) = 1)
    (hsa : blk (Prof.properPaddedInverse PF) (t * p) (t * p) (d + 1) 0 (Fin.last d) ≠ 0)
    (hsb : blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (d + 1) 0 (Fin.last d) ≠ 0)
    (hcolor : blk (Prof.properPaddedInverse PF) (t * p) (t * p) (d + 1) 0 (Fin.last d) =
      blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (d + 1) 0 (Fin.last d)) :
    ∀ j, 1 ≤ j → j < span χ.D →
      ∃ CH IH : Finset (Fin (Prof.span PF + 1)),
        IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH ∧
        ∀ (hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span PF + 1)
          (hws : j * p + (χ.ω.width + 1) ≤ Prof.span PF + 1),
          Incl χ.ω.width (j * p) hw0 hws CH IH ∧
            Incl χ.ω.width (j * p) hw0 hws (IH.map Fin.revPerm.toEmbedding)
              (CH.map Fin.revPerm.toEmbedding) := by
  intro j hj1 hjM
  obtain ⟨hsj, hsaj, hsbj, hcj⟩ := tied_sig_transfer hchart hF' hD PF PH v hFeq hS hm ht1 ht hd0 hdle hnosp hsigH hsa hsb hcolor j hj1 hjM
  exact lem_tied_chart_incl_sig hchart hF' hD PF PH v hFeq hS hm hj1 hjM hd0 hdle hnosp hsj hsaj hsbj hcj

end SkewRestorationClock.Operators
