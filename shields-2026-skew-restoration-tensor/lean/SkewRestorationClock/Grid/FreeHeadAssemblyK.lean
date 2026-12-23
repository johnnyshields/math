/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeHeadAssemblyK.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeHeadLineChart
import SkewRestorationClock.Grid.CoveredTurnedFinalK
import SkewRestorationClock.Grid.FreeActionGriddedS
import SkewRestorationClock.Grid.FreeActionNativeRows
import SkewRestorationClock.Grid.FreeCutsCalibrated
import SkewRestorationClock.Compensation.Comp2HeadDevFree
import SkewRestorationClock.Grid.TwoMarkGlue
import SkewRestorationClock.Grid.TwoMarkRunGeometry

/-!
# Free heads of a chart mate

The free cuts and the width-zero case use strict area induction. At the special heads of
`lem:free-action` we separate agreement on `R₀` from the positive-row equality needed for a
neutral list. Neither statement uses an induction hypothesis at the area of the parent.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Domino SkewRestorationClock.Compensation
  SkewRestorationClock.Cell PowerSeries Matrix

section Predicates

/-- Native action on `R_0` at head `j` of `PH` with respect to the cap table `(cs, s, t, R, C)`. -/
def NativeActionAt {r : ℕ} (PH : Profile (r + 1)) (p w M j : ℕ) (cs : AttachCase)
    (s t : ℕ) (R C : Finset ℕ) : Prop :=
  ∀ L₀ : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField,
    IsPaddedInverse (mulMat w jtSeries) L₀
      (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ (slotHead cs s t R C 0 0).2)
      (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ (slotHead cs s t R C 0 0).1) →
    ∀ x, rhoRow w (jtSeries *
        unitU w (Operators.blk (Prof.properPaddedInverse PH) 0 0 (w + 1)) jtSeries *
        unitU w (antiT (Operators.blk (Prof.properPaddedInverse PH) (M * p) (M * p) (w + 1)))
          jtSeries) ⬝ᵥ x = 0 →
      projOpOf (Operators.blk (Prof.properPaddedInverse PH) (j * p) (j * p) (w + 1)) jtSeries
        (unitU w (Operators.blk (Prof.properPaddedInverse PH) 0 0 (w + 1)) jtSeries) *ᵥ x =
      projOpOf L₀ jtSeries
        (unitU w (Operators.blk (Prof.properPaddedInverse PH) 0 0 (w + 1)) jtSeries) *ᵥ x

/-- Head `j` of `PH` has both free cuts, vanishing row-deleted deviation, and native action on `R_0`. -/
def FreeHeadAt {r : ℕ} (PH : Profile (r + 1)) (p w M j : ℕ) : Prop :=
  IsCut (Prof.properPaddedInverse PH) (j * p) ∧
  IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) ∧
  Cell.headDev (Prof.properPaddedInverse PH) p w j = 0 ∧
  ∀ (cs : AttachCase) (s t : ℕ) (R C : Finset ℕ), IsBase cs s t R C →
    headLists (wordX PH.cells) (wordY PH.cells) p w 0 = slotHead cs s t R C 0 1 →
    headLists (wordX PH.cells) (wordY PH.cells) p w M = slotHead cs s t R C 1 0 →
    NativeActionAt PH p w M j cs s t R C

/-- Both corners at the doubly free index `j` vanish. -/
def BothCornersZeroAt {r : ℕ} (PH : Profile (r + 1)) (p w j : ℕ) : Prop :=
  Operators.blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
      (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0 ∧
  Operators.blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
      (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0

end Predicates

section WidthZeroAndCuts

/-- **At `w = 0`**, every free head has trivial `R_0` action (since `R_0 = {0}`). -/
theorem nativeActionAt_w0 {r p M j : ℕ} (PH : Profile (r + 1)) (hp : 0 < p) (hM : 2 ≤ M)
    (hsp : Prof.span PH = M * p + 0)
    (hcut1 : IsCut (Prof.properPaddedInverse PH) 1)
    (hcut2 : IsCut (Prof.properPaddedInverse PH) (M * p))
    (cs : AttachCase) (s t : ℕ) (R C : Finset ℕ) :
    NativeActionAt PH p 0 M j cs s t R C := by
  intro L₀ _ x hx
  have hL := Prof.isPaddedInverse_properPaddedInverse PH
  have hw0 : 0 + (0 + 1) ≤ Prof.span PH + 1 := by omega
  have hwM : M * p + (0 + 1) ≤ Prof.span PH + 1 := by omega
  have hA := isPaddedInverse_blk hL hw0 (Cell.isCut_zero _) (by simpa using hcut1)
  have h0A : (0 : Fin 1) ∉ Finset.univ.filter fun c : Fin 1 =>
      winEmb 0 0 hw0 c ∈ Finset.univ.image (Prof.properCol PH) :=
    zero_notMem_winSel_cols PH hw0
  have hcutM : IsCut (Prof.properPaddedInverse PH) (M * p + (0 + 1)) := by
    rw [show M * p + (0 + 1) = Prof.span PH + 1 by omega]
    exact Cell.isCut_top _
  have hB := isPaddedInverse_antiT (isPaddedInverse_blk hL hwM hcut2 hcutM)
  have h0B := (headLists_last_flags PH hwM hsp.symm (Nat.mul_pos (by omega) hp)).2.2
  have hU0 : constantCoeff (unitU 0 (Operators.blk (Prof.properPaddedInverse PH) 0 0 1) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hA.row_eq_zero 0 h0A)]; exact one_ne_zero
  have hU1 : constantCoeff (unitU 0 (antiT (Operators.blk (Prof.properPaddedInverse PH) (M * p)
      (M * p) 1)) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hB.row_eq_zero 0 h0B)]; exact one_ne_zero
  have hW : constantCoeff (jtSeries *
      unitU 0 (Operators.blk (Prof.properPaddedInverse PH) 0 0 1) jtSeries *
      unitU 0 (antiT (Operators.blk (Prof.properPaddedInverse PH) (M * p) (M * p) 1)) jtSeries) ≠ 0 := by
    rw [map_mul, map_mul, constantCoeff_jtSeries]
    exact mul_ne_zero (mul_ne_zero one_ne_zero hU0) hU1
  have hz : x 0 = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hW
    simpa only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, rhoRow,
      Fin.val_zero, Nat.sub_zero, coeff_zero_eq_constantCoeff_apply] using hx
  have hx0 : x = 0 := by
    funext i
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    simpa only [hi, Pi.zero_apply] using hz
  rw [hx0, Matrix.mulVec_zero, Matrix.mulVec_zero]

/-- **Every free head of a chart source's mate has both cuts of its free square.** -/
theorem freeHeadCuts_of_chart_mate {n : ℕ} (ih : ∀ m < n, Ribbon.ThmPitchAt m)
    {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F)
    (hn : F.card = n) (hD : ¬ IsRibbon χ.D) {H : Diagram} (hH : IsConnectedSkew H)
    (hS : cellSchur H = cellSchur F) {r : ℕ} (PH : Profile (r + 1)) {v : ℤ × ℤ}
    (hHv : H = translate v PH.cells)
    {ωK : MarkedInner} (hωK : ωK.IsLegal) (hperK : ωK.period = p)
    (hKspan : span ωK.E = p + χ.ω.width) (hKwin : WindowsAgree p ωK.E H)
    {j : ℕ} (hj1 : 1 ≤ j) (hjM : j < span χ.D) (hfree : IsFreeForward PH p χ.ω.width j) :
    IsCut (Prof.properPaddedInverse PH) (j * p) ∧
      IsCut (Prof.properPaddedInverse PH) (j * p + (χ.ω.width + 1)) := by
  obtain ⟨m, P₁, u, hu⟩ := exists_profile_succ_of_chart hχ hF hD
  have hS' : P₁.schur = PH.schur := by
    have h1 : cellSchur H = PH.schur := by rw [hHv, cellSchur_translate, cellSchur_cells]
    have h2 : cellSchur F = P₁.schur := by rw [hu, cellSchur_translate, cellSchur_cells]
    rw [← h1, ← h2]; exact hS.symm
  have hm : m + 1 = r + 1 := profile_index_eq P₁ PH hS'
  obtain rfl : m = r := by omega
  have hch : χ.IsChartOf P₁.cells := by
    obtain ⟨t, ht⟩ := hF
    refine ⟨-u + t, ?_⟩
    rw [eq_translate_symm hu, ht, SkewGluing.translate_translate]
  have hcard : P₁.cells.card = n := by rw [← hn, hu, card_translate]
  have hwinP : WindowsAgree p ωK.E PH.cells := by
    have := windowsAgree_translate_right (Y := ωK.E) hH.2.1 (-v) hKwin
    rwa [hHv, translate_translate_eq, neg_add_cancel, SkewGluing.translate_zero] at this
  obtain ⟨t, ht⟩ := hch
  have hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows PH, profCols PH) A B), p ≤ B - A →
      ∀ (S : Setting p χ.ω.width (B - A) (compProfile h0).schur P₁ PH) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + χ.ω.width < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = χ.ω.width ∧
        χ'.IsChartOf (S.cellOf k) :=
    fun A B h0 hl S k hk1 hk2 hsp => hIH_of_thmPitch hS' hχ ht rfl h0 hl (hcard ▸ ih) S k hk1 hk2 hsp
  by_cases hex : ∃ a l, LargeComp PH p χ.ω.width a l
  · obtain ⟨a, l, A, B, h0, hl, -, -⟩ := hex
    have hfc := freeHeadCuts_chart_source hS' hχ.1 ⟨t, ht⟩ hχ.2 rfl rfl ⟨A, B, h0, hl⟩ hIH hωK hperK
      hKspan hwinP
    exact hfc j hjM.le hfree
  · have hwK : ωK.width = χ.ω.width := by
      have hspE : (span ωK.E : ℤ) = ωK.period + ωK.width := hωK.1.span_eq
      rw [hKspan, hperK] at hspE
      exact_mod_cast (by omega : (ωK.width : ℤ) = χ.ω.width)
    have hcuts := cuts_of_no_largeK hS' hχ.1 ⟨t, ht⟩ hχ.2 rfl rfl hIH hωK hperK hwK hwinP hex
    exact hcuts j hjM.le

/-- **At `w = 0`**, every free head of a chart source's mate satisfies `FreeHeadAt`. -/
theorem freeHeadAt_of_w0 {n : ℕ} (ih : ∀ m < n, Ribbon.ThmPitchAt m)
    {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F)
    (hn : F.card = n) (hD : ¬ IsRibbon χ.D) {H : Diagram} (hH : IsConnectedSkew H)
    (hS : cellSchur H = cellSchur F) {r : ℕ} (PH : Profile (r + 1)) {v : ℤ × ℤ}
    (hHv : H = translate v PH.cells) (hw0 : χ.ω.width = 0)
    {ωK : MarkedInner} (hωK : ωK.IsLegal) (hperK : ωK.period = p)
    (hKspan : span ωK.E = p + 0) (hKwin : WindowsAgree p ωK.E H)
    {j : ℕ} (hj1 : 1 ≤ j) (hjM : j < span χ.D) (hfree : IsFreeForward PH p 0 j) :
    FreeHeadAt PH p 0 (span χ.D) j := by
  obtain ⟨m, P₁, u, hu⟩ := exists_profile_succ_of_chart hχ hF hD
  have hS' : P₁.schur = PH.schur := by
    have h1 : cellSchur H = PH.schur := by rw [hHv, cellSchur_translate, cellSchur_cells]
    have h2 : cellSchur F = P₁.schur := by rw [hu, cellSchur_translate, cellSchur_cells]
    rw [← h1, ← h2]; exact hS.symm
  have hm : m + 1 = r + 1 := profile_index_eq P₁ PH hS'
  obtain rfl : m = r := by omega
  have hch : χ.IsChartOf P₁.cells := by
    obtain ⟨t, ht⟩ := hF
    refine ⟨-u + t, ?_⟩
    rw [eq_translate_symm hu, ht, SkewGluing.translate_translate]
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  have hspP₁ : Prof.span P₁ = span χ.D * p + 0 := by
    have : span P₁.cells = span F := by rw [hu, SkewGluing.span_translate]
    rw [← hw0]; exact (Prof.span_cells (P := P₁)).symm.trans (this.trans hspF)
  have hspPH : Prof.span PH = span χ.D * p + 0 :=
    (span_eq_of_schur_eq' PH P₁ hS'.symm).trans hspP₁
  obtain ⟨M', hM'⟩ : ∃ M', span χ.D = M' + 1 := ⟨span χ.D - 1, by omega⟩
  have hN : span P₁.cells = (M' + 1) * p + χ.ω.width :=
    ((Prof.span_cells (P := P₁)).trans hspP₁).trans (by rw [← hM', hw0])
  obtain ⟨⟨e1, -⟩, -, -, ⟨e4, -⟩⟩ := chart_source_end_cuts_of_lt (M' := M') (P₁ := P₁) (P₂ := PH)
    hS' hχ.1 hch hχ.2 rfl hp2 (by omega) hwp hN
  rw [hw0] at e1
  rw [← hM'] at e4
  have hcuts := freeHeadCuts_of_chart_mate ih hχ hF hn hD hH hS PH hHv hωK hperK
    (by rw [hw0]; exact hKspan) hKwin hj1 hjM (by rw [hw0]; exact hfree)
  rw [hw0] at hcuts
  refine ⟨hcuts.1, hcuts.2, headDev_width_zero _ _ _, fun cs s t R C _ _ _ => ?_⟩
  exact nativeActionAt_w0 PH (by omega) hM2 hspPH e1 e4 cs s t R C

/-- Recover the neutral lists of a cut head from its action and positive rows. -/
theorem neutral_lists_of_freeHeadAt {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) (hD : ¬ IsRibbon χ.D)
    {H : Diagram} (hH : IsConnectedSkew H) (hS : cellSchur H = cellSchur F)
    {r : ℕ} (PH : Profile (r + 1)) {v : ℤ × ℤ} (hHv : H = translate v PH.cells)
    {ωK : MarkedInner} (hωK : ωK.IsLegal) (hperK : ωK.period = p)
    (hKspan : span ωK.E = p + χ.ω.width) (hKwin : WindowsAgree p ωK.E H)
    {j : ℕ} (hj1 : 1 ≤ j) (hjM : j < span χ.D)
    (hFH : FreeHeadAt PH p χ.ω.width (span χ.D) j) :
    ∃ (cs : AttachCase) (s t : ℕ) (R C : Finset ℕ), IsBase cs s t R C ∧
      headLists (wordX PH.cells) (wordY PH.cells) p χ.ω.width 0 = slotHead cs s t R C 0 1 ∧
      headLists (wordX PH.cells) (wordY PH.cells) p χ.ω.width (span χ.D) = slotHead cs s t R C 1 0 ∧
      (headLists (wordX PH.cells) (wordY PH.cells) p χ.ω.width j = slotHead cs s t R C 0 0 ∨
       headLists (wordX PH.cells) (wordY PH.cells) p χ.ω.width j = slotHead cs s t R C 1 1) := by
  obtain ⟨m, P₁, u, hu⟩ := exists_profile_succ_of_chart hχ hF hD
  have hS' : P₁.schur = PH.schur := by
    have h1 : cellSchur H = PH.schur := by rw [hHv, cellSchur_translate, cellSchur_cells]
    have h2 : cellSchur F = P₁.schur := by rw [hu, cellSchur_translate, cellSchur_cells]
    rw [← h1, ← h2]; exact hS.symm
  have hm : m + 1 = r + 1 := profile_index_eq P₁ PH hS'
  obtain rfl : m = r := by omega
  have hch : χ.IsChartOf P₁.cells := by
    obtain ⟨t, ht⟩ := hF
    refine ⟨-u + t, ?_⟩
    rw [eq_translate_symm hu, ht, SkewGluing.translate_translate]
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  have hspP₁ : Prof.span P₁ = span χ.D * p + χ.ω.width := by
    have : span P₁.cells = span F := by rw [hu, SkewGluing.span_translate]
    exact (Prof.span_cells (P := P₁)).symm.trans (this.trans hspF)
  have hspPH : Prof.span PH = span χ.D * p + χ.ω.width :=
    (span_eq_of_schur_eq' PH P₁ hS'.symm).trans hspP₁
  have hwinP : WindowsAgree p ωK.E PH.cells := by
    have := windowsAgree_translate_right (Y := ωK.E) hH.2.1 (-v) hKwin
    rwa [hHv, translate_translate_eq, neg_add_cancel, SkewGluing.translate_zero] at this
  obtain ⟨cs, s, t, R, C, hb, hI, hT, hs, ht, hR, hC⟩ :=
    capIdentification_of_mark_bdd (M := span χ.D) hωK hperK hKspan hp2 PH.isConnectedSkew_cells
      ((Prof.span_cells (P := PH)).trans hspPH) (by omega) hwinP
  obtain ⟨M', hM'⟩ : ∃ M', span χ.D = M' + 1 := ⟨span χ.D - 1, by omega⟩
  obtain ⟨⟨e1, -⟩, -, -, ⟨e4, -⟩⟩ := chart_source_end_cuts_of_lt (M' := M') (P₁ := P₁) (P₂ := PH)
    hS' hχ.1 hch hχ.2 rfl hp2 (by omega) hwp
    (by rw [← hM']; exact (Prof.span_cells (P := P₁)).trans hspP₁)
  rw [← hM'] at e4
  exact ⟨cs, s, t, R, C, hb, hI, hT,
    freeHead_lists_native PH (by omega) hwp hj1 hjM hspPH e1 e4 hFH.1 hFH.2.1
      hb hs ht hR hC hI hT (hFH.2.2.2 cs s t R C hb hI hT) hFH.2.2.1⟩

/-- At width zero every free head has the required neutral lists, without a run hypothesis. -/
theorem neutral_lists_of_chart_width_zero {n : ℕ} (ih : ∀ m < n, Ribbon.ThmPitchAt m)
    {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F)
    (hn : F.card = n) (hD : ¬ IsRibbon χ.D) (hw : χ.ω.width = 0)
    {H : Diagram} (hH : IsConnectedSkew H) (hS : cellSchur H = cellSchur F)
    {r : ℕ} (PH : Profile (r + 1)) {v : ℤ × ℤ} (hHv : H = translate v PH.cells)
    {j : ℕ} (hj1 : 1 ≤ j) (hjM : j < span χ.D)
    (hfree : ∀ a l, LargeMateComp H p χ.ω.width a l → ¬ (a ≤ j ∧ j ≤ a + l)) :
    ∃ (cs : AttachCase) (s t : ℕ) (R C : Finset ℕ), IsBase cs s t R C ∧
      headLists (wordX PH.cells) (wordY PH.cells) p χ.ω.width 0 = slotHead cs s t R C 0 1 ∧
      headLists (wordX PH.cells) (wordY PH.cells) p χ.ω.width (span χ.D) = slotHead cs s t R C 1 0 ∧
      (headLists (wordX PH.cells) (wordY PH.cells) p χ.ω.width j = slotHead cs s t R C 0 0 ∨
       headLists (wordX PH.cells) (wordY PH.cells) p χ.ω.width j = slotHead cs s t R C 1 1) := by
  obtain ⟨ωK, hωK, hperK, -, hKspan, hKwin⟩ :=
    exists_mark_of_induction n ih F χ p hχ hF hn hD H hH hS
  have hf := (isFreeForward_iff_no_largeMateComp PH hHv p χ.ω.width j).mpr hfree
  have hAt := freeHeadAt_of_w0 ih hχ hF hn hD hH hS PH hHv hw hωK hperK
    (by simpa only [hw] using hKspan) hKwin hj1 hjM (by simpa only [hw] using hf)
  exact neutral_lists_of_freeHeadAt hχ hF hD hH hS PH hHv hωK hperK hKspan hKwin hj1 hjM
    (by simpa only [hw] using hAt)

end WidthZeroAndCuts

section SpecialHeads

/-- Present the source by a profile indexed like the mate's, using Schur equality. -/
private theorem exists_aligned_chart_profile {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) (hD : ¬ IsRibbon χ.D)
    {H : Diagram} (hS : cellSchur H = cellSchur F) {r : ℕ} (PH : Profile (r + 1))
    {v : ℤ × ℤ} (hHv : H = translate v PH.cells) :
    ∃ (PF : Profile (r + 1)) (u : ℤ × ℤ),
      F = translate u PF.cells ∧ PF.schur = PH.schur := by
  obtain ⟨m, PF, u, hu⟩ := exists_profile_succ_of_chart hχ hF hD
  have hS' : PF.schur = PH.schur := by
    have h1 : cellSchur H = PH.schur := by rw [hHv, cellSchur_translate, cellSchur_cells]
    have h2 : cellSchur F = PF.schur := by rw [hu, cellSchur_translate, cellSchur_cells]
    rw [← h1, ← h2]; exact hS.symm
  have hm : m + 1 = r + 1 := profile_index_eq PF PH hS'
  obtain rfl : m = r := by omega
  exact ⟨PF, u, hu, hS'⟩

/-- The two-mark first sentence of `lem:free-action` does not need any row-deviation lemma. -/
theorem free_action_at_special_head_of_chart {n : ℕ} (ih : ∀ m < n, Ribbon.ThmPitchAt m)
    {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F)
    (hn : F.card = n) (hD : ¬ IsRibbon χ.D) {H : Diagram} (hH : IsConnectedSkew H)
    (hS : cellSchur H = cellSchur F) {r : ℕ} (PH : Profile (r + 1)) {v : ℤ × ℤ}
    (hHv : H = translate v PH.cells)
    {ωK : MarkedInner} (hωK : ωK.IsLegal) (hperK : ωK.period = p)
    (hwK : ωK.width = χ.ω.width) (hKwin : WindowsAgree p ωK.E H)
    {j a l : ℕ} (hL : LargeComp PH p χ.ω.width a l) (hj : j = 1 ∨ j = l)
    (hfree : IsFreeForward PH p χ.ω.width j) :
    FreeHeadActionTied PH p (span χ.D) j χ.ω.width := by
  obtain ⟨PF, u, hu, hS'⟩ := exists_aligned_chart_profile hχ hF hD hS PH hHv
  obtain ⟨t, ht⟩ := Cell.isChartOf_cells hF PF u hu
  have hcard : PF.cells.card = n := by rw [← hn, hu, card_translate]
  have hwinP : WindowsAgree p ωK.E PH.cells := by
    have h := windowsAgree_translate_right (Y := ωK.E) hH.2.1 (-v) hKwin
    rwa [hHv, translate_translate_eq, neg_add_cancel, SkewGluing.translate_zero] at h
  obtain ⟨A, B, h0, hlarge, hA, hB⟩ := hL
  have hj' : j = 1 ∨ j * p + χ.ω.width = B - A := by
    rcases hj with h | rfl
    · exact Or.inl h
    · right
      rw [hA, hB, Nat.add_mul]; omega
  exact lem_free_action_tied_K hS' hχ.1 ⟨t, ht⟩ hχ.2 rfl rfl h0 hlarge hj'
    (fun A B h0 hl S k hk1 hk2 hsp =>
      hIH_of_thmPitch hS' hχ ht rfl h0 hl (hcard ▸ ih) S k hk1 hk2 hsp)
    ωK hωK hperK hwK hwinP
    (fun a l hL hj => hfree ⟨a, l, hL, hj.1, hj.2⟩)

/-- A head with tied native action and vanishing positive-row deviation has a neutral list. -/
theorem neutral_lists_of_tied_action {r p w M j : ℕ} (PH : Profile (r + 1))
    (hp : 0 < p) (hwp : w < p) (hj1 : 1 ≤ j) (hjM : j < M)
    (hsp : Prof.span PH = M * p + w)
    (e0 : IsCut (Prof.properPaddedInverse PH) (w + 1))
    (eM : IsCut (Prof.properPaddedInverse PH) (M * p))
    (c1 : IsCut (Prof.properPaddedInverse PH) (j * p))
    (c2 : IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)))
    (hact : FreeHeadActionTied PH p M j w)
    (hdev : Cell.headDev (Prof.properPaddedInverse PH) p w j = 0) :
    ∃ (cs : AttachCase) (s t : ℕ) (R C : Finset ℕ), CapTie PH p w M cs s t R C ∧
      (headLists (wordX PH.cells) (wordY PH.cells) p w j = slotHead cs s t R C 0 0 ∨
       headLists (wordX PH.cells) (wordY PH.cells) p w j = slotHead cs s t R C 1 1) := by
  obtain ⟨cs, s, t, R, C, hcap, hact⟩ := hact
  obtain ⟨hb, hI, hT, hs, ht, hR, hC⟩ := hcap
  exact ⟨cs, s, t, R, C, ⟨hb, hI, hT, hs, ht, hR, hC⟩,
    freeHead_lists_native PH hp hwp hj1 hjM hsp e0 eM c1 c2 hb hs ht hR hC hI hT hact hdev⟩

end SpecialHeads

/-- A nonribbon source provides a large grid component of its mate, without area induction. -/
theorem exists_largeComp_of_chart_mate {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) (hD : ¬ IsRibbon χ.D)
    {H : Diagram} (hS : cellSchur H = cellSchur F) {r : ℕ} (PH : Profile (r + 1))
    {v : ℤ × ℤ} (hHv : H = translate v PH.cells) :
    ∃ a l, LargeComp PH p χ.ω.width a l := by
  obtain ⟨PF, u, hu, hS'⟩ := exists_aligned_chart_profile hχ hF hD hS PH hHv
  obtain ⟨t, ht⟩ := Cell.isChartOf_cells hF PF u hu
  obtain ⟨A, B, h0, _, _, _, _, hlarge⟩ := chart_mate_posComp_of_not_ribbon hχ ht hS' hD
  have hsp := span_eq_of_schur_eq' PH PF hS'.symm
  have hxi : PF.xi 0 = PH.xi 0 := by
    change (PH.xi 0).toNat = (PF.xi 0).toNat at hsp
    have := PF.xi_pos 0
    have := PH.xi_pos 0
    omega
  obtain ⟨a, l, hA, hB⟩ :=
    largeOnGrid_of_chart hχ ht rfl hS' (Cell.properDet_eq_of_schur_eq hS' hxi) A B h0 hlarge
  exact ⟨a, l, A, B, h0, hlarge, hA, hB⟩

/-- The actual plus and minus cuts at a doubly free head, both at index `j`. -/
theorem doubly_free_cuts_of_chart_mate {n : ℕ} (ih : ∀ m < n, Ribbon.ThmPitchAt m)
    {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F)
    (hn : F.card = n) (hD : ¬ IsRibbon χ.D) {H : Diagram} (hH : IsConnectedSkew H)
    (hS : cellSchur H = cellSchur F) {r : ℕ} (PH : Profile (r + 1)) {v : ℤ × ℤ}
    (hHv : H = translate v PH.cells)
    {ωK : MarkedInner} (hωK : ωK.IsLegal) (hperK : ωK.period = p)
    (hKspan : span ωK.E = p + χ.ω.width) (hKwin : WindowsAgree p ωK.E H)
    {j : ℕ} (hj1 : 1 ≤ j) (hjM : j < span χ.D) (hfree : IsDoublyFree PH p χ.ω.width j) :
    IsCut (Prof.properPaddedInverse PH) (j * p) ∧
      IsCut (Prof.properPaddedInverse PH) (j * p + (χ.ω.width + 1)) ∧
      IsCut (antiT (Prof.properPaddedInverse PH)) (j * p) ∧
      IsCut (antiT (Prof.properPaddedInverse PH)) (j * p + (χ.ω.width + 1)) := by
  obtain ⟨cp, cp'⟩ := freeHeadCuts_of_chart_mate ih hχ hF hn hD hH hS PH hHv hωK hperK
    hKspan hKwin hj1 hjM hfree.1
  obtain ⟨v', hHv'⟩ := rotate_mate_cells PH hHv
  have hS' : cellSchur (SkewGluing.rotate H) = cellSchur F := by rw [cellSchur_rotate, hS]
  have hKspan' : span ωK.rotate.E = p + χ.ω.width := by
    change span (SkewGluing.rotate ωK.E) = _
    rwa [SkewGluing.span_rotate]
  obtain ⟨cm, cm'⟩ := freeHeadCuts_of_chart_mate ih hχ hF hn hD
    (isConnectedSkew_rotate hH) hS' PH.rotate hHv' (MarkedInner.isLegal_rotate hωK)
    ((MarkedInner.period_rotate ωK).trans hperK) hKspan'
    (windowsAgree_rotate hωK.1.1 hH hKwin) hj1 hjM hfree.2
  exact ⟨cp, cp', (isCut_rotate_iff PH _).mp cm, (isCut_rotate_iff PH _).mp cm'⟩

end SkewRestorationClock.Grid
