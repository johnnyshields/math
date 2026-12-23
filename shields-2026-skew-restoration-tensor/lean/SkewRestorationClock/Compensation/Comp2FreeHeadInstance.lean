/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2FreeHeadInstance.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2HeadDevFree
import SkewRestorationClock.Compensation.Comp2HeadDevSingleN20
import SkewRestorationClock.Grid.N20LineChartCuts
import SkewRestorationClock.Grid.FreeHeadsHeld
import SkewRestorationClock.Grid.FreeHeadNativeHeld
import SkewRestorationClock.Grid.ChartSourceWitness20
import SkewRestorationClock.Compensation.Comp2NativePairResidue

/-!
# The free-head cuts of a mate, and `FreeHeadCutsAction`, `FreeHeadDevFree` at the `N = 20` head `1`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`: "Free heads have their two actual cuts") and «Compensated inputs and the last
column» (`lem:free-action`).

* `freeHeadCuts_of_freeHeadCuts`: the cut half of `FreeHeadCutsAction` from `FreeHeadCuts` of the
  proper board of the mate over the large intervals (`covered i := ∃ a l, LargeComp ...`).  A free
  head in the sense of `LargeMateComp` is not covered in that sense.  `FreeHeadCuts` is equivalent
  to the vanishing of the weak height of the flags of the mate at `i p` and `i p + w + 1`
  (`freeHeadsBalanced_iff_cuts`) and follows from the calibration inputs
  (`freeHeadCuts_of_calibration`).
* `pairMate_freeHead_one`: the head `1` of `pairMate` is not covered by any `LargeMateComp`.
* `pairMate_freeHead_instance`: for every profile `PH` of the mate `pairMate` (`p = 3`, `w = 2`,
  `M = 6`) and the base `(b, 1, 0, {2}, {0})` of its cap table, the conclusion of
  `FreeHeadCutsAction` (the two cuts, and the action on `R_0` for every padded inverse `L₀` of the
  first neutral list) and of `FreeHeadDevFree` (`headDev = 0`) at the head `1`.

* `antiT_cuts_of_free_cuts`: the two cuts of the turned board at `(M - j) p` and `(M - j) p + w + 1`
  are the two plain cuts at `j p + w + 1` and `j p`.
* `FreeZeroCornerDev`: the free head with both corners zero.  `freeHeadDevFree_of_cases`:
  `FreeHeadDevFree` from `Cell.NativePairResidue` (a nonzero corner in some reading) and
  `FreeZeroCornerDev` (both corners zero).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Domino SkewRestorationClock.Compensation
  SkewRestorationClock.Cell PowerSeries Matrix

/-- **The cut half of `FreeHeadCutsAction` from `FreeHeadCuts` of the mate board.**  A head that no
`LargeMateComp` of `H` covers is not covered in the sense of `FreeHeadCuts` over `LargeComp PH`. -/
theorem freeHeadCuts_of_freeHeadCuts {r p w M j : ℕ} (H : Diagram) (PH : Profile (r + 1))
    (v : ℤ × ℤ) (hHv : H = translate v PH.cells) (hjM : j ≤ M)
    (hfree : ∀ a l, LargeMateComp H p w a l → ¬ (a ≤ j ∧ j ≤ a + l))
    (hFC : FreeHeadCuts (Prof.properPaddedInverse PH) p w M
      (fun i => ∃ a l, LargeComp PH p w a l ∧ a ≤ i ∧ i ≤ a + l)) :
    IsCut (Prof.properPaddedInverse PH) (j * p) ∧
      IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) := by
  refine hFC j hjM ?_
  rintro ⟨a, l, hc, h1, h2⟩
  obtain ⟨A, B, hAB, hp, hA, hB⟩ := hc
  exact hfree a l ⟨r, PH, v, hHv, A, B, hAB, hp, hA, hB⟩ ⟨h1, h2⟩

/-- **The profile of a translate of `pairMate` is `pairMate`.** -/
theorem pairMate_profile_eq {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ)
    (hH : pairMate.cells = translate v PH.cells) : (⟨9, pairMate⟩ : AnyProfile) = ⟨r + 1, PH⟩ :=
  sigma_eq_of_translate_cells (by rw [translate_zero]; exact hH)

/-- **The head `1` of `pairMate` is outside every large component.** -/
theorem pairMate_freeHead_one :
    ∀ a l, LargeMateComp pairMate.cells 3 2 a l → ¬ (a ≤ 1 ∧ 1 ≤ a + l) := by
  rintro a l ⟨r, P, v, hP, A, B, hAB, hp, hA, hB⟩ ⟨h1, h2⟩
  have hid := pairMate_profile_eq P v hP
  obtain ⟨hn, hPH⟩ := Sigma.mk.inj_iff.mp hid
  obtain rfl : r = 8 := by omega
  have hP' : pairMate = P := eq_of_heq hPH
  subst hP'
  have hfree := (pairMate_free_heads 1 le_rfl (by norm_num)).2 rfl
  exact hfree ⟨a, l, ⟨A, B, hAB, hp, hA, hB⟩, h1, h2⟩

/-- **`FreeHeadCutsAction` and `FreeHeadDevFree` at the head `1` of the `N = 20` mate**, for every
profile of `pairMate` and the base `(b, 1, 0, {2}, {0})` of its cap table: the two cuts of the free
square, the action of the head on `R_0` equal to that of every padded inverse of the first neutral
list, and the vanishing of the row-deleted deviation. -/
theorem pairMate_freeHead_instance {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ)
    (hH : pairMate.cells = translate v PH.cells) :
    ((IsCut (Prof.properPaddedInverse PH) (1 * 3) ∧
        IsCut (Prof.properPaddedInverse PH) (1 * 3 + (2 + 1))) ∧
      ∀ L₀ : Matrix (Fin (2 + 1)) (Fin (2 + 1)) LambdaField,
        IsPaddedInverse (mulMat 2 jtSeries) L₀
          (Finset.univ.filter fun c : Fin (2 + 1) =>
            (c : ℕ) ∈ (slotHead .b 1 0 {2} {0} 0 0).2)
          (Finset.univ.filter fun r : Fin (2 + 1) =>
            (r : ℕ) ∈ (slotHead .b 1 0 {2} {0} 0 0).1) →
        ∀ x, rhoRow 2 (jtSeries *
            unitU 2 (Operators.blk (Prof.properPaddedInverse PH) 0 0 (2 + 1)) jtSeries *
            unitU 2 (antiT (Operators.blk (Prof.properPaddedInverse PH) (6 * 3) (6 * 3)
              (2 + 1))) jtSeries) ⬝ᵥ x = 0 →
          projOpOf (Operators.blk (Prof.properPaddedInverse PH) (1 * 3) (1 * 3) (2 + 1)) jtSeries
            (unitU 2 (Operators.blk (Prof.properPaddedInverse PH) 0 0 (2 + 1)) jtSeries) *ᵥ x =
          projOpOf L₀ jtSeries
            (unitU 2 (Operators.blk (Prof.properPaddedInverse PH) 0 0 (2 + 1)) jtSeries) *ᵥ x) ∧
      Cell.headDev (Prof.properPaddedInverse PH) 3 2 1 = 0 := by
  have hid := pairMate_profile_eq PH v hH
  obtain ⟨hn, hPH⟩ := Sigma.mk.inj_iff.mp hid
  obtain rfl : r = 8 := by omega
  have hP' : pairMate = PH := eq_of_heq hPH
  subst hP'
  obtain ⟨hb, -, -, hs, ht, hR, hC, c1, c2, hcI, hfI⟩ := n20_line_structural
  obtain ⟨-, ⟨L₁, h₁⟩⟩ := exists_native_padded hb hR hC hs ht hcI hfI
  refine ⟨⟨⟨c1, c2⟩, fun L₀ h₀ x hx => ?_⟩, pairMate_deviations.1⟩
  have hline : ∃ e : LambdaField, projOpOf
      (Operators.blk (Prof.properPaddedInverse pairMate) (1 * 3) (1 * 3) (2 + 1)) jtSeries
      (unitU 2 (Operators.blk (Prof.properPaddedInverse pairMate) 0 0 (2 + 1)) jtSeries) -
        projOpOf L₀ jtSeries
          (unitU 2 (Operators.blk (Prof.properPaddedInverse pairMate) 0 0 (2 + 1)) jtSeries) =
        e • E0 2 (jtSeries *
          unitU 2 (Operators.blk (Prof.properPaddedInverse pairMate) 0 0 (2 + 1)) jtSeries *
          unitU 2 (antiT (Operators.blk (Prof.properPaddedInverse pairMate) (6 * 3) (6 * 3)
            (2 + 1))) jtSeries) := by
    rw [n20_blk_zero, n20_blk_last]
    exact n20_hline L₀ L₁ h₀ h₁
  obtain ⟨e, he⟩ := hline
  have h2 := congrArg (fun m => m *ᵥ x) he
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, E0_mulVec_of_ker hx, smul_zero] at h2
  exact sub_eq_zero.mp h2

/-- **The outer of the `N = 20` chart is not a ribbon.** -/
theorem pairChart_not_ribbon : ¬ IsRibbon pairChart.D := by
  refine not_isRibbon_of_height (k := 3) (by rw [pairChart_facts.2.2]; norm_num) ?_
  decide +kernel

/-- **The premises of `FreeHeadCutsAction` and `FreeHeadDevFree` are satisfied at the head `1` of
`pairMate`** (the chart `pairChart` of the source `pairSrc` at pitch `3`, the mate `pairMate`, the
cap table of the base `(b, 1, 0, {2}, {0})`), apart from the induction hypothesis on smaller areas,
which the conclusions do not use. -/
theorem pairMate_freeHead_premises :
    IsProperLegalOfPitch pairChart 3 ∧ pairChart.IsChartOf pairSrc.cells ∧
      ¬ IsRibbon pairChart.D ∧ IsConnectedSkew pairMate.cells ∧
      cellSchur pairMate.cells = cellSchur pairSrc.cells ∧ 1 ≤ 1 ∧ 1 < span pairChart.D ∧
      (∀ a l, LargeMateComp pairMate.cells 3 2 a l → ¬ (a ≤ 1 ∧ 1 ≤ a + l)) ∧
      Prof.span pairMate = span pairChart.D * 3 + pairChart.ω.width ∧
      IsBase .b 1 0 {2} {0} ∧
      headLists (wordX pairMate.cells) (wordY pairMate.cells) 3 2 0 = slotHead .b 1 0 {2} {0} 0 1 ∧
      headLists (wordX pairMate.cells) (wordY pairMate.cells) 3 2 6 =
        slotHead .b 1 0 {2} {0} 1 0 := by
  obtain ⟨hper, hw, hM⟩ := pairChart_facts
  obtain ⟨hb, hI, hT, -⟩ := n20_native
  refine ⟨⟨pairChart_proper, by simpa using hper⟩, pairChart_chartOf, pairChart_not_ribbon,
    pairMate.isConnectedSkew_cells, ?_, le_rfl, by rw [hM]; norm_num, pairMate_freeHead_one,
    by rw [hM, hw, pairMate_span], hb, hI, hT⟩
  rw [cellSchur_cells, cellSchur_cells]
  exact pairSchur.symm

/-- **The turned cuts of a free head are the plain cuts.** -/
theorem antiT_cuts_of_free_cuts {r p w M j : ℕ} (PH : Profile (r + 1))
    (hsp : Prof.span PH = M * p + w) (hjM : j ≤ M)
    (c1 : IsCut (Prof.properPaddedInverse PH) (j * p))
    (c2 : IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1))) :
    IsCut (antiT (Prof.properPaddedInverse PH)) ((M - j) * p) ∧
      IsCut (antiT (Prof.properPaddedInverse PH)) ((M - j) * p + (w + 1)) := by
  have e : (M - j) * p + j * p = M * p := by
    rw [← Nat.add_mul]; congr 1; omega
  refine ⟨Ribbon.isCut_antiT_of _ (by omega) ?_, Ribbon.isCut_antiT_of _ (by omega) ?_⟩
  · have : Prof.span PH + 1 - (M - j) * p = j * p + (w + 1) := by omega
    rw [this]; exact c2
  · have : Prof.span PH + 1 - ((M - j) * p + (w + 1)) = j * p := by omega
    rw [this]; exact c1

/-- **The free head with both corners zero**: the deviation vanishes at a free head of a mate of a
chart source whose two cuts hold and whose plain and turned corners vanish. -/
def FreeZeroCornerDev : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      (∀ a l, LargeMateComp H p χ.ω.width a l → ¬ (a ≤ j ∧ j ≤ a + l)) →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (χ.ω.width + 1)) →
      Operators.blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
          (j * p) (j * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0 →
      Operators.blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
          ((M' + 1 - j) * p) ((M' + 1 - j) * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0 →
      Cell.headDev (Prof.properPaddedInverse PH) p χ.ω.width j = 0

/-- **`FreeHeadDevFree` from the nonzero-corner statement and the zero-corner statement.** -/
theorem freeHeadDevFree_of_cases (hN : NativePairResidue) (hZ : FreeZeroCornerDev) :
    FreeHeadDevFree := by
  intro n ih F χ p hχ hF hn hD H hH hS j hj1 hjM hfree r PH v hHv hspP cs s t R C hb hI hT c1 c2
  obtain ⟨-, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  obtain ⟨M', hM'⟩ : ∃ M', span χ.D = M' + 1 := ⟨span χ.D - 1, by omega⟩
  by_cases hc : Operators.blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
      (j * p) (j * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0 ∧
    Operators.blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
      ((M' + 1 - j) * p) ((M' + 1 - j) * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0
  · exact hZ F χ p hχ hF hD H hH hS PH v hHv hM' j hj1 (by omega) hfree c1 c2 hc.1 hc.2
  · have hsp' : Prof.span PH = (M' + 1) * p + χ.ω.width := by rw [hspP, hM']
    obtain ⟨t1, t2⟩ := antiT_cuts_of_free_cuts PH hsp' (by omega) c1 c2
    refine (hN F χ p hχ hF hD H hH hS PH v hHv hM' j hj1 (by omega)
      ⟨c1, c2, t1, t2⟩ ?_).1
    by_contra hcon
    exact hc (by simpa only [not_or, not_not] using hcon)

end SkewRestorationClock.Grid
