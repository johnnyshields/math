/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2Facts.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.TiedMiddleChart

/-!
# The word facts of a tied chart

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): "The source neutral head has separate components `[0, d]`, `[w - d, w]`, so
`2 d < w` ... the leading interval is stationary at sites `1, …, M`."

`tied_chart_facts`: for a proper legal chart with ribbon outer, an internal head `t`, `0 < d`,
`2 d + 1 ≤ w`, no spanning mate head and the cuts of the mate after the leading component, the source
word has the chart heights (`h1`, `h2`), the heights `1` at both ends of the middle of every head
(`hall`), the same lists at all internal heads (`hneutral`), and the lists of the initial and terminal
heads agree with the neutral head at the positions `≥ d + 1` and `≤ w - d - 1` respectively.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **The word facts of a tied chart.** -/
theorem tied_chart_facts {F : Diagram} {χ : Chart} {p : ℕ}
    (hchart : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {t d : ℕ} (ht1 : 1 ≤ t)
    (ht : t < span χ.D) (hd0 : 0 < d) (hw' : 2 * d + 1 ≤ χ.ω.width)
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0)
    (hcutM : IsCut (hm ▸ Prof.properPaddedInverse PH) (t * p + (d + 1)) ∧
      IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p + (d + 1))) :
    Prof.span PF = span χ.D * p + χ.ω.width ∧
      (∀ j, j < span χ.D → heightB PF.cells (j * p + χ.ω.width) = 1) ∧
      (∀ j, j < span χ.D → heightB PF.cells ((j + 1) * p - 1) = 1) ∧
      (∀ i ≤ span χ.D, heightB PF.cells (i * p + d) = 1 ∧
        heightB PF.cells (i * p + (χ.ω.width - d - 1)) = 1) ∧
      (∀ j, 1 ≤ j → j < span χ.D →
        headLists (wordX PF.cells) (wordY PF.cells) p χ.ω.width j =
          headLists (wordX PF.cells) (wordY PF.cells) p χ.ω.width 1) ∧
      (∀ i, i ≤ χ.ω.width - d - 1 →
        ((i ∈ (headLists (wordX PF.cells) (wordY PF.cells) p χ.ω.width (span χ.D)).1 ↔
          i ∈ (headLists (wordX PF.cells) (wordY PF.cells) p χ.ω.width 1).1) ∧
        (i ∈ (headLists (wordX PF.cells) (wordY PF.cells) p χ.ω.width (span χ.D)).2 ↔
          i ∈ (headLists (wordX PF.cells) (wordY PF.cells) p χ.ω.width 1).2))) ∧
      (∀ i, d + 1 ≤ i →
        ((i ∈ (headLists (wordX PF.cells) (wordY PF.cells) p χ.ω.width 0).1 ↔
          i ∈ (headLists (wordX PF.cells) (wordY PF.cells) p χ.ω.width 1).1) ∧
        (i ∈ (headLists (wordX PF.cells) (wordY PF.cells) p χ.ω.width 0).2 ↔
          i ∈ (headLists (wordX PF.cells) (wordY PF.cells) p χ.ω.width 1).2))) := by
  have hdw : d + 1 ≤ χ.ω.width := by omega
  have hneutral := source_heads_eq_of_nospan hchart hF' hD PF PH v hFeq hS hm (by omega) hnosp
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
  -- the heights at the head `t` from the cuts of the mate
  obtain ⟨htd1, htd2⟩ := source_heights_of_mate_cuts PF PH hS hm
    (q := t * p + (d + 1)) (by omega) (by
      have : t * p ≤ span χ.D * p := Nat.mul_le_mul_right p ht.le
      omega) hcutM.1 hcutM.2
  rw [show t * p + (d + 1) - 1 = t * p + d by omega] at htd1
  rw [show Prof.span PF - (t * p + (d + 1)) =
    span χ.D * p + χ.ω.width - (t * p + d + 1) by rw [hspanP]; omega] at htd2
  obtain ⟨hlead, htrail⟩ := heights_head_one_of_internal (wordX PF.cells) (wordY PF.cells)
    (M := span χ.D) (p := p) (w := χ.ω.width) (d := d) (t := t) (by omega) hdw ht1 ht hbin
    hneutral h2 htd1 htd2
  obtain ⟨cs, s, t', R₀, C₀, -, -, -, hmix, -, -, -, hh0, hhM, hhint⟩ :=
    chart_heads hchart hF' hD PF v hFeq
  obtain ⟨hI, hT, hI2, hT2, hL0, hLM⟩ := tied_ends_full (wordX PF.cells) (wordY PF.cells)
    (M := span χ.D) (p := p) (w := χ.ω.width) (d := d) cs s t' R₀ C₀ hmix (by omega) hdw
    (by omega) hM hbin hpos h2 hh0 hhM (hhint 1 le_rfl (by omega)) hlead htrail
  -- the heights at both ends of the middle of every head
  have hall : ∀ i ≤ span χ.D, heightB PF.cells (i * p + d) = 1 ∧
      heightB PF.cells (i * p + (χ.ω.width - d - 1)) = 1 := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact ⟨by rw [zero_mul, zero_add]; exact hI, by rw [zero_mul, zero_add]; exact hI2⟩
    · by_cases hiM : i = span χ.D
      · subst hiM
        refine ⟨hT2, ?_⟩
        have := hT
        rwa [show span χ.D * p + χ.ω.width - (d + 1) = span χ.D * p + (χ.ω.width - d - 1) by
          omega] at this
      · have hiM' : i < span χ.D := by omega
        obtain ⟨a1, -⟩ := tied_heights_internal (wordX PF.cells) (wordY PF.cells)
          (M := span χ.D) (p := p) (w := χ.ω.width) (d := d) (t := i) (by omega) hdw hi0 hiM'
          hbin hneutral h2 hlead htrail
        obtain ⟨-, a2⟩ := tied_heights_internal (wordX PF.cells) (wordY PF.cells)
          (M := span χ.D) (p := p) (w := χ.ω.width) (d := d) (t := span χ.D - i) (by omega) hdw
          (by omega) (by omega) hbin hneutral h2 hlead htrail
        refine ⟨a1, ?_⟩
        have e : span χ.D * p + χ.ω.width - ((span χ.D - i) * p + d + 1) =
            i * p + (χ.ω.width - d - 1) := by
          have : (span χ.D - i) * p + i * p = span χ.D * p := by
            rw [← Nat.add_mul]; congr 1; omega
          omega
        rwa [e] at a2
  exact ⟨hspanP, h1, h2, hall, hneutral, hLM, hL0⟩

end SkewRestorationClock.Operators
