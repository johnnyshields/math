/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/Pitch.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Operators.RibbonJoin
import SkewRestorationClock.Probes.Witness

/-!
# `thm:pitch` from its cases

Formalizes `shields-2026-skew-restoration-clock.tex`, «Introduction» (`thm:pitch`) with the proof
at the end of «Compensated inputs and the last column» (`sec:compensation`): "For a ribbon outer
apply `prop:ribbon-outer`.  In the other case `lem:windows` identifies the inner on the mate's large
components ... This closes the induction."

* `PitchConclusion`: the conclusion of `thm:pitch` for one chart and one mate; `ThmPitchAt n` is
  `thm:pitch` at the parent area `n`.
* `no_global_rows`: the profile input `hrows` of `atMostTwoVaryRibbon_of_selIncl` is asked of every
  chart, and it fails for a chart whose parent lies in one row; `varies_le_two_of_selIncl` is the
  form of that theorem that asks the input only of the chart at hand.
* `thmPitch_of_cases`: `thm:pitch` from three named inputs, by induction on the area of the parent:
  `SingleRowPitch` (a parent in one row), `Ribbon.RibbonSelIncl` (a ribbon outer with a parent of at
  least two rows) and `NonribbonStep` (the proof for a nonribbon outer, from `thm:pitch` at smaller
  areas).
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words PowerSeries
  SkewRestorationClock

/-- The conclusion of `thm:pitch` for the proper legal chart `χ` of pitch `p` of `F` and the
connected Schur mate `H`. -/
def PitchConclusion (F : Diagram) (χ : Chart) (p : ℕ) (H : Diagram) : Prop :=
  (Words.diagramVariesSet H p).card = 2 ∧
    ∃ χ' : Chart, IsProperLegalOfPitch χ' p ∧ χ'.IsChartOf H ∧
      χ'.ω.width = χ.ω.width ∧ span χ'.D = span χ.D ∧ span χ'.ω.E = p + χ.ω.width ∧
      2 ≤ χ'.D.card ∧ χ'.D.card < F.card ∧ 2 ≤ χ'.ω.E.card ∧ χ'.ω.E.card < F.card

/-- `thm:pitch` for charts whose parent has area `n`. -/
def ThmPitchAt (n : ℕ) : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → F.card = n →
    ∀ H : Diagram, IsConnectedSkew H → cellSchur H = cellSchur F → PitchConclusion F χ p H

theorem thmPitch_iff_at : ThmPitch ↔ ∀ n, ThmPitchAt n :=
  ⟨fun h n F χ p hχ hF _ H hH hS => h F χ p hχ hF H hH hS,
    fun h F χ p hχ hF H hH hS => h F.card F χ p hχ hF rfl H hH hS⟩

/-- `thm:pitch` for the charts whose parent lies in one row. -/
def SingleRowPitch : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
    numRows F = 1 → ∀ H : Diagram, IsConnectedSkew H → cellSchur H = cellSchur F →
      PitchConclusion F χ p H

/-- **The proof of `thm:pitch` for a nonribbon outer**, from `thm:pitch` at the smaller areas: the
large components of the mate (`lem:windows`), the cell components (`prop:admission`), the free heads
(`lem:private-return`, `lem:last-column`) leave at most two varying labeled residues. -/
def NonribbonStep : Prop :=
  ∀ n : ℕ, (∀ m < n, ThmPitchAt m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D → ∀ H : Diagram, IsConnectedSkew H →
        cellSchur H = cellSchur F → (Words.diagramVariesSet H p).card ≤ 2

/-- A chart whose parent is a single row, with a row mark: the profile input of
`atMostTwoVaryRibbon_of_selIncl` fails for it. -/
theorem no_global_rows :
    ¬ ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      ∃ (r : ℕ) (PF : Profile (r + 1)) (v : ℤ × ℤ), F = translate v PF.cells := by
  intro h
  obtain ⟨r, PF, v, hF⟩ := h rowWitness.parent rowWitness 2 rowWitness_chartedPair.1
    ⟨0, translate_zero.symm⟩
  have h1 : numRows rowWitness.parent = r + 1 + 1 := by
    rw [hF]; exact numRows_translate_cells PF v
  have h2 : numRows rowWitness.parent ≤ 1 := by
    have hsub : rowSet rowWitness.parent ⊆ {0} := by
      intro a ha
      rw [mem_rowSet] at ha
      obtain ⟨b, hb⟩ := ha
      have hb' : (a, b) ∈ (rowMark (⟨2, 0, le_rfl, by norm_num⟩ : RowShift)).compose
          (rowCells 0 2) := mem_rowCols.mp hb
      rw [mem_rowMark_compose _ (rowCells_nonempty (by norm_num))] at hb'
      obtain ⟨c, hc, -⟩ := hb'
      simpa using (mem_rowCells.mp hc).1
    exact (Finset.card_le_card hsub).trans (by simp)
  omega

/-- **At most two varying residues for one ribbon chart from the head inclusions.**  The instance
form of `atMostTwoVaryRibbon_of_selIncl`: the profile hypothesis is asked of the chart at hand
(`F` has at least two rows) and not of every chart. -/
theorem varies_le_two_of_selIncl (hsel : RibbonSelIncl) {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) (hD : IsRibbon χ.D)
    (hrowF : ∃ (r : ℕ) (PF : Profile (r + 1)) (v : ℤ × ℤ), F = translate v PF.cells)
    {H : Diagram} (hH : IsConnectedSkew H) (hS : cellSchur H = cellSchur F) :
    (diagramVariesSet H p).card ≤ 2 := by
  classical
  obtain ⟨hspanF, -, hM, hp, hw⟩ := hχ.span_data hF
  obtain ⟨M', hM'⟩ : ∃ M', span χ.D = M' + 1 := ⟨span χ.D - 1, by omega⟩
  obtain ⟨r, PF, v, hFeq⟩ := hrowF
  by_cases hw2 : χ.ω.width + 2 ≤ p
  · obtain ⟨e, he⟩ := exists_sorted_pairing
      (padded_card_eq (Prof.isPaddedInverse_properPaddedInverse PF))
    have hweak := padded_col_le_row (Prof.isPaddedInverse_properPaddedInverse PF) e he
    exact atMostTwoVary_of_selIncl hχ hF hD PF v hFeq hH hS hw2
      (L := p - χ.ω.width - 2) (by omega) hM' e he hweak
      (fun PH v' _ hPS hw0 => hsel F χ p hχ hF hD PF v hFeq PH hPS hM' hw0)
  · obtain ⟨PH, v', hHeq, hPS⟩ := exists_mate_profile PF v hFeq hH hS
    have hspanPF : Prof.span PF = (M' + 1) * p + χ.ω.width := by
      have : Prof.span PF = span χ.D * p + χ.ω.width := by
        rw [← hspanF, hFeq, SkewGluing.span_translate]
        unfold Prof.span
        exact (Prof.span_cells (P := PF)).symm
      rw [this, hM']
    have hsp : SkewGluing.span PF.cells = SkewGluing.span PH.cells :=
      span_eq_of_cellSchur_eq PF.isConnectedSkew_cells PH.isConnectedSkew_cells
        (by rw [cellSchur_cells, cellSchur_cells]; exact hPS)
    have hN : SkewGluing.span PH.cells = (M' + 1) * p + χ.ω.width := by
      rw [← hsp, Prof.span_cells]; exact hspanPF
    have hNP : Prof.span PH = (M' + 1) * p + χ.ω.width := by
      rw [← hN]; exact (Prof.span_cells (P := PH)).symm
    have hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span PH + 1 := by
      have : 0 ≤ (M' + 1) * p := Nat.zero_le _
      omega
    obtain ⟨hA, hB⟩ := hsel F χ p hχ hF hD PF v hFeq PH hPS hM' hw0
    have hincl := headSupp_incl_of_sel PH (by omega) PH.isConnectedSkew_cells hNP hw0
      (fun j h1 h2 hws => hA j h1 h2 hws) (fun j h1 h2 hws => hB j h1 h2 hws)
    have hword : ∀ k, (wordX PH.cells k = 0 ∨ wordX PH.cells k = 1) ∧
        (wordY PH.cells k = 0 ∨ wordY PH.cells k = 1) := fun k =>
      ⟨by rw [Prof.wordX_cells]; split_ifs <;> simp, by rw [Prof.wordY_cells]; split_ifs <;> simp⟩
    have hp1 : p = χ.ω.width + 1 := by omega
    rw [hHeq, diagramVariesSet_translate PH.isConnectedSkew_cells]
    refine card_varies_le_two (M := M' + 1) (by omega) (by omega) hN hword ?_ hincl
      (headSupp_pop hχ hF hD PF PH v hFeq hPS hM')
    intro ℓ r0 h1 h2
    omega


/-- **The word-combinatorial back end for one chart.**  At most two varying labeled residues of the
mate give the conclusion of `thm:pitch` (`prop:two-slots`). -/
theorem pitchConclusion_of_varies_le_two {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) {H : Diagram} (hH : IsConnectedSkew H)
    (hS : cellSchur H = cellSchur F) (hV : (Words.diagramVariesSet H p).card ≤ 2) :
    PitchConclusion F χ p H := by
  obtain ⟨hspan, -, hM, hp, hw⟩ := hχ.span_data hF
  have hFc : IsConnectedSkew F := by
    obtain ⟨t, rfl⟩ := hF
    exact isConnectedSkew_translate t (hχ.1.2.2.2.isConnectedSkew_compose hχ.1.1)
  have hspH : span H = span χ.D * p + χ.ω.width := by
    rw [← hspan]; exact span_eq_of_cellSchur_eq hH hFc hS
  have hcard : H.card = F.card := card_eq_of_cellSchur_eq hFc hH.1 hS
  obtain ⟨⟨hc2, -, -, -⟩, χ', h1, h2, h3, h4, f1, f2, -, -, f3, f4, -, -, -⟩ :=
    Words.prop_two_slots hH hp hM hw hspH hV
  refine ⟨hc2, χ', ⟨h1, h3⟩, h2, h4, f1, f2, h1.2.1, ?_, h1.2.2.1, ?_⟩
  · rw [← hcard]; exact f3
  · rw [← hcard]; exact f4

/-- **`thm:pitch` from its cases.**  By induction on the area of the parent: a parent in one row is
`SingleRowPitch`; a ribbon outer with a parent of at least two rows is the head inclusions
`RibbonSelIncl` (`prop:ribbon-outer`); any other outer is `NonribbonStep`, from `thm:pitch` at
smaller areas. -/
theorem thmPitch_of_cases (hRow : SingleRowPitch) (hsel : RibbonSelIncl)
    (hN : NonribbonStep) : ThmPitch := by
  rw [thmPitch_iff_at]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro F χ p hχ hF hn H hH hS
    by_cases h1 : numRows F = 1
    · exact hRow F χ p hχ hF h1 H hH hS
    by_cases hD : IsRibbon χ.D
    · have hFc : IsConnectedSkew F := by
        obtain ⟨t, ht⟩ := hF
        rw [ht]; exact isConnectedSkew_translate t (parentConnected hχ.1)
      obtain ⟨m, P, v, hFeq⟩ := hFc.exists_profile
      have hm : numRows F = m + 1 := by rw [hFeq]; exact numRows_translate_cells P v
      obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
      exact pitchConclusion_of_varies_le_two hχ hF hH hS
        (varies_le_two_of_selIncl hsel hχ hF hD ⟨r, P, v, hFeq⟩ hH hS)
    · exact pitchConclusion_of_varies_le_two hχ hF hH hS (hN n ih F χ p hχ hF hn hD H hH hS)

end SkewRestorationClock.Ribbon
