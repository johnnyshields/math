/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/RibbonJoinChart.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Operators.RibbonJoin

/-!
# `prop:ribbon-outer` for the charts whose parent has at least two rows

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`prop:ribbon-outer`): "at positive width `prop:spanning` and the nonspanning arguments give the
initial inclusion in both readings; reflection gives the terminal inclusion".

`atMostTwoVaryRibbon_of_selIncl` and `propRibbonOuter_of_selIncl` (`RibbonJoin`) take a hypothesis
`hrows` asked of every chart: that the parent of the chart is a translate of a `Profile (r + 1)`.
No
hypothesis of this form holds for every chart: a chart whose parent lies in one row (a row outer
with a row mark) has a parent with one row, and a `Profile (r + 1)` has at least two (`Probes`,
`no_global_rows`).  So those two theorems are vacuous as stated.  The statements here ask the
profile only of the chart at hand (`HasProfile F`: `F` is a translate of the cells of a
`Profile (r + 1)`, equivalently `F` is connected with at least two rows):

* `atMostTwoVary_chart_of_selIncl`: at most two labeled residues of every connected mate of `F`
  vary, for one ribbon chart of `F`;
* `PropRibbonOuterRows`: `PropRibbonOuter` restricted to the charts whose parent has a profile;
* `propRibbonOuterRows_of_selIncl`: `PropRibbonOuterRows` from `RibbonSelIncl`.

At width `0` the inclusions of `RibbonSelIncl` hold without hypothesis and carry no information: the
window `[a, a]` has the single position `a`, the row `0` is not a selected row and the turned
reading has no selected column at the last position, so `I_0` is empty, and `C_a ⊆ {0} ∪ C_0`
holds because `a + 0` is the position `0` of the window (`incl_width_zero`).  The paper's
`sec:heads` takes positive width; the content of `RibbonSelIncl` is at `w > 0`.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words PowerSeries
  SkewRestorationClock

/-- The diagram `F` is a translate of the cells of a profile with at least two rows. -/
def HasProfile (F : Diagram) : Prop :=
  ∃ (r : ℕ) (PF : Profile (r + 1)) (v : ℤ × ℤ), F = translate v PF.cells

/-- **At most two varying residues for one ribbon chart from the head inclusions.** -/
theorem atMostTwoVary_chart_of_selIncl (hsel : RibbonSelIncl) {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) (hD : IsRibbon χ.D)
    (hrowF : HasProfile F)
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



/-- `prop:ribbon-outer` for the charts whose parent has a profile. -/
def PropRibbonOuterRows : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
    IsRibbon χ.D → HasProfile F →
    ∀ H : Diagram, IsConnectedSkew H → cellSchur H = cellSchur F →
      (Words.diagramVariesSet H p).card = 2 ∧
      ∃ χ' : Chart, IsProperLegalOfPitch χ' p ∧ χ'.IsChartOf H ∧
        χ'.ω.width = χ.ω.width ∧ span χ'.D = span χ.D ∧ span χ'.ω.E = p + χ.ω.width ∧
        2 ≤ χ'.D.card ∧ χ'.D.card < F.card ∧ 2 ≤ χ'.ω.E.card ∧ χ'.ω.E.card < F.card

/-- **`prop:ribbon-outer` for the charts whose parent has a profile, from the head inclusions.** -/
theorem propRibbonOuterRows_of_selIncl (hsel : RibbonSelIncl) : PropRibbonOuterRows := by
  intro F χ p hχ hF hD hrowF H hH hS
  have hV := atMostTwoVary_chart_of_selIncl hsel hχ hF hD hrowF hH hS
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

theorem zero_notMem_image_properRow {n : ℕ} (P : Profile n) :
    (0 : Fin (Prof.span P + 1)) ∉ Finset.univ.image (Prof.properRow P) := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  intro j h
  have h1 := congrArg Fin.val h
  have h2 := P.xi_pos j.succ
  simp only [Prof.properRow, Prof.rowIdx, Fin.val_zero] at h1
  omega

theorem last_notMem_image_properCol {n : ℕ} (P : Profile n) :
    Fin.last (Prof.span P) ∉ Finset.univ.image (Prof.properCol P) := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  intro j h
  have h1 := congrArg Fin.val h
  have h2 := P.zeta_nonneg j.castSucc
  have h3 := P.xi_sub_zeta j.castSucc
  have h4 := P.r_pos j.castSucc
  have h5 := P.xi_strictAnti.antitone (Fin.zero_le j.castSucc)
  simp only [Prof.properCol, Prof.colIdx, Fin.val_last, Prof.span] at h1
  omega

/-- **The inclusions at width `0`.**  For `χ.ω.width = 0` the two parts of `RibbonSelIncl` hold for
every profile and every window: the row `0` is not a selected row and the last position is not a
selected column. -/
theorem incl_width_zero {r : ℕ} (PH : Profile (r + 1)) {a : ℕ} (h0 : 0 + (0 + 1) ≤ Prof.span PH + 1)
    (ha : a + (0 + 1) ≤ Prof.span PH + 1) :
    Incl 0 a h0 ha (Finset.univ.image (Prof.properCol PH)) (Finset.univ.image (Prof.properRow PH)) ∧
    Incl 0 a h0 ha ((Finset.univ.image (Prof.properRow PH)).map Fin.revPerm.toEmbedding)
      ((Finset.univ.image (Prof.properCol PH)).map Fin.revPerm.toEmbedding) := by
  have hx : ∀ x : Fin (0 + 1), x = 0 := fun x => Fin.ext (by have := x.2; omega)
  refine ⟨⟨fun x hx' => ?_, fun x _ => Finset.mem_insert.mpr (Or.inl (hx x))⟩,
    ⟨fun x hx' => ?_, fun x _ => Finset.mem_insert.mpr (Or.inl (hx x))⟩⟩
  · exfalso
    have : x = 0 := hx x
    subst this
    exact zero_notMem_image_properRow PH (Finset.mem_filter.mp hx').2
  · exfalso
    have hx0 : x = 0 := hx x
    subst hx0
    have h1 : (0 : Fin (Prof.span PH + 1)) ∈
        (Finset.univ.image (Prof.properCol PH)).map Fin.revPerm.toEmbedding :=
      (Finset.mem_filter.mp hx').2
    rw [Finset.mem_map_equiv] at h1
    apply last_notMem_image_properCol PH
    simpa using h1

end SkewRestorationClock.Ribbon
