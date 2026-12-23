/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/CoveredMateComponent.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Domino.RibbonInterior
import SkewRestorationClock.Windows.BordersWinCoveredGeneric
import SkewRestorationClock.Windows.BordersWinCellSchur
import SkewRestorationClock.Strip.WordsLargeBridge

/-!
# The covered heads of a large component of a mate of a chart source

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): the heads of a large component of the mate are covered by a matched component.

`covered_of_mate_component`: for a proper legal chart `χ` of pitch `p` and width `w`, a source `P₁`
(cells a translate of the parent), a mate `P₂` with the same Schur function and a large positive
component `[A, B]` of the flags of `P₂`, there are `a`, `l ≥ 1` with `A = a p`, `B = (a + l) p + w`,
and `CoveredHeadAtP` at every head `j ∈ [a, a + l]` of `P₂.cells`.

* `l ≥ 2`: `coveredHeadAtP_of_setting`, with the `Setting` of the component
  (`setting_of_component_of_chart`), the window agreement (`windows_of_chart`) and the source
  occurrence on the grid (`occOnGrid_of_largeHeights_len`).
* `l = 1` (a cell): the matched component is the component itself; its sandwich is the named input
  `CellSandwich` (the terminal support of a cell component in its initial support, the content of
  `prop:admission`), its function is `s_E` (`cellSchur_mate_comp_eq_E`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows SkewRestorationClock.Grid SkewRestorationClock.Words
  SkewRestorationClock.Strip

/-- **The sandwich of a cell component**: a connected diagram of span `p + w` with the end windows
of the mate and the function of the inner has its terminal head support inside its initial one. -/
def CellSandwich (E H : Diagram) (p w : ℕ) : Prop :=
  ∀ Y : Diagram, IsConnectedSkew Y → span Y = 1 * p + w → Windows.WindowsAgree p Y H →
    cellSchur Y = cellSchur E → HeadSandwich Y p w 1

set_option maxHeartbeats 1600000 in
/-- **The heads of a large component of a mate are covered.** -/
theorem covered_of_mate_component {χ : Chart} {p w : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hwid : χ.ω.width = w) {r : ℕ} {P₁ P₂ : Profile (r + 1)} {v : ℤ × ℤ}
    (hF : P₁.cells = translate v χ.parent) (hS : P₁.schur = P₂.schur)
    (hC : CellSandwich χ.ω.E P₂.cells p w) {A B : ℕ}
    (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hlarge : p ≤ B - A) :
    ∃ a l : ℕ, 1 ≤ l ∧ A = a * p ∧ B = (a + l) * p + w ∧ ∀ j, a ≤ j → j ≤ a + l →
      CoveredHeadAtP χ.parent.card χ.ω.E P₂.cells p w j := by
  classical
  have hP := properDet_eq_of_schur hS
  have hχ0 := hχ
  obtain ⟨hχ', hper⟩ := hχ
  have hω : χ.ω.IsLegal := hχ'.2.2.2
  have hD : IsConnectedSkew χ.D := hχ'.1
  have hωp : χ.ω.period = (p : ℤ) := by rw [← hper]; rfl
  have hch : χ.IsChartOf χ.parent := ⟨0, (SkewGluing.translate_zero).symm⟩
  obtain ⟨-, -, hM, hp2, hw0⟩ := hχ0.span_data hch
  have hw : w < p := hwid ▸ hw0
  -- the grid
  have hgrid := largeOnGrid_of_chart hχ0 hF hwid hS hP
  obtain ⟨a, l, hA, hB⟩ := hgrid A B h0 hlarge
  have hl1 : 1 ≤ l := by
    by_contra hl
    have : l = 0 := by omega
    subst this
    rw [hA, hB] at hlarge
    have : (a + 0) * p + w - a * p = w := by rw [Nat.add_zero]; omega
    omega
  have hs : B - A = l * p + w := by
    rw [hA, hB]
    have : (a + l) * p = a * p + l * p := by ring
    omega
  refine ⟨a, l, hl1, hA, hB, fun j haj hjl => ?_⟩
  obtain ⟨S, hocc, -⟩ : ∃ S : Windows.Setting p w (B - A) (compProfile h0).schur P₁ P₂,
      (∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = A) ∧ True := by
    obtain ⟨S, h1, -⟩ := setting_of_component_of_chart hχ0 hF hwid hS hP h0 hlarge
    exact ⟨S, h1, trivial⟩
  obtain ⟨i, hi, hiA⟩ := hocc
  have hspP : Prof.span P₁ = span χ.D * p + χ.ω.width :=
    span_profile_composite P₁ hω hωp hD hF
  have hN : span P₁.cells = span χ.D * p + w := by
    have e : span P₁.cells = Prof.span P₁ := by
      unfold Prof.span; exact (Prof.span_cells (P := P₁))
    rw [e, hspP, hwid]
  have hW := windows_of_chart S hχ' ⟨v, hF⟩ hper hwid hp2 hM hw (by omega) hN hl1
    (by rw [hs, hwid]) 
  have hps : p ≤ B - A := hlarge
  have hk : 0 < S.O₁.r := S.O₁.r_pos
  have hv : ∃ v', χ.ω.compose χ.D = translate v' P₁.cells := ⟨-v, eq_translate_symm hF⟩
  have hLH : LargeHeights (χ.ω.compose χ.D) p w (Prof.span P₁) := by
    have := chart_largeHeights hχ0 hF
    rwa [hwid] at this
  have hspan : Prof.span P₁ = span χ.D * p + w := by rw [hspP, hwid]
  obtain ⟨c, hcc, -, -⟩ := occOnGrid_of_largeHeights_len hv hspan hLH hl1 hs S.O₁ 1 le_rfl
    (by have := S.O₁.r_pos; omega)
  have hcells : P₁.cells = translate v (χ.ω.compose χ.D) := hF
  by_cases hl2 : 2 ≤ l
  · obtain ⟨a', ha', hcov⟩ := coveredHeadAtP_of_setting S (ω := χ.ω) (A := χ.D) hω hωp hp2 hD
      hχ' hcells hl2 hs hwid hW hi hk (a₁ := c) (k := 0) hcc
    have hpp : 0 < p := by omega
    have haa : a = a' := by
      have : a * p = a' * p := by rw [← hA, ← hiA, ha']
      exact Nat.eq_of_mul_eq_mul_right hpp this
    subst haa
    exact hcov j haj hjl
  · have hl : l = 1 := by omega
    subst hl
    obtain ⟨a₂, ha₂, he, hcomp, -⟩ := S.mateWindowWords_of_windows hW hps hi
    have hc := S.O₂.flags.comp i hi
    have hcell : S.cellOf (i + 1) = (compProfile hc).cells := by
      simp only [Setting.cellOf, hi, dite_true]
    have hcong : (compProfile hc).cells = (compProfile hcomp).cells :=
      compProfile_cells_congr hc ha₂ rfl hcomp
    have hWA : WindowsAgree p (compProfile hc).cells P₂.cells := by
      have := hW (i + 1) (by omega)
      rwa [hcell] at this
    have hpp : 0 < p := by omega
    have haa : a = a₂ := by
      have : a * p = a₂ * p := by rw [← hA, ← hiA, ha₂]
      exact Nat.eq_of_mul_eq_mul_right hpp this
    subst haa
    have hbspan : S.O₂.e i < Prof.span P₂ := rows_lt_span P₂ (posComp_b hc).1
    -- the function of the cell
    have hc₁ := S.O₁.flags.comp 0 hk
    have he₁ := S.O₁.e_eq 0 hk
    have hb₁ : S.O₁.e 0 = (c + 1) * p + χ.ω.width := by
      rw [he₁, zero_add, hcc, hs, hwid]; ring
    have hsrc := cellComp_cellSchur_eq_E P₁ hω hωp hp2 hD hcells hc₁ (a := c) (by rw [hcc]) hb₁
    have hsch : cellSchur (compProfile hc).cells = cellSchur χ.ω.E :=
      (cellSchur_comp_occ_eq S.O₂ S.O₁ hi hk).trans hsrc
    have hspY : span (compProfile hc).cells = 1 * p + w := by
      have e : span (compProfile hc).cells = Prof.span (compProfile hc) := by
        unfold Prof.span; exact (Prof.span_cells (P := compProfile hc))
      rw [e, span_compProfile hc]
      omega
    refine ⟨(compProfile hc).cells, a, 1, haj, hjl, le_rfl, isConnectedSkew_compProfile _, hspY,
      hWA, ?_, Or.inl ⟨rfl, hC _ (isConnectedSkew_compProfile _) hspY hWA hsch, hsch⟩⟩
    rw [hcong]
    exact headSupp_covered_eq P₂ hcomp (by rw [he]; omega) haj hjl

/-- The head supports of a diagram are invariant under translation. -/
theorem headSupp_translate {H : Diagram} (hH : IsConnectedSkew H) (v : ℤ × ℤ) (p w j : ℕ) :
    headSupp (translate v H) p w j = headSupp H p w j := by
  unfold headSupp
  have hx : ∀ k, wordX (translate v H) k = wordX H k := fun k => Operators.wordX_translate v hH k
  have hy : ∀ k, wordY (translate v H) k = wordY H k := fun k => Operators.wordY_translate v hH k
  have e1 : wordX (translate v H) = wordX H := funext hx
  have e2 : wordY (translate v H) = wordY H := funext hy
  rw [e1, e2]

/-- **`WindowsAgree` is invariant under translation of the second diagram.** -/
theorem windowsAgree_translate_right {Y H : Diagram} (hH : H.Nonempty) (v : ℤ × ℤ) {p : ℕ}
    (h : WindowsAgree p Y H) : WindowsAgree p Y (translate v H) := by
  obtain ⟨⟨u, hu⟩, ⟨u', hu'⟩⟩ := h
  refine ⟨⟨u - v, ?_⟩, ⟨u' - v, ?_⟩⟩
  · rw [firstWindow_translate hH, translate_translate_eq, hu]
    congr 1; ext <;> simp
  · rw [lastWindowP_translate hH, translate_translate_eq, hu']
    congr 1; ext <;> simp

/-- **`CoveredHeadAtP` for a translate.** -/
theorem coveredHeadAtP_translate {n : ℕ} {E H : Diagram} (hH : IsConnectedSkew H) (v : ℤ × ℤ)
    {p w j : ℕ} (h : CoveredHeadAtP n E H p w j) : CoveredHeadAtP n E (translate v H) p w j := by
  obtain ⟨Y, a, l, h1, h2, hl, hY, hN, hwin, hj, hc⟩ := h
  exact ⟨Y, a, l, h1, h2, hl, hY, hN, windowsAgree_translate_right hH.2.1 v hwin,
    by rw [hj, headSupp_translate hH], hc⟩

end SkewRestorationClock.Domino
