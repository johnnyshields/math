/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionComponentFlags.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeActionTurnedCell
import SkewRestorationClock.Grid.TrialMixedK
import SkewRestorationClock.Cell.AdmissionWindows
import SkewRestorationClock.Grid.ChartChildren
import SkewRestorationClock.Grid.EndCutsLt
import SkewRestorationClock.Grid.FreeHeadsHeld

/-!
# The window flags of a large component from its child data

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`) and the cell setting of «Admitting a mark on a single copy» (`sec:cell`): the first and
last `p`-windows of a large component of the mate agree with those of the mate.

`flags_of_window_words`: if the words of the mate at `g + k` are those at `k` and at `y - k` those at
`span - k` for `0 ≤ k < p`, the four window flags `hC hI hCT hIT` of the positive component `[g, y]`
hold.  `component_flags_of_childData`: the words hold for the interval of a child `ω ∘ D` of the mate
(`ChildData`) when the end windows of the mate agree with the inner of `ω` (`WindowsAgree p ω.E P.cells`),
by `windowsAgree_composite_inner` and `words_of_windowsAgree`.  No private bit is needed: the private
positions of the first and last windows belong to the child's own composite.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Cell SkewRestorationClock.Compensation SkewRestorationClock.Domino
  SkewRestorationClock.Probes
  PowerSeries Matrix

theorem flags_of_window_words {n : ℕ} (P : Profile n) {g y p w : ℕ} (hyd : g + p ≤ y)
    (hpc : IsPosComp (profRows P, profCols P) g y) (hpP : p ≤ Prof.span P) (hwp : w < p)
    (hF : ∀ k, k < p → wordX P.cells (g + k) = wordX P.cells k ∧
      wordY P.cells (g + k) = wordY P.cells k)
    (hL : ∀ k, k < p → wordX P.cells (y - k) = wordX P.cells (Prof.span P - k) ∧
      wordY P.cells (y - k) = wordY P.cells (Prof.span P - k)) :
    (∀ c, 1 ≤ c → c < p → (c ∈ profCols P ↔ g + c ∈ profCols P)) ∧
    (∀ c, c < p → (c ∈ profRows P ↔ g + c ∈ profRows P)) ∧
    (∀ c, 1 ≤ c → c < p → (Prof.span P - c ∈ profRows P ↔ y - c ∈ profRows P)) ∧
    (∀ c, c < p → (Prof.span P - c ∈ profCols P ↔ y - c ∈ profCols P)) := by
  have hys : y < Prof.span P := rows_lt_span P (posComp_b hpc).1
  have colI : ∀ k, k ≤ Prof.span P → k ≠ 0 → (k ∈ profCols P ↔ wordY P.cells k = 1) :=
    fun k hk h0 => ⟨fun h => ((word_col_iff_mem P hk).2 h).1, fun h => (word_col_iff_mem P hk).1 ⟨h, h0⟩⟩
  have rowI : ∀ k, k ≤ Prof.span P → k ≠ Prof.span P → (k ∈ profRows P ↔ wordX P.cells k = 1) :=
    fun k hk h0 => ⟨fun h => ((word_row_iff_mem P hk).2 h).1, fun h => (word_row_iff_mem P hk).1 ⟨h, h0⟩⟩
  refine ⟨fun c h1 h2 => ?_, fun c h2 => ?_, fun c h1 h2 => ?_, fun c h2 => ?_⟩
  · rw [colI c (by omega) (by omega), colI (g + c) (by omega) (by omega), (hF c h2).2]
  · rw [rowI c (by omega) (by omega), rowI (g + c) (by omega) (by omega), (hF c h2).1]
  · rw [rowI _ (by omega) (by omega), rowI (y - c) (by omega) (by omega), (hL c h2).1]
  · rw [colI _ (by omega) (by omega), colI (y - c) (by omega) (by omega), (hL c h2).2]

/-- **The window flags of the interval of a child.** -/
theorem component_flags_of_childData {n : ℕ} (P : Profile n) {ω : MarkedInner} {p ai : ℕ}
    {Di : Diagram} (hω : ω.IsLegal) (hper : ω.period = p) (hDi : IsConnectedSkew Di)
    (hKwin : WindowsAgree p ω.E P.cells) (hcd : ChildData P ω p Di ai) :
    (∀ c, 1 ≤ c → c < p → (c ∈ profCols P ↔ ai * p + c ∈ profCols P)) ∧
    (∀ c, c < p → (c ∈ profRows P ↔ ai * p + c ∈ profRows P)) ∧
    (∀ c, 1 ≤ c → c < p → (Prof.span P - c ∈ profRows P ↔
      (ai + span Di) * p + ω.width - c ∈ profRows P)) ∧
    (∀ c, c < p → (Prof.span P - c ∈ profCols P ↔ (ai + span Di) * p + ω.width - c ∈ profCols P)) := by
  obtain ⟨hwords, hpc⟩ := hcd
  have hw := width_lt_of_legal hω hper
  have hp0 : 0 < p := by omega
  have hB := hω.isConnectedSkew_compose hDi
  have hE : IsConnectedSkew ω.E := hω.1.1
  have hspB : span (ω.compose Di) = span Di * p + ω.width := span_compose_nat hω hper hDi
  have hspE : span ω.E = p + ω.width := by
    have h : (span ω.E : ℤ) = ω.period + ω.width := hω.1.span_eq
    rw [hper] at h
    exact_mod_cast h
  have hDpos := Words.span_pos hDi
  have hPc := P.isConnectedSkew_cells
  have hbs : (ai + span Di) * p + ω.width < Prof.span P := rows_lt_span P (posComp_b hpc).1
  have hspan1 : p ≤ span Di * p := Nat.le_mul_of_pos_left p hDpos
  have hpP : p ≤ Prof.span P := by
    have : (ai + span Di) * p ≥ span Di * p := Nat.mul_le_mul_right p (by omega)
    omega
  have hspPc : span P.cells = Prof.span P := Prof.span_cells
  have hwinB : WindowsAgree p (ω.compose Di) ω.E :=
    windowsAgree_composite_inner (u := 0) hω hDi hper (by rw [translate_zero])
  obtain ⟨b1, b2⟩ := words_of_windowsAgree hB hE hp0 (by omega) (by omega) hwinB
  obtain ⟨e1, e2⟩ := words_of_windowsAgree hE hPc hp0 (by omega) (by omega) hKwin
  have hyd : ai * p + p ≤ (ai + span Di) * p + ω.width := by
    have : (ai + span Di) * p = ai * p + span Di * p := by ring
    omega
  have hgb : ∀ j, j ≤ span Di * p + ω.width → wordX P.cells (ai * p + j) = wordX (ω.compose Di) j ∧
      wordY P.cells (ai * p + j) = wordY (ω.compose Di) j := fun j hj => hwords j (by omega)
  have hyeq : (ai + span Di) * p + ω.width = ai * p + (span Di * p + ω.width) := by ring
  refine flags_of_window_words P (g := ai * p) (y := (ai + span Di) * p + ω.width) hyd hpc hpP
    (by omega) ?_ ?_
  · intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · have h0 := hgb 0 (by omega)
      rw [Nat.add_zero] at h0
      rw [Nat.add_zero, h0.1, h0.2, wordX_zero, wordX_zero, wordY_zero, wordY_zero]
      exact ⟨rfl, rfl⟩
    · have a1 := hgb k (by omega)
      have a2 := b1 k hk1 hk
      have a3 := e1 k hk1 hk
      rw [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
      exact ⟨rfl, rfl⟩
  · intro k hk
    rw [hyeq]
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · have h0 := hgb (span Di * p + ω.width) le_rfl
      have hB1 := wordX_span hB
      have hB2 := wordY_span hB
      rw [hspB] at hB1 hB2
      rw [Nat.sub_zero, Nat.sub_zero, h0.1, h0.2, hB1, hB2, ← hspPc, wordX_span hPc,
        wordY_span hPc]
      exact ⟨rfl, rfl⟩
    · have a1 := hgb (span Di * p + ω.width - k) (by omega)
      have a2 := b2 k hk1 hk
      have a3 := e2 k hk1 hk
      have e : ai * p + (span Di * p + ω.width - k) = ai * p + (span Di * p + ω.width) - k := by
        omega
      rw [e] at a1
      rw [hspB] at a2
      rw [hspPc] at a3
      rw [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
      exact ⟨rfl, rfl⟩

/-- **`FreeNative` of the free head `a` whose mirror head is the end of a one-cell large component,
with no flag hypothesis.**  The component is `LargeComp P₂ p w a₀ 1` with `a₀ + 1 + a = M`; its child
data over the mark of the chart come from `chart_source_children`, and its window flags from
`component_flags_of_childData`. -/
theorem lem_free_action_native_of_oneCell {r p w M a a₀ : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hl : p ≤ B - A)
    (ha : a = 1 ∨ a * p + w = B - A)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    (hKwin : WindowsAgree p χ.ω.E P₂.cells)
    (hfree : ∀ a₀ l, LargeComp P₂ p w a₀ l → ¬ (a₀ ≤ a ∧ a ≤ a₀ + l))
    (hcell : B - A = p + w → FreeHeadActionTied P₂ p M a w)
    (hc1 : LargeComp P₂ p w a₀ 1) (hmir : a₀ + 1 + a = M) :
    FreeNative P₂ χ.ω p M a := by
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  have hω : χ.ω.IsLegal := hχ.2.2.2
  have hωp : χ.ω.period = (p : ℤ) := by rw [← hper]; rfl
  have hKspan : span χ.ω.E = p + w := by
    have hspE : (span χ.ω.E : ℤ) = χ.ω.period + χ.ω.width := hω.1.span_eq
    rw [hωp, hwid] at hspE
    exact_mod_cast hspE
  rw [hspD, hwid] at hspF
  rw [hwid] at hwp
  rw [hspD] at hM2
  have hspP₂ : Prof.span P₂ = M * p + w :=
    (span_eq_of_schur_eq' P₂ P₁ hS.symm).trans ((Prof.span_cells (P := P₁)).symm.trans hspF)
  obtain ⟨-, hkids⟩ := chart_source_children hS hχ hch hper hwid hspD hIH hω hωp hKspan hKwin
  obtain ⟨D, hD, hsD, hcd⟩ := hkids_of_charts (ω := χ.ω) (p := p) (w := w) hω hωp hkids a₀ 1 hc1
  have hflags := component_flags_of_childData P₂ hω hωp hD hKwin hcd
  obtain ⟨-, hpc⟩ := hcd
  rw [hsD, hwid] at hpc
  rw [hsD, hwid] at hflags
  obtain ⟨hC, hI, hCT, hIT⟩ := hflags
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  obtain ⟨⟨-, cwT⟩, ⟨cp, cpT⟩, -, -⟩ := chart_source_end_cuts_of_lt (M' := M') (P₁ := P₁)
    (P₂ := P₂) hS hχ hch hper hwid hp2 (by omega) hwp hspF
  have hyb : (a₀ + 1) * p + w = a₀ * p + (p + w) := by ring
  refine lem_free_action_native_of_cell hS hχ hch hper hwid (by rw [← hspD]) h0 hl ha hIH hKwin hfree
    hcell (g := a₀ * p) (y := (a₀ + 1) * p + w) (by omega) ?_ hpc hyb ?_ cwT cp cpT hC hI hCT hIT
  · have := rows_lt_span P₂ (posComp_b hpc).1
    omega
  · rw [hspP₂]
    have : (M' + 1) * p = (a₀ + 1 + a) * p := by rw [hmir]
    have e2 : (a₀ + 1 + a) * p = (a₀ + 1) * p + a * p := by ring
    omega

/-- **The `N = 20` pair, head `1`, with no flag hypothesis**: the mirror head `5` is the end of the
one-cell large component `a₀ = 4`. -/
theorem n20_free_native_of_oneCell : FreeNative pairMate pairChart.ω 3 6 1 :=
  lem_free_action_native_of_oneCell (r := 8) (p := 3) (w := 2) (M := 6) (a := 1) (a₀ := 4)
    (P₁ := pairSrc) (P₂ := pairMate) pairSchur pairChart_proper pairChart_chartOf
    pairChart_facts.1 pairChart_facts.2.1 pairChart_facts.2.2 (A := 6) (B := 11) pairMate_comp1
    (by norm_num) (Or.inl rfl) pair_hIH pair_hKwin pairMate_head1_free
    (fun hc' => lem_free_action_cell_tied (r := 8) (p := 3) (w := 2) (M := 6) (P₁ := pairSrc)
      (P₂ := pairMate) pairSchur pairChart_proper pairChart_chartOf pairChart_facts.1
      pairChart_facts.2.1 pairChart_facts.2.2 (A := 6) (B := 11) pairMate_comp1 (by norm_num) hc'
      pair_hIH (Or.inl pair_hKwin) pairMate_head1_free)
    (pairMate_largeComp_iff.2 (Or.inr ⟨rfl, rfl⟩)) (by norm_num)

end SkewRestorationClock.Grid
