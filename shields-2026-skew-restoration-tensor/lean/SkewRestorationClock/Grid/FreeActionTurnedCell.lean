/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionTurnedCell.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.FreeActionPairedAuto
import SkewRestorationClock.Cell.CellStartOfComp
import SkewRestorationClock.Cell.FreeStopStartCell
import SkewRestorationClock.Grid.FreeActionCellN20
import SkewRestorationClock.Cell.Pair20MateGram

/-!
# The turned head at the end of a one-cell component has native positive rows

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, second sentence: "the covered principal `P`-block has native positive rows") and
`lem:cell-blocks` (`eq:cell-blocks`, first head).

A positive component `[g, y]`, `y = g + p + w`, of the proper flags of `P` with the window flags of
the first and last windows is a cell of the plain read at `g` and of the turned read at
`span - y` (`cellStartY_turn_of_posComp`).  `headDev_turned_of_cell`: at that turned start the
row-deleted deviation of the turned board vanishes (`start_block_initial`).
`lem_free_action_native_of_cell`: for the free head `a` of a chart source and Schur mate whose
mirror head `M - a` is the end head of such a one-cell component, `FreeNative` holds with no
hypothesis on the positive rows: the plain deviation follows from the paired sum, which holds for
Schur-equal profiles (`pairedSumAt_of_profiles`), and the source deviations
(`source_headDev_zero`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Cell SkewRestorationClock.Compensation PowerSeries Matrix

theorem headDev_turned_of_cell {n p w a g y : ℕ} (P : Profile n) (hgy : g < y)
    (hy : y ≤ Prof.span P) (hpc : IsPosComp (profRows P, profCols P) g y)
    (hyd : y = g + (p + w)) (hwp : w < p) (ha : a * p = Prof.span P - y)
    (cwT : IsCut (antiT (Prof.properPaddedInverse P)) (w + 1))
    (cp : IsCut (Prof.properPaddedInverse P) p)
    (cpT : IsCut (antiT (Prof.properPaddedInverse P)) p)
    (hC : ∀ c, 1 ≤ c → c < p → (c ∈ profCols P ↔ g + c ∈ profCols P))
    (hI : ∀ c, c < p → (c ∈ profRows P ↔ g + c ∈ profRows P))
    (hCT : ∀ c, 1 ≤ c → c < p → (Prof.span P - c ∈ profRows P ↔ y - c ∈ profRows P))
    (hIT : ∀ c, c < p → (Prof.span P - c ∈ profCols P ↔ y - c ∈ profCols P)) :
    Cell.headDev (antiT (Prof.properPaddedInverse P)) p w a = 0 := by
  obtain ⟨C, I, W, g', y', R, hg, hcA, hC', hI', hs, -⟩ :=
    cellStartY_turn_of_posComp P hgy hy hpc hyd hwp cwT cp cpT hC hI hCT hIT
  obtain ⟨v, hv⟩ := start_block_initial R hcA cwT hC' hI' hs
  rw [hg, ← ha] at hv
  rw [headDev_zero_iff_rows]
  intro i hi k
  have := congrFun (congrFun hv i) k
  simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.add_apply] at this ⊢
  rw [this]
  simp [e0, Pi.single_apply, hi]

/-- **`FreeNative` of the free head `a` whose mirror head is the end of a one-cell component.** -/
theorem lem_free_action_native_of_cell {r p w M a g y : ℕ} {P₁ P₂ : Profile (r + 1)}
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
    (hgy : g < y) (hy : y ≤ Prof.span P₂) (hpc : IsPosComp (profRows P₂, profCols P₂) g y)
    (hyd : y = g + (p + w)) (hmir : a * p = Prof.span P₂ - y)
    (cwT : IsCut (antiT (Prof.properPaddedInverse P₂)) (w + 1))
    (cp : IsCut (Prof.properPaddedInverse P₂) p)
    (cpT : IsCut (antiT (Prof.properPaddedInverse P₂)) p)
    (hC : ∀ c, 1 ≤ c → c < p → (c ∈ profCols P₂ ↔ g + c ∈ profCols P₂))
    (hI : ∀ c, c < p → (c ∈ profRows P₂ ↔ g + c ∈ profRows P₂))
    (hCT : ∀ c, 1 ≤ c → c < p → (Prof.span P₂ - c ∈ profRows P₂ ↔ y - c ∈ profRows P₂))
    (hIT : ∀ c, c < p → (Prof.span P₂ - c ∈ profCols P₂ ↔ y - c ∈ profCols P₂)) :
    FreeNative P₂ χ.ω p M a := by
  obtain ⟨-, -, -, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hwid] at hwp
  exact lem_free_action_native_of_turned hS hχ hch hper hwid hspD h0 hl ha hIH hKwin hfree hcell
    (headDev_turned_of_cell P₂ hgy hy hpc hyd hwp hmir cwT cp cpT hC hI hCT hIT)

/-- **The `N = 20` pair, head `1`: the instance of `lem_free_action_native_of_cell`.**  The mirror head
`5` is the end of the one-cell component `[12, 17]`, and the only inputs are the held facts of the
pair. -/
theorem n20_free_native_of_cell :
    FreeNative pairMate pairChart.ω 3 6 1 := by
  have hsp : Prof.span pairMate = 20 := pairMate_span
  have hflags : (profRows pairMate, profCols pairMate) = (({2, 5, 8, 9, 11, 14, 15, 17, 18} :
      Finset ℕ), ({1, 3, 6, 7, 9, 12, 13, 15, 18} : Finset ℕ)) := pairMate_flags
  have hr : profRows pairMate = {2, 5, 8, 9, 11, 14, 15, 17, 18} := congrArg Prod.fst hflags
  have hc : profCols pairMate = {1, 3, 6, 7, 9, 12, 13, 15, 18} := congrArg Prod.snd hflags
  refine lem_free_action_native_of_cell (r := 8) (p := 3) (w := 2) (M := 6) (a := 1) (g := 12)
    (y := 17) (P₁ := pairSrc) (P₂ := pairMate) pairSchur pairChart_proper pairChart_chartOf
    pairChart_facts.1 pairChart_facts.2.1 pairChart_facts.2.2 (A := 6) (B := 11) pairMate_comp1
    (by norm_num) (Or.inl rfl) pair_hIH pair_hKwin pairMate_head1_free ?_ (by norm_num)
    (by rw [hsp]; norm_num) pairMate_comp2 (by norm_num) (by rw [hsp]) pairG_boardCuts.2
    pairG_boardCuts.1 pairG_boardCuts.2 ?_ ?_ ?_ ?_
  · intro hc'
    exact lem_free_action_cell_tied (r := 8) (p := 3) (w := 2) (M := 6) (P₁ := pairSrc)
      (P₂ := pairMate) pairSchur pairChart_proper pairChart_chartOf pairChart_facts.1
      pairChart_facts.2.1 pairChart_facts.2.2 (A := 6) (B := 11) pairMate_comp1 (by norm_num) hc'
      pair_hIH (Or.inl pair_hKwin) pairMate_head1_free
  · intro c h1 h2
    rw [hc]; interval_cases c <;> decide
  · intro c h2
    rw [hr]; interval_cases c <;> decide
  · intro c h1 h2
    rw [hsp, hr]; interval_cases c <;> decide
  · intro c h2
    rw [hsp, hc]; interval_cases c <;> decide

end SkewRestorationClock.Grid
