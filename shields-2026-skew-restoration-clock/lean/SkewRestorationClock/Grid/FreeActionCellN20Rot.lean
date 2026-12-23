/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.FreeActionCellN20
import SkewRestorationClock.Compensation.Comp2PairResidue

/-!
# `lem:free-action` at the `N = 20` pair, `a = t = 1`, second window disjunct

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, `a = 1`, `B - A = p + w`).

`n20_free_action_cell_rot` is `lem_free_action_cell` for the half-turned source `pairSrc^*` with the
chart `⟨srcOuter^*, pairMark'^*⟩` and the mate `pairMate`, through the second disjunct of the windows:
`WindowsAgree 3 (pairMark'^*)^*.E pairMate.cells` (`pair_hKwin`) and
`WindowsAgree 3 pairMark'^*.E pairMate^*.cells` (the half-turn of `pair_hKwin`).  Every hypothesis is a
theorem; the induction hypothesis does not involve the source.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Cell SkewRestorationClock.Compensation
  PowerSeries Matrix

/-- The induction hypothesis at the pair holds for every source: the large components of the mate have
span `p + w`. -/
theorem pair_hIH_any {n : ℕ} (P₁ : Profile n) :
    ∀ (A B : ℕ) (h0 : IsPosComp (profRows pairMate, profCols pairMate) A B), 3 ≤ B - A →
    ∀ (S : Setting 3 2 (B - A) (compProfile h0).schur P₁ pairMate) (k : ℕ),
    1 ≤ k → k ≤ S.O₂.r → 3 + 2 < span (S.cellOf k) →
    ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = 3 ∧ χ'.ω.width = 2 ∧
      χ'.IsChartOf (S.cellOf k) := by
  intro A B h0 hl S k hk1 hk hbig
  exfalso
  obtain ⟨hA, hB, hh⟩ := pairMate_posComp_lt h0
  have h5 : B - A = 5 := by
    rcases pairMate_comp_spans A hA B hB hh with h | h <;> omega
  rw [S.span_cellOf k hk, if_neg (by omega)] at hbig
  omega

theorem pairRotChart_proper : pairChart.rotate.IsProperLegal := pairChart_proper.rotate

theorem pairRotChart_chartOf : pairChart.rotate.IsChartOf pairSrc.rotate.cells := by
  obtain ⟨t, ht⟩ := SkewRibbonPeriod.Chart.isChartOf_rotate pairChart_proper
    (⟨0, by rw [translate_zero]; exact pairSrc_cells⟩ : pairChart.IsChartOf pairSrc.cells)
  obtain ⟨v', hv'⟩ := rotate_mate_cells pairSrc (H := pairSrc.cells) (v := 0)
    (by rw [translate_zero])
  refine ⟨-v' + t, ?_⟩
  have h1 : pairSrc.rotate.cells = translate (-v') (SkewGluing.rotate pairSrc.cells) := by
    rw [hv', translate_translate_eq, neg_add_cancel, translate_zero]
  rw [h1, ht, translate_translate_eq]

theorem pairMate_rot_windows : WindowsAgree 3 pairMark'.rotate.E pairMate.rotate.cells := by
  obtain ⟨u, hu⟩ := exists_translate_of_normalize_eq
    (show normalize (firstWindow 3 pairMark'.rotate.E) =
        normalize (firstWindow 3 pairMate.rotate.cells) by decide +kernel)
  obtain ⟨v, hv⟩ := exists_translate_of_normalize_eq
    (show normalize (lastWindowP 3 pairMark'.rotate.E) =
        normalize (lastWindowP 3 pairMate.rotate.cells) by decide +kernel)
  exact ⟨⟨u, hu⟩, ⟨v, hv⟩⟩

theorem n20_free_action_cell_rot :
    ∃ (cs : AttachCase) (s₀ t₀ : ℕ) (R₀ C₀ : Finset ℕ), IsBase cs s₀ t₀ R₀ C₀ ∧
      ∀ (L₀ : Matrix (Fin (2 + 1)) (Fin (2 + 1)) LambdaField)
        (_ : IsPaddedInverse (mulMat 2 jtSeries) L₀
          (Finset.univ.filter fun c : Fin (2 + 1) => (c : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).2)
          (Finset.univ.filter fun r : Fin (2 + 1) => (r : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).1)),
      ∀ x, rhoRow 2 (endGram pairMate 2 6 3) ⬝ᵥ x = 0 →
        projOpOf (Operators.blk (Prof.properPaddedInverse pairMate) (1 * 3) (1 * 3) (2 + 1)) jtSeries
          (unitU 2 (endBoardInit pairMate 2) jtSeries) *ᵥ x =
        projOpOf L₀ jtSeries (unitU 2 (endBoardInit pairMate 2) jtSeries) *ᵥ x :=
  lem_free_action_cell (r := 8) (p := 3) (w := 2) (M := 6) (P₁ := pairSrc.rotate)
    (P₂ := pairMate) (by rw [Profile.schur_rotate]; exact pairSchur)
    (χ := pairChart.rotate) pairRotChart_proper pairRotChart_chartOf
    (by change pairChart.ω.rotate.period = _; rw [MarkedInner.period_rotate]; exact pairChart_facts.1)
    (by change pairChart.ω.rotate.width = _; rw [MarkedInner.width_rotate]; exact pairChart_facts.2.1)
    (by change span (SkewGluing.rotate pairChart.D) = _; rw [span_rotate]; exact pairChart_facts.2.2)
    (A := 6) (B := 11) pairMate_comp1 (by norm_num) (by norm_num) (pair_hIH_any _)
    (Or.inr ⟨by change WindowsAgree 3 pairChart.ω.rotate.rotate.E _; rw [MarkedInner.rotate_rotate]; exact pair_hKwin,
      pairMate_rot_windows⟩)
    pairMate_head1_free

end SkewRestorationClock.Grid
