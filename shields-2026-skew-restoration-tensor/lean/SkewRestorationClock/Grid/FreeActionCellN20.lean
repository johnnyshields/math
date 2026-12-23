/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionCellN20.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.FreeActionCell
import SkewRestorationClock.Grid.ChartSourceWitness20
import SkewRestorationClock.Grid.FreeHeadsHeld

/-!
# `lem:free-action` at the `N = 20` pair, `a = t = 1`: the instance of `lem_free_action_cell`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, `a = 1`, `B - A = p + w`).

`n20_free_action_cell` is `lem_free_action_cell` for the chart source `pairMark' ∘ srcOuter`
(`p = 3`, `w = 2`, `M = 6`, span `20`), the mate `pairMate` and its positive component `[6, 11]`
(`B - A = 5 = p + w`).  Every hypothesis is a theorem: the Schur functions agree (`pairSchur`), the chart
(`pairChart_proper`, `pairChart_chartOf`), the induction hypothesis (`pair_hIH`), the windows
(`pair_hKwin`), the freeness of the head `1` (`pairMate_largeComp_iff`: the large components start at
`a₀ = 2, 4`) and the mark `pairMark'` (case `VV`).  It is the non-vacuity witness of the cell case.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Cell PowerSeries Matrix

theorem pairMate_head1_free : ∀ a₀ l, LargeComp pairMate 3 2 a₀ l → ¬ (a₀ ≤ 1 ∧ 1 ≤ a₀ + l) := by
  intro a₀ l h
  rcases pairMate_largeComp_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega

theorem n20_free_action_cell :
    ∃ (cs : AttachCase) (s₀ t₀ : ℕ) (R₀ C₀ : Finset ℕ), IsBase cs s₀ t₀ R₀ C₀ ∧
      ∀ (L₀ : Matrix (Fin (2 + 1)) (Fin (2 + 1)) LambdaField)
        (_ : IsPaddedInverse (mulMat 2 jtSeries) L₀
          (Finset.univ.filter fun c : Fin (2 + 1) => (c : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).2)
          (Finset.univ.filter fun r : Fin (2 + 1) => (r : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).1)),
      ∀ x, rhoRow 2 (endGram pairMate 2 6 3) ⬝ᵥ x = 0 →
        projOpOf (Operators.blk (Prof.properPaddedInverse pairMate) (1 * 3) (1 * 3) (2 + 1)) jtSeries
          (unitU 2 (endBoardInit pairMate 2) jtSeries) *ᵥ x =
        projOpOf L₀ jtSeries (unitU 2 (endBoardInit pairMate 2) jtSeries) *ᵥ x :=
  lem_free_action_cell (r := 8) (p := 3) (w := 2) (M := 6) (P₁ := pairSrc) (P₂ := pairMate)
    pairSchur pairChart_proper pairChart_chartOf pairChart_facts.1 pairChart_facts.2.1
    pairChart_facts.2.2 (A := 6) (B := 11) pairMate_comp1 (by norm_num) (by norm_num)
    pair_hIH (Or.inl pair_hKwin) pairMate_head1_free

end SkewRestorationClock.Grid
