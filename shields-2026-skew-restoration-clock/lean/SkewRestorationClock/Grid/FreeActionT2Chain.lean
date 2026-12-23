/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.FreeActionA1
import SkewRestorationClock.Grid.FreeActionT2Swap

/-!
# `lem:free-action` at the exchanged T2 pair: the instance of `lem_free_action_a1`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, `a = 1`, `t = 2`).

`t2_swap_free_action` is `lem_free_action_a1` for the source `t2Mate` (chart `⟨t2OuterM, pairMark⟩`)
and the mate `t2Src` (`p = 3`, `w = 2`, `M = 5`, span `17`, one large component `[6, 14]`, `t = 2`,
head `1` free): the induction hypothesis `t2Src_hIH`, the windows `t2Src_hKwin` and the freeness
`t2Src_head1_free` are the only pair-specific inputs.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows SkewRestorationClock.Strip SkewRestorationClock.Cell PowerSeries Matrix

theorem t2_swap_free_action :
    ∃ EL : EndData 3 1, EL.ω = pairMark ∧
      ∃ (cs : AttachCase) (s₀ t₀ : ℕ) (R₀ C₀ : Finset ℕ), IsBase cs s₀ t₀ R₀ C₀ ∧
        ∀ (L₀ : Matrix (Fin (EL.ω.width + 1)) (Fin (EL.ω.width + 1)) LambdaField)
          (_ : IsPaddedInverse (mulMat EL.ω.width jtSeries) L₀
            (Finset.univ.filter fun c : Fin (EL.ω.width + 1) =>
              (c : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).2)
            (Finset.univ.filter fun r : Fin (EL.ω.width + 1) =>
              (r : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).1)),
        ∀ x, rhoRow EL.ω.width (endGram t2Src EL.ω.width 5 3) ⬝ᵥ x = 0 →
          projOpOf (Operators.blk (Prof.properPaddedInverse t2Src) (1 * 3) (1 * 3)
              (EL.ω.width + 1))
            jtSeries (unitU EL.ω.width (endBoardInit t2Src EL.ω.width) jtSeries) *ᵥ x =
          projOpOf L₀ jtSeries
            (unitU EL.ω.width (endBoardInit t2Src EL.ω.width) jtSeries) *ᵥ x :=
  lem_free_action_a1 (r := 7) (p := 3) (w := 2) (M := 5) (P₁ := t2Mate) (P₂ := t2Src) t2Schur
    t2SwapChart_proper t2SwapChart_chartOf t2SwapChart_facts.1 t2SwapChart_facts.2.1
    t2SwapChart_facts.2.2 (A := 6) (B := 14) t2Src_comp (by norm_num) (by norm_num) t2Src_hIH
    t2Src_hKwin (fun a₀ l h => t2Src_head1_free a₀ l h)

end SkewRestorationClock.Grid
