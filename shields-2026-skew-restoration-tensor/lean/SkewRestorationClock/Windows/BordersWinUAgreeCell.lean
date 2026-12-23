/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinUAgreeCell.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Windows.BordersWinSrc
import SkewRestorationClock.Windows.BordersWinUAgree

/-!
# The end inputs of the occurrences agree with those of the mate below `p`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "Starting with the forward parent input, division of the first border product by
that input fixes the opposite input of the first child.  Division of the child's intrinsic product
fixes its forward input.  Continue along the chain, and read it also in reverse."

`Setting.inputsC_of_ends` is the chain of that sentence for a `Setting` with `ParentCuts` and
`SourceEnds`: every forward input of an occurrence equals the parent's, and every turned input
equals the first one, exactly below `p` (`InputsC`).  `Setting.uAgreeBelow_cell` restates it as
`UAgreeBelow p (compProfile (comp i)) P₂`: the forward and turned inputs of the profile of the
occurrence `i` agree with those of the mate below `p`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon PowerSeries

variable {n₁ n₂ : ℕ} {p w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}

namespace Setting

variable (S : Setting p w s f P₁ P₂)

/-- **`InputsC` from the cuts and the ends of the source**: the division chain along the borders. -/
theorem inputsC_of_parentCuts (h : S.ParentCuts) (hsrc : S.ChainSource) : S.InputsC := by
  have B := S.concreteBlocks h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 hsrc
  have hc := S.chainC_of_hyp B.side (B.chain_hyp S.matchingC)
  exact S.inputsC_of_chain B.free hc

/-- **`InputsC` from the cuts and `SourceEnds`.** -/
theorem inputsC_of_ends (h : S.ParentCuts) (hends : S.SourceEnds) : S.InputsC :=
  S.inputsC_of_parentCuts h (S.chainSource_of_ends h.1 hends)

/-- **The inputs of the occurrence `i` agree with those of the mate below `p`.** -/
theorem uAgreeBelow_cell (hI : S.InputsC) {i : ℕ} (hi : i < S.O₂.r) :
    UAgreeBelow p (compProfile (S.O₂.flags.comp i hi)) P₂ := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · rw [← S.coeff_fwd_child hi hk, hI.1 (i + 1) (by omega) k hk, S.coeff_fwd_parent hk]
  · rw [← Domino.unitU_rotate, ← S.coeff_turn_child hi hk,
      hI.2 (i + 1) (by omega) (by omega) k hk, ← hI.2 (S.O₂.r + 1) (by omega) le_rfl k hk,
      S.coeff_turn_parent hk, Domino.unitU_rotate]

/-- **The inputs of every occurrence agree with those of the mate below `p`**, from the cuts and the
ends of the source. -/
theorem uAgreeBelow_cell_of_ends (h : S.ParentCuts) (hends : S.SourceEnds) {i : ℕ}
    (hi : i < S.O₂.r) : UAgreeBelow p (compProfile (S.O₂.flags.comp i hi)) P₂ :=
  S.uAgreeBelow_cell (S.inputsC_of_ends h hends) hi

end Setting

end SkewRestorationClock.Windows
