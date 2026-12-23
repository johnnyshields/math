-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Lift/BlockCuts.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Lift/BlockCuts.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Lift/BlockCuts.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Lift.BlockUnit
import SkewRibbonPeriod.Aligned.Conormal.CapCut

/-!
# The two singleton cuts of an occurrence

Formalizes `shields-2026-skew-ribbon-period.tex`, `app:aligned` (`lem:conormal-caps`): "These are
singleton cuts in the full source lists, including every common beta", for the block `G_i` of the
proper matrix, an occurrence of the prime `s_{Z ∘_η U}`.

A profile `Pr` with `s_Pr = s_{Z ∘_η U}` and `span Z ≥ 2` is the profile of the connected diagram
`Pr.cells`, whose function is that of the composite.  `whole_parent_cuts'` therefore gives it label
height one at `q - 1` and at its top label minus `q` (`profile_cuts_of_schur_eq`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor

/-- **A profile function equal to `s_{Z ∘_η U}` has the two singleton cuts.** -/
theorem profile_cuts_of_schur_eq {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {Z : Diagram} (hZ : IsConnectedSkew Z) (hZ2 : 2 ≤ span Z) {m : ℕ} (Pr : Profile m)
    (h : Pr.schur = cellSchur (η.compose Z)) :
    height (Finset.univ.image Pr.xi) (Finset.univ.image Pr.zeta) (η.period - 1) = 1 ∧
      height (Finset.univ.image Pr.xi) (Finset.univ.image Pr.zeta) (Pr.xi 0 - η.period) = 1 := by
  have hc : IsConnectedSkew Pr.cells := Pr.isConnectedSkew_cells
  have hp : cellProfile Pr.cells = ⟨m, Pr⟩ := cellProfile_cells Pr
  have hs : cellSchur Pr.cells = cellSchur (η.compose Z) := by
    rw [cellSchur_of_isConnectedSkew hc, hp]; exact h
  have := whole_parent_cuts' hη hq hZ hZ2 hc hs
  rw [hp] at this
  exact this

/-- **The two singleton cuts of every profile function equal to `s_{Z ∘_η U}`.** -/
def CutsOf (η : MarkedInner) (Z : Diagram) : Prop :=
  ∀ (m : ℕ) (Pr : Profile m), Pr.schur = cellSchur (η.compose Z) →
    height (Finset.univ.image Pr.xi) (Finset.univ.image Pr.zeta) (η.period - 1) = 1 ∧
      height (Finset.univ.image Pr.xi) (Finset.univ.image Pr.zeta) (Pr.xi 0 - η.period) = 1

/-- The cuts hold for an outer of span at least two. -/
theorem cutsOf_of_two_le {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period) {Z : Diagram}
    (hZ : IsConnectedSkew Z) (hZ2 : 2 ≤ span Z) : CutsOf η Z :=
  fun _ Pr h => profile_cuts_of_schur_eq hη hq hZ hZ2 Pr h

end SkewRibbonPeriod
