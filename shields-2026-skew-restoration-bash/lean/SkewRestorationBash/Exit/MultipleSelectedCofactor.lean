/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleChildWindow

/-!
# The whole proper minor of the mate is singular at the selected prime

At the selected coordinate of a prime `f`, the residue of the signed top cofactor of a profile
`P` is nonzero exactly when `f` does not divide the Schur function of the interior of the whole.
When the mate has a component of its interior with Schur function `f` (an occurrence of the
selected class), `f` divides that interior Schur function, so the residue of the whole proper
cofactor vanishes.  Hence `residue_child_window_of_component` cannot be applied to the whole
profile of the mate at a selected class that occurs in it: the selected blocks have to be
eliminated first, as in the paper (`rs:packed-intervals`, "eliminate selected proper blocks, not
their full singular blocks").
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewRibbonPeriod

/-- If an occurrence of the selected prime is a component of the interior of the mate, the
residue of the whole proper cofactor is zero. -/
theorem selected_cofactor_residue_zero {X H Z : Diagram} {hX : CornerGluing.IsConnectedSkew X}
    (c : SelectedCoordinate X hX) (hH : IsConnectedSkew H)
    (hZ : Z ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior H))
    (hZX : cellSchur Z = cellSchur X) :
    c.residueMap (CornerGluing.cellSchur (CornerGluing.diagramInterior H)
      (CornerGluing.IsSkew.interior hH.1)) = 0 := by
  classical
  have hI : IsSkew (CornerGluing.diagramInterior H) := CornerGluing.IsSkew.interior hH.1
  rw [c.residueMap_eq_zero_iff]
  have hprod : cellSchur (CornerGluing.diagramInterior H) =
      ∏ Y ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior H), cellSchur Y := by
    rw [SkewGluing.cellSchur_eq_prod hI]
    apply Finset.prod_congr rfl
    intro Y hY
    exact (cellSchur_of_isConnectedSkew (isConnectedSkew_component hI hY)).symm
  rw [← cellSchur_eq_corner_skew hI, hprod, ← cellSchur_eq_corner hX]
  rw [← hZX]
  exact Finset.dvd_prod_of_mem _ hZ

end SkewRestorationBash
