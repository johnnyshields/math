/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsWindowInverse
import SkewRestorationBash.Exit.StraightHeadProperWindows

/-!
# The mate's whole inverse is block lower triangular for the grid labels

Under the grid cuts of the mate, the embedded negative inverse of its proper physical board has no
entry from a late grid block to an early one.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- With square cuts at every head boundary, the embedded negative inverse of the mate's proper
board vanishes from later to earlier grid blocks. -/
theorem cells_mate_inverse_vanishes {H : Diagram} {n M p w₀ : ℕ}
    (hT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hN : n + 1 = M * p + w₀) (hw : w₀ < p)
    (cH : OrdinaryRibbonGridCuts H M p w₀) :
    ∀ x z : Fin (n + 1), gridLabel p w₀ x.val < gridLabel p w₀ z.val →
      embeddedNegativeInverse (wholeProperRows (cellProfile H).2 hT)
        (wholeProperCols (cellProfile H).2 hT) (wholeProperInverse (cellProfile H).2) x z = 0 := by
  have hp : 0 < p := by omega
  obtain ⟨h1, h2⟩ := whole_proper_inverse_laws (cellProfile H).2 hT
  exact cells_grid_inverse_label_vanishes hp hw (wholeProperRows (cellProfile H).2 hT)
    (wholeProperCols (cellProfile H).2 hT)
    (fun i => (wholeProperRows (cellProfile H).2 hT i).val)
    (fun i => (wholeProperCols (cellProfile H).2 hT i).val) (fun _ => rfl) (fun _ => rfl)
    (fun t _ i => properFlags_headCut hT hN hw cH t i) _ h1 h2

end SkewRestorationBash
