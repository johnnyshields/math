/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailTerminalSupport
import SkewRestorationBash.Exit.OneTailPaddedDuality
import SkewRestorationBash.Exit.PaddedStrideEdge

/-!
# Window duality of a reading at every grid site

For a reading whose span is \(n+1=Mp+w\) with its grid cuts, the padded window at \(jp\) turns
into the padded window of the half-turned reading at \((M-j)p\), for every \(0\le j\le M\).  The
gauge is the product of the two own whole creation series, the same at every site.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing
open SkewCoframeRigidity.Coframe (CohField)

section GridDuality

variable {n : ℕ}

/-- **The window duality at a grid site.** -/
theorem grid_window_duality {D : Diagram} (hD : IsConnectedSkew D) {M p w j : ℕ}
    (hSpan : n + 1 = M * p + w) (hj : j ≤ M)
    (q : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (g : OrdinaryRibbonGridCuts D M p w) (g' : OrdinaryRibbonGridCuts (rotate D) M p w)
    (hA : j * p + (w + 1) ≤ n + 1 + 1) (hB : (M - j) * p + (w + 1) ≤ n + 1 + 1) :
    ordinaryCapFrameTurn
        (gridCoframeUnit (paddedWholeCoframeCap (cellProfile D).2.rotate
          ((profile_rotate_top (cellProfile D).2).trans q)))
        (gridCoframeUnit (paddedWholeCoframeCap (cellProfile D).2 q))
        ((paddedWholeCoframeCap (cellProfile D).2 q).normalized.submatrix
          (strideWindow hA) (strideWindow hA)) =
      (paddedWholeCoframeCap (cellProfile D).2.rotate
        ((profile_rotate_top (cellProfile D).2).trans q)).normalized.submatrix
          (strideWindow hB) (strideWindow hB) := by
  have hjM : (M - j) ≤ M := Nat.sub_le _ _
  obtain ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ := padded_actual_grid_window_cuts hD hSpan hj q g g'
  obtain ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩ := padded_actual_grid_window_cuts hD hSpan hjM q g g'
  have hab : j * p + (M - j) * p + w = n + 1 := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' hj]; omega
  exact padded_whole_window_duality (cellProfile D).2 q hA hB hab _ _
    (fun i _ => (grid_unit_coeff _ i).symm) (fun i _ => (grid_unit_coeff _ i).symm)
    (padded_negativeInverse_cut _ _ _ a₁) (padded_negativeInverse_cut _ _ _ a₂)
    (padded_negativeInverse_cut _ _ _ b₁') (padded_negativeInverse_cut _ _ _ b₂')

end GridDuality

end SkewRestorationBash
