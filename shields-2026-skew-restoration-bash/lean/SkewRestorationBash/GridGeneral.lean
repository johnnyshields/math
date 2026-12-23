/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.GridNarrow
import SkewRestorationBash.SlotProtected
import SkewRestorationBash.SlotTerminal

/-!
# Phases of a legal mark

The row phase bound used by the grid-unknown statements.  The grid unknowns on a grid board and a
larger probe board are `Rational.grid_unknowns_general_der₀`.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate MvPolynomial
  Finset

namespace Rational

open PeriodicModule

/-- The row phase of a mark lies in `[0, w]`. -/
theorem phases_row_le {ω : MarkedInner} {s t : ℤ} (hph : ω.HasPhases s t) :
    0 ≤ s ∧ s ≤ ω.widthZ := by
  rcases hph with ⟨-, rfl, rfl⟩ | ⟨-, hp⟩
  · exact ⟨le_rfl, by unfold MarkedInner.widthZ; positivity⟩
  · exact ⟨by have := hp.1; omega, hp.2.1⟩

end Rational

end SkewRestorationBash
