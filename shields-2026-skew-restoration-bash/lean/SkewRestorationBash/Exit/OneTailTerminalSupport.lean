/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailPaddedBridge
import SkewRestorationBash.Exit.OneTailTerminalFirstRow
import SkewRestorationBash.PureCellGridCuts

/-!
# The first row of the terminal window from the cap of the half-turn

For a reading with \(n+1=Mp+w\), the first row of the padded terminal window at \(Mp\) vanishes
beyond column \(w-c\) as soon as the last column of the unpadded cap window of the half-turned
reading vanishes above row \(c\).

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing
open SkewCoframeRigidity.Coframe (CohField)

section TerminalSupport

variable {n r : ℕ}

theorem grid_unit_coeff {N : ℕ} (B : PhysicalCoframeCap N) (i : ℕ) :
    PowerSeries.coeff i (gridCoframeUnit B : PowerSeries CohField) = B.coefficients i := by
  change PowerSeries.coeff i (PowerSeries.mk B.coefficients) = _
  rw [PowerSeries.coeff_mk]

theorem grid_unit_coeff_zero {N : ℕ} (B : PhysicalCoframeCap N) :
    PowerSeries.coeff 0 (gridCoframeUnit B : PowerSeries CohField) = 1 := by
  rw [grid_unit_coeff]
  unfold PhysicalCoframeCap.coefficients
  exact embedded_creation_coefficient_zero B.rowEmbedding B.colEmbedding B.inverse
    B.colEmbedding_ne_zero

/-- **The terminal first row.**  The entry of the padded whole at row \(Mp\) and column
\(Mp+j\) vanishes for \(j>w-c\) when the last column of the unpadded site-zero window of the
half-turn vanishes above row \(c\). -/
theorem terminal_first_row_of_cap_support (P : Profile r)
    (h : P.xi 0 = ((n + 1 : ℕ) : ℤ)) {w M p : ℕ} (hN : n + 1 = M * p + w)
    (hA : M * p + (w + 1) ≤ n + 1 + 1) (hB : 0 + (w + 1) ≤ n + 1 + 1)
    (hB0 : 0 + (w + 1) ≤ n + 1)
    (al : ordinarySeatCut (paddedWholeCoframeCap P h).negativeInverse (M * p))
    (br : ordinarySeatCut
      (paddedWholeCoframeCap P.rotate ((profile_rotate_top P).trans h)).negativeInverse
      (0 + (w + 1)))
    (c : ℕ)
    (hc : ∀ a : Fin (w + 1), a.val < c →
      (wholePhysicalCoframeCap P.rotate ((profile_rotate_top P).trans h)).normalized.submatrix
        (strideWindow hB0) (strideWindow hB0) a (Fin.last w) = 0) :
    ∀ j : Fin (w + 1), w - c < j.val →
      (paddedWholeCoframeCap P h).normalized
        (strideWindow hA 0) (strideWindow hA j) = 0 := by
  intro j hj
  let g := gridCoframeUnit (paddedWholeCoframeCap P h)
  let g' := gridCoframeUnit (paddedWholeCoframeCap P.rotate ((profile_rotate_top P).trans h))
  have key := terminal_turn_bridge P h hN g g' (fun i _ => (grid_unit_coeff _ i).symm)
    (fun i _ => (grid_unit_coeff _ i).symm) hA hB hB0 al br
  have := frame_turn_first_row g' g _ _ key c hc j hj
  exact this

end TerminalSupport

end SkewRestorationBash
