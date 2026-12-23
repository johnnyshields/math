/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpZeroCoframes
import SkewRestorationBash.OrdinaryBalancedSpanning

/-!
# The rows of an occupied head are the rows of the cap

A connected board of span \(w\) whose coframe is the creation column of an actual cap at the root,
and whose rank is that of the cap, has the rows of the cap and the terminal row as its row list.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewCofactorIndependence
open SkewCoframeRigidity.Coframe (rowSet)
open SkewAreaInduction (PhysicalCoframeField physicalCoframe)

section ZeroRows

variable {w : ℕ}
local notation "Low" => markedCapLowerField w

/-- **The cap rows are the rows of the head.** -/
theorem tts_zero_head_rows {D : Diagram} (A : OneTailActualCap D w) (α : Low) {r : ℕ}
    {E : BetaDiagram (r + 1)} (hE : E.Connected) (hEw : SkewCoframeRigidity.Coframe.span E = w)
    (hcreat : liveCapCreationAtPole (algebraMap Low PhysicalCoframeField α)
        (A.lowerInverse.map (algebraMap Low PhysicalCoframeField)) =
      fun i : Fin (w + 1) => (physicalCoframe E).coeff i.val)
    (hrank : A.cols.card = r + 1) :
    A.rows.map Fin.valEmbedding = insert w (rowSet E) := by
  have hLow := live_cap_lower_raw_map (w := w) (rows := A.rows) (cols := A.cols) A.no_zero
  have hAB : (rawBeforePole w).submatrix (capFlag A.rows) (capFlag A.cols) *
      (A.lowerInverse.map (algebraMap Low PhysicalCoframeField)) = 1 := by
    rw [hLow, ← Matrix.map_mul]
    have hA := A.lower_inverse_laws.1
    change (Shields.toeplitzLower (livePhysicalLowerLetters w) (w + 1)).submatrix
      (capFlag A.rows) (capFlag A.cols) * A.lowerInverse = 1 at hA
    rw [hA, Matrix.map_one (algebraMap Low PhysicalCoframeField) (map_zero _) (map_one _)]
  have hBA : (A.lowerInverse.map (algebraMap Low PhysicalCoframeField)) *
      (rawBeforePole w).submatrix (capFlag A.rows) (capFlag A.cols) = 1 := by
    rw [hLow, ← Matrix.map_mul]
    have hA := A.lower_inverse_laws.2
    change A.lowerInverse * (Shields.toeplitzLower (livePhysicalLowerLetters w) (w + 1)).submatrix
      (capFlag A.rows) (capFlag A.cols) = 1 at hA
    rw [hA, Matrix.map_one (algebraMap Low PhysicalCoframeField) (map_zero _) (map_one _)]
  exact ordinary_spanning_cap_rows_at_pole hE hEw (algebraMap Low PhysicalCoframeField α)
    (A.lowerInverse.map (algebraMap Low PhysicalCoframeField)) A.no_zero hAB hBA hrank hcreat

end ZeroRows

end SkewRestorationBash
