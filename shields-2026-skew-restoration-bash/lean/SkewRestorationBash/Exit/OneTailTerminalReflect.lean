/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryNoTails
import SkewRestorationBash.OrdinaryBalancedTurn
import SkewRestorationBash.OrdinaryOneTailEntrance

/-!
# The terminal block of a reading as the reflection of the initial block of the opposite reading

The whole physical inverse of a reading is the normalized inverse of its whole physical cap.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- The own-gauge normalized whole inverse of a reading is the normalized inverse of its whole
physical cap. -/
theorem wholeCap_normalized_eq_Q {n : ℕ} (D : NoTailRead n) :
    (wholePhysicalCoframeCap (cellProfile D.diagram).2 D.top).normalized = D.Q := by
  let P := (cellProfile D.diagram).2
  let hD := D.top
  let rows := wholeProperRows P hD
  let cols := wholeProperCols P hD
  let B := wholeProperInverse P
  let U := wholePhysicalCoframeCap P hD
  have he : U.negativeInverse = embeddedNegativeInverse rows cols B :=
    (physical_coframe_cap_of_embeddings_preserves rows cols B
      (fun ⟨i, hi⟩ => whole_proper_rows_ne_zero P hD i hi)
      (fun ⟨i, hi⟩ => whole_proper_cols_ne_zero P hD i hi)
      (whole_proper_inverse_laws P hD).1 (whole_proper_inverse_laws P hD).2).2.2
  have hg : U.gauge = toeplitzGaugeUnit (n + 1) (embedded_creation_coefficient_zero rows cols B
      (whole_proper_cols_ne_zero P hD)) := by
    apply Units.ext
    change Shields.toeplitzLower
      (columnCoefficients (creationColumn U.negativeInverse (physicalRawMatrix (n + 1))
        (Pi.single 0 1))) (n + 1) = _
    rw [he]; rfl
  change normalizedInverse U.gauge U.negativeInverse = _
  rw [hg, he]; rfl

end SkewRestorationBash
