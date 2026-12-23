/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsRunInputs
import SkewRestorationBash.LivePoleInventory

/-!
# The corner of the difference of the two native zero models

The unit lower triangular conjugation by a cap gauge fixes the upper extreme corner of a matrix, and the
two zero boards of a pair are half-turns of each other, hence have the same corner; so the corner of
`N.zeroModel - O.zeroModel` vanishes (`h0w` of the terminal last-column theorem).
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

/-- The corner of a normalized inverse in a unit cap gauge is the corner of the inverse. -/
theorem normalizedInverse_cap_corner {w : ℕ} (g : (PowerSeries CohField)ˣ)
    (hg : PowerSeries.constantCoeff (g : PowerSeries CohField) = 1)
    (P : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) :
    normalizedInverse (capSeriesGauge w g) P 0 (Fin.last w) = P 0 (Fin.last w) := by
  have h := normalized_live_corner (w := w) (RingHom.id CohField) g hg P
  have e : liveGauge w (RingHom.id CohField) g = capSeriesGauge w g := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    rfl
  rwa [e] at h

/-- **`h0w`: the corner of the difference of the two native zero models vanishes.** -/
theorem zero_diff_corner_of_pair {S w : ℕ} {L R : H8NativeRead w} {T : PowerSeries CohField}
    (PD : PairBoardDataCorner S w L R T) :
    (L.zeroModel - R.zeroModel) 0 (Fin.last w) = 0 := by
  have h1 : L.zeroModel 0 (Fin.last w) = L.zero.physicalInverse 0 (Fin.last w) :=
    normalizedInverse_cap_corner L.gauge PD.hg0 _
  have h2 : R.zeroModel 0 (Fin.last w) = R.zero.physicalInverse 0 (Fin.last w) :=
    normalizedInverse_cap_corner R.gauge PD.hh0 _
  have h3 : R.zero.physicalInverse 0 (Fin.last w) = L.zero.physicalInverse 0 (Fin.last w) := by
    have h := congrFun (congrFun PD.hNNR 0) (Fin.last w)
    have h' : ordinaryCapTurn L.zero.physicalInverse 0 (Fin.last w) =
        L.zero.physicalInverse (Fin.last w).rev (0 : Fin (w + 1)).rev := rfl
    rw [h'] at h
    simpa using h.symm
  simp only [Matrix.sub_apply]
  rw [h1, h2, h3]
  ring

end SkewRestorationBash
