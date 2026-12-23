/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsBoundingSources
import SkewRestorationBash.Exit.CellsPairDataAt

/-!
# Inputs of the run argument that the pair data supplies

The gap row of the cell product has entries among the low raws (`gapRow_omits_of_pair`), and the
difference of the two native zero models likewise (`zero_diff_omits_of_pair`).  The constant terms of
the two gauges are one and their coefficients through `w` are low raws, by the fields of the pair data
(`PairBoardDataCorner.hg0`, `hh0`, `hgL'`, `hgR'`).
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner
open SkewCoframeRigidity.Coframe (CohField)

/-- **`hρK`: the gap row of the pair's product has entries among the low raws.** -/
theorem gapRow_omits_of_pair {S w : ℕ} {L R : H8NativeRead w} {T : PowerSeries CohField}
    (PD : PairBoardDataCorner S w L R T) (j : Fin (w + 1)) :
    gapRow w T j ∈ centralOtherRaws S := by
  have h := PD.laws.gap_omits 0 j
  have e : h8CommonGap w T = Matrix.vecMulVec (Pi.single 0 1 : Fin (w + 1) → CohField)
      (gapRow w T) := rfl
  rw [e] at h
  simpa [Matrix.vecMulVec_apply] using h

/-- **`hD0K`: the difference of the two native zero models has entries among the low raws.** -/
theorem zero_diff_omits_of_pair {S w : ℕ} {L R : H8NativeRead w} {T : PowerSeries CohField}
    (PD : PairBoardDataCorner S w L R T) (i j : Fin (w + 1)) :
    (L.zeroModel - R.zeroModel) i j ∈ centralOtherRaws S := by
  have h1 := PD.laws.zero_omits i j
  have h2 := PD.swap.laws.zero_omits i j
  simp only [Matrix.sub_apply]
  exact sub_mem h1 h2

end SkewRestorationBash
