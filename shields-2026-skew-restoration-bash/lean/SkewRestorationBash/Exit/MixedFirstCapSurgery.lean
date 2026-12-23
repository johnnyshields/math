/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryZeroGap

/-!
# The first-cap surgery of the mixed split zero

In `subsec:two-mixed-tails-e51`, in each own read the true first cap `I` is the native zero board `Z`
with column zero and one row deleted, so that "\(P_I=(1-ge_0^{\mathsf T})P_Z\) … Hence
\(B_F-I_F=e_0(e_0^{\mathsf T}P_ZG)\) in each native normalized gauge".  In the actual cap gauge
the difference of the normalized inverses of the zero board and of the cap is supported in the
first output row.  This is the ordinary live-to-zero gap theorem with the cap itself as the second
board, so no ordinary equal-rank hypothesis enters.
-/

open scoped Matrix

namespace SkewRestorationBash

section Surgery

variable {K : Type*} [Field K] {w : ℕ}

/-- **The first-cap surgery.**  If the cap omits column zero and its rows lie in the rows of `Z`,
and `Z` has only the columns of the cap and column zero, the difference of the normalized inverses
of `Z` and of the cap, in the actual cap gauge, is a first-row tensor. -/
theorem mixed_first_cap_surgery {H : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    (cap Z : OrdinaryGapBoard H) (g : (PowerSeries K)ˣ)
    (hg : (capSeriesGauge w g : Matrix (Fin (w + 1)) (Fin (w + 1)) K) *ᵥ
      (Pi.single 0 1 : Fin (w + 1) → K) =
      creationColumn cap.physicalInverse H (Pi.single 0 1))
    (hzero : 0 ∉ cap.cols) (hrowsZ : cap.rows ⊆ Z.rows) (hcolsZ : Z.cols ⊆ insert 0 cap.cols) :
    ∃ r : Fin (w + 1) → K,
      normalizedInverse (capSeriesGauge w g) Z.physicalInverse -
          normalizedInverse (capSeriesGauge w g) cap.physicalInverse =
        Matrix.vecMulVec (Pi.single 0 1 : Fin (w + 1) → K) r :=
  ordinary_normalized_gap_first_row cap Z cap g hg hzero hrowsZ Finset.Subset.rfl hcolsZ
    (Finset.subset_insert _ _)

/-- **The first-cap surgery with its explicit row.**  The tensor of `mixed_first_cap_surgery` has
row `e₀ᵀ P_Z G`: the first row of the zero board's physical inverse times the cap gauge matrix. -/
theorem mixed_first_cap_surgery_explicit {H : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    (cap Z : OrdinaryGapBoard H) (g : (PowerSeries K)ˣ)
    (hg : (capSeriesGauge w g : Matrix (Fin (w + 1)) (Fin (w + 1)) K) *ᵥ
      (Pi.single 0 1 : Fin (w + 1) → K) =
      creationColumn cap.physicalInverse H (Pi.single 0 1))
    (hzero : 0 ∉ cap.cols) (hrowsZ : cap.rows ⊆ Z.rows) (hcolsZ : Z.cols ⊆ insert 0 cap.cols) :
    normalizedInverse (capSeriesGauge w g) Z.physicalInverse -
        normalizedInverse (capSeriesGauge w g) cap.physicalInverse =
      Matrix.vecMulVec (Pi.single 0 1 : Fin (w + 1) → K)
        (Z.physicalInverse.row 0 ᵥ* (capSeriesGauge w g : Matrix (Fin (w + 1)) (Fin (w + 1)) K)) := by
  have hΔ := ordinary_raw_live_zero_gap cap Z cap 0 hzero hrowsZ Finset.Subset.rfl hcolsZ
    (Finset.subset_insert _ _)
  have hrow : cap.physicalInverse.row 0 = 0 := by
    funext j
    exact cap.output_absent (j := j) hzero
  have hrow' : (Z.physicalInverse - cap.physicalInverse).row 0 = Z.physicalInverse.row 0 := by
    funext j
    have := congrFun hrow j
    simp only [Matrix.row_apply, Matrix.sub_apply, Pi.zero_apply] at this ⊢
    rw [this, sub_zero]
  have hΔ' : Z.physicalInverse - cap.physicalInverse = Matrix.vecMulVec
      (creationColumn cap.physicalInverse H (Pi.single 0 1)) (Z.physicalInverse.row 0) := by
    rw [← hrow']; exact hΔ
  have hsub : normalizedInverse (capSeriesGauge w g) Z.physicalInverse -
      normalizedInverse (capSeriesGauge w g) cap.physicalInverse =
      normalizedInverse (capSeriesGauge w g) (Z.physicalInverse - cap.physicalInverse) := by
    simp only [normalizedInverse, mul_sub, sub_mul]
  rw [hsub, hΔ', normalizedInverse, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← hg,
    Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

end Surgery

end SkewRestorationBash
