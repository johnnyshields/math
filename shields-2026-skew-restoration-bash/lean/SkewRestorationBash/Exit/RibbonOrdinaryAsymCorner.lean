/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymRemoteZero
import SkewRestorationBash.Exit.RibbonOrdinaryAsymBands

/-!
# Corners of the zero reference and of bit-zero bands

The normalized nonspanning zero reference has zero top corner, hence so does a band whose bit is
zero in the decomposition over that reference.  The named statements below are the known-site and
corner inputs of the remote return.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing
open SkewCoframeRigidity.Coframe (CohField)
open SkewAreaInduction (PhysicalCoframeField)

variable {w : ℕ}
local notation "Kp" => PhysicalCoframeField

/-- The normalized nonspanning zero reference of an actual cap has zero top corner. -/
theorem zero_reference_corner {D : Diagram} (A : OneTailActualCap D w)
    (Z : OrdinaryGapBoard (rawBeforePole w : Matrix (Fin (w + 1)) (Fin (w + 1)) Kp))
    (hZ : (0 : Fin (w + 1)) ∉ Z.cols ∨ Fin.last w ∉ Z.rows ∨ Z.HasZeroCut) :
    (normalizedInverse (originalPhysicalMarkedGauge A) Z.physicalInverse) 0 (Fin.last w) = 0 := by
  have hLower : (rawBeforePole w : Matrix (Fin (w + 1)) (Fin (w + 1)) Kp).IsLowerTriangular := by
    intro i j hij
    rw [rawBeforePole, Shields.toeplitzLower_apply,
      if_neg (not_le.mpr (show i.val < j.val from hij))]
  unfold originalPhysicalMarkedGauge
  rw [normalized_live_corner _ _ (polynomial_cap_gauge_one A),
    ordinary_weak_zero_raw_corner Z hLower hZ]

/-- A band that is a zero-bit decomposition over a reference with zero top corner has zero top
corner. -/
theorem band_corner_of_zero_bit {w : ℕ} {band Zm U : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField}
    {c : CohField} (h : band = Zm - c • U) (hc : c = 0) (hZ : Zm 0 (Fin.last w) = 0) :
    band 0 (Fin.last w) = 0 := by
  rw [h, hc, zero_smul, sub_zero]
  exact hZ

/-- The known-site input: in a direction whose bit is live, the defect of the mate's band over
the calibrated reference vanishes. -/
def OrdinaryKnownSitesZeroDefect (M : ℕ) (b : Bool → ℕ → Bool)
    (X : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) : Prop :=
  ∀ σ k, 0 < k → k < M → b σ k = true → X k = 0

end SkewRestorationBash
