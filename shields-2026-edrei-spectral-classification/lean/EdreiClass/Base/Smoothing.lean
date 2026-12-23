/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Shields.LinearAlgebra.Matrix.TotallyNonneg.Spectrum
import EdreiClass.Base.GantmacherKrein
import EdreiClass.Base.SplitLimit

/-!
# The spectrum of a matrix with nonnegative minors is real

The content of this module now lives in `Shields.LinearAlgebra.Matrix.TotallyNonneg.Spectrum`,
shared across the papers in this repository and written in the form a Mathlib pull request would
take.  Nothing was dropped in the move and no statement changed; what remains here is the re-export,
so that every reference in this development resolves exactly as before.
-/

namespace EdreiClass

export Shields (minorsPos_diagConj gaussKernel gaussKernel_apply natAbs_sub_sq_add
  gaussKernel_eq_diagConj minorsPos_gaussKernel smoothParam smoothParam_pos smoothParam_lt_one
  tendsto_smoothParam tendsto_gaussKernel pos_of_pos_mul_mul_pos compound_smoothed_pos
  charpoly_roots_card_of_minorsNonneg genVandermonde_charpoly_roots_card
  genVandermonde_perron_nonvacuous)

/-- The nonnegative form of `Shields.minorsPos_gaussKernel`.  Proved in this development
and not in `Shields.LinearAlgebra.Matrix.TotallyNonneg.Spectrum`. -/
theorem minorsNonneg_gaussKernel {n : ℕ} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (r : ℕ) :
    Shields.MinorsNonneg r (Shields.gaussKernel n t) :=
  fun f g hf hg => (Shields.minorsPos_gaussKernel ht0 ht1 r f g hf hg).le

end EdreiClass
