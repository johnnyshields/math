/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Shields.LinearAlgebra.Matrix.TotallyNonneg.Spectrum
import ExtSinc.GantmacherKrein
import ExtSinc.SplitLimit

/-!
# The spectrum of a matrix with nonnegative minors is real

The content of this module now lives in `Shields.LinearAlgebra.Matrix.TotallyNonneg.Spectrum`,
shared across the papers in this repository and written in the form a Mathlib pull request would
take.  Nothing was dropped in the move and no statement changed; what remains here is the re-export,
so that every reference in this development resolves exactly as before.
-/

namespace ExtSinc

export Shields (minorsPos_diagConj gaussKernel gaussKernel_apply natAbs_sub_sq_add
  gaussKernel_eq_diagConj minorsPos_gaussKernel smoothParam smoothParam_pos smoothParam_lt_one
  tendsto_smoothParam tendsto_gaussKernel pos_of_pos_mul_mul_pos compound_smoothed_pos
  charpoly_roots_card_of_minorsNonneg genVandermonde_charpoly_roots_card
  genVandermonde_perron_nonvacuous)

end ExtSinc
