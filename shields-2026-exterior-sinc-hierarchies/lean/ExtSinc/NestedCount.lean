/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.ArgumentPrinciple
import Shields.Analysis.Complex.ZeroCountDisc

/-!
# The zero count of an analytic function on a disc

The content of this module now lives in `Shields.Analysis.Complex.ZeroCountDisc`, shared across the
papers in this repository and written in the form a Mathlib pull request would take.  Nothing was
dropped in the move and no statement changed; what remains here is the re-export, so that every
reference in this development resolves exactly as before.
-/

namespace ExtSinc

export Shields (FactoredOn.card_eq FactoredOn.congr FactoredOn.count_eq
  FactoredOn.count_eq_one_of_deriv_ne_zero FactoredOn.exists_pow_mul FactoredOn.one_le_count_iff
  FactoredOn.restrict FactoredOn.root_eq_zero ZeroCountOn ZeroCountOn.unique eq_of_pow_mul_eq
  exists_radius_below finite_zeros_of_entire nthOf nthOf_mem prod_range_nthOf)

end ExtSinc
