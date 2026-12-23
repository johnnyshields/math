/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Shields.Analysis.Complex.RealRootedPolynomial
import NewtonBoundary.Rouche

/-!
# Real-rooted complex polynomials, and transferring a root count

The content of this module now lives in `Shields.Analysis.Complex.RealRootedPolynomial`,
shared across the papers in this repository and written in the form a Mathlib pull request would
take.  Nothing was dropped in the move and no statement changed; what remains here is the
re-export, so that every reference in this development resolves exactly as before.
-/

namespace NewtonBoundary

export Shields (eval_C_mul_eq_zero_iff setOf_mul_eq_zero rootsIn_C_mul card_rootsIn_C_mul
  zero_transfer_disc zero_transfer_disc_normalized exists_ball_eq_of_eval_eq_zero
  card_rootsIn_eq_rootMultiplicity exists_radius_card_rootsIn_eq_rootMultiplicity
  rootMultiplicity_eq_one_of_derivative_ne_zero exists_radius_card_rootsIn_eq_one IsRealRooted
  isRealRooted_iff_forall_im eval_conj_of_coeff_im_eq_zero eval_map_conj
  mem_roots_conj_of_coeff_im_eq_zero im_eq_zero_of_mem_rootsIn im_eq_zero_of_eval_eq_zero)

end NewtonBoundary
