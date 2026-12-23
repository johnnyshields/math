/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Shields.MeasureTheory.Integral.CircleAndreief

/-!
# The `k`-fold circle integral and the Andréief expansion

The content of this module now lives in `Shields.MeasureTheory.Integral.CircleAndreief`, shared
across the papers in this repository and written in the form a Mathlib pull request would take.
Nothing was dropped in the move and no statement changed; what remains here is the re-export, so
that every reference in this development resolves exactly as before.  Four helpers are
`private` upstream — `measurePreserving_comp_perm`, `coe_piCongrLeft_perm`,
`integrand_comp_perm`, `integrable_of_continuous` — and no module in either paper consumed
them, so they are not re-exported.
-/

namespace ExtSinc

export Shields (polyCircle mem_polyCircle circleMap_mem_polyCircle ne_zero_of_mem_polyCircle
  angleMeasure circleIntegralPow CircleIntegrablePow angleMeasure_eq_box
  circleIntegralPow_eq_torusIntegral circleIntegralPow_congr circleIntegralPow_const_mul
  circleIntegralPow_finset_sum circleIntegralPow_prod circleIntegralPow_comp_perm
  CircleIntegrablePow.comp_perm CircleIntegrablePow.of_continuousOn
  vandermondeProd vandermondeProd_eq_det vandermondeProd_comp_perm sum_sign_prod_pow
  sum_card_Ioi sign_finRevPerm sum_sign_prod_zpow_neg CircleIntegrablePow.const_mul
  mapsTo_polyCircle continuousOn_polyCircle_prod continuous_vandermondeProd
  det_staircase_eq_circleIntegralPow)

end ExtSinc
