/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Shields.Analysis.Complex.ArgumentPrinciple.Analytic
import NewtonBoundary.Rouche

/-!
# The argument principle and Rouché's theorem for analytic functions

The content of this module now lives in `Shields.Analysis.Complex.ArgumentPrinciple.Analytic`,
shared across the papers in this repository and written in the form a Mathlib pull request would
take.  Nothing was dropped in the move and no statement changed; what remains here is the
re-export, so that every reference in this development resolves exactly as before.
-/

namespace NewtonBoundary

export Shields (zeroFactor zeroFactor_zero zeroFactor_cons zeroFactor_add zeroFactor_replicate
  zeroFactor_ne_zero zeroFactor_eq_zero differentiable_zeroFactor analyticAt_zeroFactor
  logDeriv_zeroFactor analyticOnNhd_iterate_dslope exists_pow_factor exists_zeroFactor_aux
  exists_zeroFactor zeroCount zeroCount_eq_card circleIntegral_logDeriv zeroCount_add_eq
  eventually_zeroCount_eq eventually_zeroCount_eq_one zeroCount_add_eq_one
  exists_zero_of_zeroCount_ne_zero zeroCount_eq_zero_iff)

end NewtonBoundary
