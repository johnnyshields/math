/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Shields.Analysis.Complex.CanonicalProduct

/-!
# Canonical products over a family with summable reciprocals

The content of this module now lives in `Shields.Analysis.Complex.CanonicalProduct`, shared
across the papers in this repository and written in the form a Mathlib pull request would take.
Nothing was dropped in the move and no statement changed; what remains here is the re-export, so
that every reference in this development resolves exactly as before.

The primitive the infinite-parameter Schoenberg--Edrei model needs: for `a : ℕ → ℂ` with every
`a n ≠ 0` and `∑ ‖a n‖⁻¹ < ∞`, the canonical product `∏' n, (1 - z / a n)` converges locally
uniformly on `ℂ`, is entire, and vanishes exactly on the range of `a`.  This is what
`lem:no-escape` at `γ = 0` and the selection half of the modulus-minimal packet both consume:
the supply half needs an entire function of minimal type carrying the coefficients
`NoEscapeCoeff` computes, and the selection half needs the zero set to be *discrete* — so that
"the `k` smallest moduli" exist — and to be *exactly* the `a n`, so that the selection ranges
over the right set.  Both read off `canonicalProduct_eq_zero_iff` together with entirety.
-/

namespace EdreiClass

export Shields (canonicalProduct one_sub_div_eq norm_neg_div_le
  hasProdLocallyUniformlyOn_canonical differentiable_partial
  differentiableOn_canonicalProduct_ball differentiable_canonicalProduct
  one_add_neg_div_eq_zero_iff canonicalProduct_ne_zero canonicalProduct_eq_zero
  canonicalProduct_eq_zero_iff summable_norm_neg_div multipliable_canonical
  log_norm_factor_le norm_canonicalProduct_le log_one_add_le_scaled
  exists_bound_of_minimalType tendsto_norm_atTop_of_summable_inv_norm
  finite_setOf_mem_ball
  summable_inv_norm_two_pow exists_entire_canonicalProduct summable_inv_norm_zeroed
  canonicalProduct_eq_pow_mul canonicalProduct_zeroed_ne_zero
  analyticOrderAt_canonicalProduct exists_finset_lt_of_notMem
  exists_finset_zero_lt_of_notMem eq_of_forall_lt_of_card_eq eq_of_forall_norm_lt_of_card_eq
  not_forall_lt_of_eq)


/-! ### Axiom footprint -/

/-- info: 'Shields.analyticOrderAt_canonicalProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.analyticOrderAt_canonicalProduct

/-- info: 'Shields.exists_finset_lt_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.exists_finset_lt_of_notMem

/-- info: 'Shields.eq_of_forall_norm_lt_of_card_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.eq_of_forall_norm_lt_of_card_eq

end EdreiClass
