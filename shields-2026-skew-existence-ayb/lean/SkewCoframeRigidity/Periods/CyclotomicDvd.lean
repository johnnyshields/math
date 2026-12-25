/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/Periods/CyclotomicDvd.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.Periods.RootsOfUnity
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Cyclotomic divisors of `T^j - 1`

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «The periods measured by strict row
replacements» (`thm:periodic-gcd`): over a field of characteristic zero, the cyclotomic polynomial
`Φ_e` divides `T^j - 1` exactly when `e ∣ j`.

Sorry-free.
-/

namespace SkewCoframeRigidity.Periods

open Polynomial

variable {K : Type*} [Field K] [CharZero K]

theorem isCoprime_cyclotomic_field {a b : ℕ} (h : a ≠ b) :
    IsCoprime (cyclotomic a K) (cyclotomic b K) := by
  have := (Polynomial.cyclotomic.isCoprime_rat h).map
    (Polynomial.mapRingHom (algebraMap ℚ K))
  simpa [map_cyclotomic] using this

/-- Over a field of characteristic zero, `Φ_e ∣ T^j - 1` exactly when `e ∣ j`. -/
theorem cyclotomic_dvd_X_pow_sub_one_iff {e j : ℕ} (he : 0 < e) :
    cyclotomic e K ∣ (X ^ j - 1 : K[X]) ↔ e ∣ j := by
  constructor
  · intro h
    by_contra hne
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact hne (dvd_zero e)
    have hcop : IsCoprime (cyclotomic e K) (X ^ j - 1 : K[X]) := by
      rw [← prod_cyclotomic_eq_X_pow_sub_one hj K]
      refine IsCoprime.prod_right fun d hd => isCoprime_cyclotomic_field ?_
      rintro rfl
      exact hne (Nat.dvd_of_mem_divisors hd)
    have hu := hcop.isUnit_of_dvd' (dvd_refl _) h
    have hdeg := degree_cyclotomic_pos e K he
    exact absurd (Polynomial.degree_eq_zero_of_isUnit hu) hdeg.ne'
  · intro h
    exact (cyclotomic.dvd_X_pow_sub_one e K).trans (X_pow_sub_one_dvd_of_dvd h)

end SkewCoframeRigidity.Periods
