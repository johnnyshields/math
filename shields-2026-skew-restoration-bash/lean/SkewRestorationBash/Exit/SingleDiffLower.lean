/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleHprodVars

/-!
# The difference of the response sums lies in the lower-raw field

For coframes `R`, `L` with constant term one, the coefficient of `z^t` of `R L` is the sum of the two
top coefficients and the middle products.  If the paired products of two parents agree at `z^t`
and every coefficient strictly between `0` and `t` is a quotient of polynomials in a set `S` of
raws, then the difference of the two sums of top coefficients is also such a quotient.
-/

namespace SkewRestorationBash

namespace Hprod

open SkewGluing SkewRibbonPeriod.Response

/-- The coefficient of a product of series with constant term one. -/
theorem coeff_mul_one_one (R L : Polynomial LamK) (hR : R.coeff 0 = 1) (hL : L.coeff 0 = 1)
    {t : ℕ} (ht : 0 < t) :
    (R * L).coeff t = R.coeff t + L.coeff t +
      ∑ a ∈ Finset.Ioo 0 t, R.coeff a * L.coeff (t - a) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot ht]
  have e : Finset.Ico (0 + 1) t = Finset.Ioo 0 t := by ext x; simp; omega
  rw [e]
  simp [hR, hL]
  ring

theorem mid_inVars {S : Finset ℕ+} (R L : Polynomial LamK) {t : ℕ}
    (hR : ∀ a, 0 < a → a < t → InVars S (R.coeff a))
    (hL : ∀ a, 0 < a → a < t → InVars S (L.coeff a)) :
    InVars S (∑ a ∈ Finset.Ioo 0 t, R.coeff a * L.coeff (t - a)) := by
  refine InVars.sum _ fun a ha => ?_
  have := Finset.mem_Ioo.mp ha
  exact (hR a this.1 this.2).mul (hL (t - a) (by omega) (by omega))

/-- The difference of the sums of the top coefficients of two parents with equal paired product lies
in the field of the raws of `S`, when all coefficients strictly between are in it. -/
theorem response_sum_diff_inVars {S : Finset ℕ+} (RH LH RF LF : Polynomial LamK)
    (hRH : RH.coeff 0 = 1) (hLH : LH.coeff 0 = 1) (hRF : RF.coeff 0 = 1) (hLF : LF.coeff 0 = 1)
    {t : ℕ} (ht : 0 < t) (hprod : (RH * LH).coeff t = (RF * LF).coeff t)
    (hmid : ∀ a, 0 < a → a < t → InVars S (RH.coeff a) ∧ InVars S (LH.coeff a) ∧
      InVars S (RF.coeff a) ∧ InVars S (LF.coeff a)) :
    InVars S ((RH.coeff t + LH.coeff t) - (RF.coeff t + LF.coeff t)) := by
  rw [coeff_mul_one_one RH LH hRH hLH ht, coeff_mul_one_one RF LF hRF hLF ht] at hprod
  have h : (RH.coeff t + LH.coeff t) - (RF.coeff t + LF.coeff t) =
      (∑ a ∈ Finset.Ioo 0 t, RF.coeff a * LF.coeff (t - a)) -
        ∑ a ∈ Finset.Ioo 0 t, RH.coeff a * LH.coeff (t - a) := by
    linear_combination hprod
  rw [h]
  exact (mid_inVars RF LF (fun a h1 h2 => (hmid a h1 h2).2.2.1) (fun a h1 h2 => (hmid a h1 h2).2.2.2)).sub
    (mid_inVars RH LH (fun a h1 h2 => (hmid a h1 h2).1) (fun a h1 h2 => (hmid a h1 h2).2.1))

end Hprod

end SkewRestorationBash
