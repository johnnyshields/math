/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AsymSlotsSeparate
import SkewRestorationBash.OrdinaryPinch

/-!
# The least outputs of the two actual caps

The common actual cap product of a mate and a source with all its \(h_w\)-motion in one cap has
vanishing \(\chi^2\) coefficient through degree \(w\), hence the product of the two mate slopes
vanishes through \(w\), hence their least outputs sum to more than \(w\).
-/

open Polynomial

namespace SkewRestorationBash

/-- **The slopes of the two actual caps vanish against each other through `w`.** -/
theorem asym_slope_product_zero {K : Type*} [Field K] (α : K) {w : ℕ}
    {Rl dl Rh dh Sl el Sh eh : Polynomial K}
    (hprod : ∀ n ≤ w,
      (ordinaryRawCoframe α Rl dl * ordinaryRawCoframe α Rh dh).coeff n =
        (ordinaryRawCoframe α Sl el * ordinaryRawCoframe α Sh eh).coeff n)
    (hsrc : ∀ n ≤ w, (el * eh).coeff n = 0) :
    ∀ n ≤ w, (dl * dh).coeff n = 0 := by
  intro n hn
  have h := congrArg (fun p : Polynomial K => p.coeff 2) (hprod n hn)
  simp only [ordinary_raw_product_quadratic] at h
  rw [h, hsrc n hn]

/-- **The least outputs of the two actual cap slopes sum to more than `w`.** -/
theorem asym_cap_orders {K : Type*} [Field K] (α : K) {w ca cb : ℕ}
    {Rl dl Rh dh Sl el Sh eh : Polynomial K}
    (hprod : ∀ n ≤ w,
      (ordinaryRawCoframe α Rl dl * ordinaryRawCoframe α Rh dh).coeff n =
        (ordinaryRawCoframe α Sl el * ordinaryRawCoframe α Sh eh).coeff n)
    (hsrc : ∀ n ≤ w, (el * eh).coeff n = 0)
    (hl0 : ∀ k < ca, dl.coeff k = 0) (hl : dl.coeff ca ≠ 0)
    (hh0 : ∀ k < cb, dh.coeff k = 0) (hh : dh.coeff cb ≠ 0) :
    w < ca + cb := by
  have hz := asym_slope_product_zero α hprod hsrc
  refine least_outputs_sum_gt (a := (dl : PowerSeries K)) (b := (dh : PowerSeries K)) (w := w)
    (by simpa using hl0) (by simpa using hl) (by simpa using hh0) (by simpa using hh) ?_
  intro k hk
  rw [← Polynomial.coe_mul, Polynomial.coeff_coe]
  exact hz k hk

end SkewRestorationBash
