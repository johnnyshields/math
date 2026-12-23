/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AsymSlotsSeparate

/-!
# Orders of two slopes and their product

Two polynomials whose coefficients vanish up to \(k_1\) and \(k_2\) have a product vanishing up
to \(k_1 + k_2 + 1\).  Conversely if the product vanishes through \(w\) and the least outputs are
\(c_a\), \(c_b\), then \(w < c_a + c_b\).

Sorry-free.
-/

open Polynomial

namespace SkewRestorationBash

/-- **The product of two slopes vanishes when their supports start late enough.** -/
theorem slope_product_zero_of_supports {K : Type*} [Field K] {a b : Polynomial K} {k₁ k₂ w : ℕ}
    (ha : ∀ m ≤ k₁, a.coeff m = 0) (hb : ∀ m ≤ k₂, b.coeff m = 0) (hw : w < k₁ + k₂ + 2) :
    ∀ n ≤ w, (a * b).coeff n = 0 := by
  intro n hn
  rw [Polynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  by_cases h1 : x.1 ≤ k₁
  · rw [ha _ h1, zero_mul]
  · have h2 : x.2 ≤ k₂ := by omega
    rw [hb _ h2, mul_zero]

/-- **The product of two slopes with known least outputs does not vanish through the sum.** -/
theorem slope_product_ne_zero_of_orders {K : Type*} [Field K] {a b : Polynomial K} {ca cb w : ℕ}
    (ha0 : ∀ m < ca, a.coeff m = 0) (ha : a.coeff ca ≠ 0)
    (hb0 : ∀ m < cb, b.coeff m = 0) (hb : b.coeff cb ≠ 0) (hle : ca + cb ≤ w) :
    ¬ ∀ n ≤ w, (a * b).coeff n = 0 := by
  intro hz
  have := least_outputs_sum_gt (a := (a : PowerSeries K)) (b := (b : PowerSeries K)) (w := w)
    (ca := ca) (cb := cb)
    (fun k hk => by
      rw [Polynomial.coeff_coe]; exact ha0 k hk)
    (by rw [Polynomial.coeff_coe]; exact ha)
    (fun k hk => by
      rw [Polynomial.coeff_coe]; exact hb0 k hk)
    (by rw [Polynomial.coeff_coe]; exact hb)
    (fun k hk => by
      rw [← Polynomial.coe_mul, Polynomial.coeff_coe]; exact hz k hk)
  omega

end SkewRestorationBash
