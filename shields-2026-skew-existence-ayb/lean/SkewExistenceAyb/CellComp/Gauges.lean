/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Closeout.HolderSpacing

/-!
# The two individual gauges at equal weights

`eq:center-two-gauges` (`subsec:inner-comparison`): on the interval `[Q, N - Q]` of the two equal
weights, of length `E + K_Q` with `E` the live maximum, the two multiplicative factors `ν`, `μ` of
each holder satisfy `θ ^ Q ν(φ) = θ ^ Q μ(φ) = 1` below `z ^ b`.  This is item 1 of
`lem:holder-price` at `a = z₀ = Q`.

The price strips of `eq:price-strips` and the substitution are hypotheses.
-/

namespace SkewExistenceAyb.CellComp

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb SkewExistenceAyb.Closeout
open PowerSeries (coeff constantCoeff)

variable {F G : Diagram} {N : ℕ}

/-- Reading a factor `ν = T ^ Q` in the variable of the change of variable. -/
theorem theta_pow_mul_subst_eq_one {ν T θ : PowerSeries HField} {b Q : ℕ}
    (h : ∀ i < b, coeff i ν = coeff i (T ^ Q))
    (inverse : PowerSeries.subst (PowerSeries.X * θ) T * θ = 1) :
    ∀ i < b, coeff i (θ ^ Q * PowerSeries.subst (PowerSeries.X * θ) ν)
      = coeff i (1 : PowerSeries HField) := by
  set φ : PowerSeries HField := PowerSeries.X * θ with hφ
  have hs : PowerSeries.HasSubst φ := PowerSeries.HasSubst.of_constantCoeff_zero' (by
    rw [hφ, map_mul, PowerSeries.constantCoeff_X, zero_mul])
  have low : (PowerSeries.X : PowerSeries HField) ^ b ∣ ν - T ^ Q :=
    PowerSeries.X_pow_dvd_iff.2 fun i hi => by rw [map_sub, h i hi, sub_self]
  obtain ⟨r, hr⟩ := low
  have e : ν = T ^ Q + PowerSeries.X ^ b * r := by rw [← hr]; ring
  have value : θ ^ Q * PowerSeries.subst φ ν
      = 1 + PowerSeries.X ^ b * (θ ^ Q * θ ^ b * PowerSeries.subst φ r) := by
    have one : θ ^ Q * PowerSeries.subst φ T ^ Q = 1 := by
      rw [← mul_pow, mul_comm, inverse, one_pow]
    rw [e, PowerSeries.subst_add hs, PowerSeries.subst_mul hs, PowerSeries.subst_pow hs,
      PowerSeries.subst_pow hs, PowerSeries.subst_X hs, mul_add, one, hφ, mul_pow]
    ring
  intro i hi
  rw [value, map_add, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega), add_zero]

/-- **`eq:center-two-gauges`.**  `Q`, `E + K`, `Q` are the two equal margins and the length of the
matched interval: `N = E + K + 2 Q`. -/
theorem center_two_gauges {Q E K b p : ℕ} {T θ : PowerSeries HField} {D : Diagram}
    (h : Coequal F G N) (I : ItemOf F Q (E + K) D) (span_eq : N = E + K + 2 * Q)
    (T0 : constantCoeff T = 1) (E0 : 0 < E) (K0 : 0 < K) (bp : b ≤ p)
    (spacing : ∀ q, ent h.xM q (N - E - q) ≠ 0 → p ∣ q)
    (active : ent h.xM Q (N - E - Q) ≠ 0) (first : ∀ i < Q, ent h.xM i (N - E - i) = 0)
    (X' : ℕ → ℕ → HField) (below : ∀ r c, r + c < N - E → X' r c = 0)
    (subs : ∀ r ≤ N, ∀ c ≤ N, ent h.xM r c = SkewExistenceAyb.Slab.subst T X' r c)
    (strip₀ : StrictStrip N E b 0 X') (strip₁ : StrictStrip N E b Q X')
    (inverse : PowerSeries.subst (PowerSeries.X * θ) T * θ = 1) :
    (∀ A (J : ItemOf F Q (E + K) A), ∀ i < b,
        coeff i (θ ^ Q * PowerSeries.subst (PowerSeries.X * θ) (J.nu h.left))
            = coeff i (1 : PowerSeries HField) ∧
          coeff i (θ ^ Q * PowerSeries.subst (PowerSeries.X * θ) (J.mu h.left))
            = coeff i (1 : PowerSeries HField)) ∧
      ∀ A (J : ItemOf G Q (E + K) A), ∀ i < b,
        coeff i (θ ^ Q * PowerSeries.subst (PowerSeries.X * θ) (J.nu h.right))
            = coeff i (1 : PowerSeries HField) ∧
          coeff i (θ ^ Q * PowerSeries.subst (PowerSeries.X * θ) (J.mu h.right))
            = coeff i (1 : PowerSeries HField) := by
  have z : N - E - Q - K = Q := by omega
  obtain ⟨hF, hG, -⟩ := holder_item1_spacing (a := Q) (H := E) (K := K) (b := b) (p := p) h I T0
    E0 K0 bp spacing active first X' below subs strip₀ strip₁ (by rw [z]; exact strip₁)
  rw [z] at hF hG
  refine ⟨fun A J i hi => ?_, fun A J i hi => ?_⟩
  · exact ⟨theta_pow_mul_subst_eq_one (fun k hk => (hF A J k hk).1) inverse i hi,
      theta_pow_mul_subst_eq_one (fun k hk => (hF A J k hk).2) inverse i hi⟩
  · exact ⟨theta_pow_mul_subst_eq_one (fun k hk => (hG A J k hk).1) inverse i hi,
      theta_pow_mul_subst_eq_one (fun k hk => (hG A J k hk).2) inverse i hi⟩

end SkewExistenceAyb.CellComp
