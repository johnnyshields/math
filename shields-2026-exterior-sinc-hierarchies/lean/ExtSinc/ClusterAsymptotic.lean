/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.PencilCoefficients
import ExtSinc.RelativeTail

/-!
# `thm:exterior-cluster` (ii) on the staircase minor

Three pieces have been sitting beside each other:

* `PencilCoefficients.det_staircase_cluster_pencil`, an **identity** on `D_{n,k}(p)` — leading term
  plus tail — over hypotheses about the symbol and its level set;
* `ClusterResidue.norm_cluster_tail_le_geom`, a geometric **bound** on that tail;
* `RelativeTail.relative_tail_bound`, the **comparison** reconciling the tail's scale with the
  leading term's.

This module composes them into `eq:exterior-determinant-asymptotic` of
`../shields-2026-exterior-sinc-hierarchies.tex`:
\[
  \bigl\|D_{n,k}(p)-\mathcal A_k\,\mathfrak r_k^{-n}\bigr\|
    \le K\,q^n\,\bigl\|\mathfrak r_k^{-n}\bigr\|,
  \qquad q=(s/s_0)^k(s_0/R),
\]
with `K` explicit and free of `n`.  Nothing is estimated here that was not already estimated; the
work is matching the three shapes, and the point is what the result then takes as input: only the
cluster's extreme moduli `s₀ ≤ ‖a_i‖ ≤ s`, a bound `M` for the resolvent on the outer circle, a
bound `B` for the residue mass, and the slot-ratio identity that
`ClusterResidue.outerSlotBound_eq_geom` supplies.

`q < 1` is the modulus gap dominating the cluster's spread, exactly as in `RelativeTail`.

## Main results

* `norm_coeff_prefactor` — the decomposition's prefactor has norm `1/(k!(2π)^k)`.
* `norm_staircaseMinor_sub_amplitude_le` — **the asymptotic, on `D_{n,k}(p)`**.

Sorry-free.
-/

open scoped Real
open Complex Filter Metric Set Topology

namespace ExtSinc

/-- The prefactor of the `k`-fold decomposition has norm `1/(k!(2π)^k)`. -/
theorem norm_coeff_prefactor (k : ℕ) (m : ℕ) :
    ‖((-1 : ℂ)) ^ m / ((Nat.factorial k : ℂ) * (2 * Real.pi * I) ^ k)‖
      = ((Nat.factorial k : ℝ) * (2 * Real.pi) ^ k)⁻¹ := by
  have h2pi : ‖(2 * (Real.pi : ℂ) * I)‖ = 2 * Real.pi := by
    simp [abs_of_pos Real.pi_pos]
  rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_mul, norm_pow, h2pi,
    Complex.norm_natCast, one_div]

/-- **Paper §6 `thm:exterior-cluster` (ii), on `D_{n,k}(p)`.**  The staircase minor differs from
`𝒜_k𝔯_k^{-n}` by at most `K q^n‖𝔯_k^{-n}‖`, with `K` free of `n` and `q = (s/s₀)^k(s₀/R)`.

Every hypothesis is about the symbol, its level set, and the cluster's extreme moduli.  The last
two, `hq` and `hqle`, are the slot-ratio identity — discharged by
`ClusterResidue.outerSlotBound_eq_geom` — and the geometric factor staying below `1`. -/
theorem norm_staircaseMinor_sub_amplitude_le {k : ℕ} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R)
    {d : ℕ → ℂ} {p : ℂ} {H : ℂ → ℂ} (hp : p ≠ 0) (hH : Differentiable ℂ H)
    (hHcoeff : ∀ j, taylorCoeff H j = PowerSeries.coeff j (hSeries d))
    {a : ℕ → ℂ} {G : ℂ → ℂ} (hfac : FactoredOn (fun t => H t - p⁻¹) 0 R k a G)
    (hinner : ∀ t : ℂ, ‖t‖ ≤ ρ → H t ≠ p⁻¹)
    (hinj : Function.Injective fun i : Fin k => a i)
    {s s₀ M B Cg : ℝ} (hs₀ : 0 < s₀) (hs : 0 < s)
    (hlo : ∀ i : Fin k, s₀ ≤ ‖a i‖) (hhi : ∀ i : Fin k, ‖a i‖ ≤ s)
    (hM : 0 ≤ M) (hGM : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖(1 - p * H z)⁻¹‖ ≤ M)
    (hB : ∑ i : Fin k, ‖(p * -deriv H (a i))⁻¹‖ ≤ B) (hCg : 0 ≤ Cg) (n : ℕ)
    (hq : outerSlotBound k R M (-(n : ℤ) - k)
        = (Cg * (s₀ / R) ^ (n + k)) * residueSlotBound k s s₀ B (-(n : ℤ) - k))
    (hqle : Cg * (s₀ / R) ^ (n + k) ≤ 1) :
    ‖staircaseMinor p d k n
        - exteriorAmplitude p (fun i : Fin k => a i) (fun i : Fin k => -deriv H (a i))
            * (∏ i : Fin k, a i) ^ (-(n : ℤ))‖
      ≤ ((Nat.factorial k : ℝ) * (B * max 1 s ^ (2 * ((k : ℤ) - 1))) ^ k * ((s₀ ^ k) ^ k)⁻¹
          * ((2 ^ k - 1) * Cg * (s₀ / R) ^ k))
        * ((s / s₀) ^ k * (s₀ / R)) ^ n
        * ‖(∏ i : Fin k, a i) ^ (-(n : ℤ))‖ := by
  have hR : 0 < R := lt_of_lt_of_le hρ hρR
  have hB0 : 0 ≤ B := le_trans (Finset.sum_nonneg fun i _ => norm_nonneg _) hB
  have hMs : (0 : ℝ) < max 1 s ^ (2 * ((k : ℤ) - 1)) :=
    zpow_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 s)) _
  -- The identity, rearranged.
  have hid := det_staircase_cluster_pencil hρ hρR hp hH hHcoeff hfac hinner hinj n
  have hsub : staircaseMinor p d k n
      - exteriorAmplitude p (fun i : Fin k => a i) (fun i : Fin k => -deriv H (a i))
          * (∏ i : Fin k, a i) ^ (-(n : ℤ))
      = (-1) ^ (k * (k - 1) / 2) / ((Nat.factorial k : ℂ) * (2 * Real.pi * I) ^ k)
        * ∑ T ∈ ((Finset.univ : Finset (Fin k)).powerset).erase ∅,
            permPairSum (-(n : ℤ) - (k : ℤ)) fun j m =>
              if j ∈ T then (∮ t in C(0, R), (1 - p * H t)⁻¹ * t ^ m)
              else -(2 * Real.pi * I) * ∑ i : Fin k, (p * -deriv H (a i))⁻¹ * a i ^ m := by
    rw [hid]; ring
  -- The tail bound.
  have htail := norm_cluster_tail_le_geom (G := fun t => (1 - p * H t)⁻¹)
    (a := fun i : Fin k => a i) (b := fun i : Fin k => (p * -deriv H (a i))⁻¹)
    hR hM hGM hs₀ hlo hhi hB (by omega : (-(n : ℤ) - (k : ℤ)) ≤ 0) hq
  -- The residue slot bound, in the shape `RelativeTail` consumes.
  have hres : residueSlotBound k s s₀ B (-(n : ℤ) - (k : ℤ))
      = (2 * Real.pi * (B * max 1 s ^ (2 * ((k : ℤ) - 1)))) * (s₀ ^ (n + k))⁻¹ := by
    rw [residueSlotBound,
      show (-(n : ℤ) - (k : ℤ)) = -((n + k : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast]
    ring
  -- Assemble the bound on the tail, prefactor included.
  have hTle : ‖staircaseMinor p d k n
      - exteriorAmplitude p (fun i : Fin k => a i) (fun i : Fin k => -deriv H (a i))
          * (∏ i : Fin k, a i) ^ (-(n : ℤ))‖
      ≤ ((Nat.factorial k : ℝ) * (B * max 1 s ^ (2 * ((k : ℤ) - 1))) ^ k)
        * ((s₀ ^ (n + k)) ^ k)⁻¹
        * ((1 + Cg * (s₀ / R) ^ (n + k)) ^ k - 1) := by
    rw [hsub, norm_mul, norm_coeff_prefactor]
    refine le_trans (mul_le_mul_of_nonneg_left htail (by positivity)) (le_of_eq ?_)
    have hrewrite : (residueSlotBound k s s₀ B (-(n : ℤ) - (k : ℤ))) ^ k
        = (2 * Real.pi) ^ k * (B * max 1 s ^ (2 * ((k : ℤ) - 1))) ^ k
          * ((s₀ ^ (n + k)) ^ k)⁻¹ := by
      rw [hres, mul_pow, mul_pow, inv_pow]
    rw [hrewrite]
    have hfac : ((Nat.factorial k : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hpi : ((2 * Real.pi) ^ k : ℝ) ≠ 0 := by positivity
    have halg : ∀ f pk W X Y : ℝ, f ≠ 0 → pk ≠ 0 →
        (f * pk)⁻¹ * (f ^ 2 * (pk * W * X) * Y) = f * W * X * Y := by
      intro f pk W X Y hf hpk
      field_simp
    exact halg _ _ _ _ _ hfac hpi
  -- The leading scale is at least `s^{-kn}`.
  have hane : ∀ i : Fin k, (0 : ℝ) < ‖a i‖ := fun i => lt_of_lt_of_le hs₀ (hlo i)
  have hprodpos : (0 : ℝ) < ∏ i : Fin k, ‖a i‖ :=
    Finset.prod_pos fun i _ => hane i
  have hnorm : ‖(∏ i : Fin k, a i) ^ (-(n : ℤ))‖ = ((∏ i : Fin k, ‖a i‖) ^ n)⁻¹ := by
    rw [norm_zpow, norm_prod, zpow_neg, zpow_natCast]
  have hL : ((s ^ (k * n)) : ℝ)⁻¹ ≤ ‖(∏ i : Fin k, a i) ^ (-(n : ℤ))‖ := by
    rw [hnorm]
    refine inv_anti₀ (by positivity) ?_
    calc (∏ i : Fin k, ‖a i‖) ^ n ≤ (s ^ k) ^ n := by
          refine pow_le_pow_left₀ hprodpos.le ?_ n
          calc ∏ i : Fin k, ‖a i‖ ≤ ∏ _i : Fin k, s :=
                Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => hhi i
            _ = s ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = s ^ (k * n) := by rw [← pow_mul]
  -- The comparison.
  exact relative_tail_bound (T := fun _ => ‖staircaseMinor p d k n
      - exteriorAmplitude p (fun i : Fin k => a i) (fun i : Fin k => -deriv H (a i))
          * (∏ i : Fin k, a i) ^ (-(n : ℤ))‖)
    (L := fun _ => ‖(∏ i : Fin k, a i) ^ (-(n : ℤ))‖) hs₀ hs hR
    (by positivity) hCg hTle hqle hL

/-! ### Axiom footprint -/

/--
info: 'ExtSinc.norm_coeff_prefactor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms norm_coeff_prefactor

/--
info: 'ExtSinc.norm_staircaseMinor_sub_amplitude_le' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms norm_staircaseMinor_sub_amplitude_le

end ExtSinc
