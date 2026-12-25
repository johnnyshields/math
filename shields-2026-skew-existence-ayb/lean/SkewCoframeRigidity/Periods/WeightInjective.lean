/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/Periods/WeightInjective.lean (the cited common cut window of the coframe paper)
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.MvPowerSeries.Order
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Div

/-!
# Injectivity of the restriction on a fixed weight below the generator weight

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «The periods measured by strict row
replacements» (`thm:periodic-gcd`, `sc:first-rejecting-row`): restriction to the graph is injective
on polynomials of a fixed weight below the weight of the generator `s` of its kernel.

Let `R = ℚ[σ]` with a weight `w : σ → ℕ`, let `s ∈ R` be weighted homogeneous of weight `n`, and
let `ρ : R → K` be a ring homomorphism whose kernel is contained in `(s)`.  A weighted
homogeneous element of weight below `n` killed by `ρ` is zero.  The same holds coefficientwise
for the remainder of a polynomial over `R` with weighted homogeneous coefficients of one weight on
division by a monic polynomial with rational coefficients, so divisibility by such a polynomial
is detected after restriction.

Sorry-free.
-/

namespace SkewCoframeRigidity.Periods

open Polynomial

variable {σ : Type*}

/-- A weighted homogeneous polynomial of weight below that of a weighted homogeneous divisor
vanishes. -/
theorem eq_zero_of_dvd_of_weight_lt (w : σ → ℕ) {s p : MvPolynomial σ ℚ} {n m : ℕ}
    (hs : s.IsWeightedHomogeneous w n) (hp : p.IsWeightedHomogeneous w m) (hnm : m < n)
    (hdvd : s ∣ p) : p = 0 := by
  by_contra hp0
  obtain ⟨q, hq⟩ := hdvd
  have hord : (p : MvPowerSeries σ ℚ).weightedOrder w ≤ m := by
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp hp0
    have hw := hp hd
    have := MvPowerSeries.weightedOrder_le w (f := (p : MvPowerSeries σ ℚ))
      (d := d) (by simpa [MvPolynomial.coeff_coe] using hd)
    rwa [hw] at this
  have hge : (n : ℕ∞) ≤ (s : MvPowerSeries σ ℚ).weightedOrder w := by
    apply MvPowerSeries.le_weightedOrder
    intro d hd
    rw [MvPolynomial.coeff_coe]
    by_contra hne
    have := hs hne
    rw [this] at hd
    exact lt_irrefl _ hd
  have hmul : (p : MvPowerSeries σ ℚ).weightedOrder w =
      (s : MvPowerSeries σ ℚ).weightedOrder w + (q : MvPowerSeries σ ℚ).weightedOrder w := by
    rw [hq, MvPolynomial.coe_mul]
    exact MvPowerSeries.weightedOrder_mul w _ _
  have h1 : (s : MvPowerSeries σ ℚ).weightedOrder w ≤ m :=
    le_trans (hmul ▸ le_self_add) hord
  exact absurd (Nat.cast_le.mp (hge.trans h1)) (by omega)

/-- Restriction is injective on weighted homogeneous elements of weight below `n`, when its
kernel lies in the ideal of a weighted homogeneous element of weight `n`. -/
theorem eq_zero_of_map_eq_zero_of_weight_lt (w : σ → ℕ) {K : Type*} [Semiring K]
    (ρ : MvPolynomial σ ℚ →+* K) {s p : MvPolynomial σ ℚ} {n m : ℕ}
    (hker : ∀ x, ρ x = 0 → s ∣ x)
    (hs : s.IsWeightedHomogeneous w n) (hp : p.IsWeightedHomogeneous w m) (hnm : m < n)
    (hρ : ρ p = 0) : p = 0 :=
  eq_zero_of_dvd_of_weight_lt w hs hp hnm (hker p hρ)

variable (w : σ → ℕ) (m : ℕ)

/-- The ℚ-submodule of weighted homogeneous polynomials of weight `m`. -/
abbrev Wt : Submodule ℚ (MvPolynomial σ ℚ) := MvPolynomial.weightedHomogeneousSubmodule ℚ w m

/-- The coefficients of the remainder on division by a monic polynomial with rational
coefficients are rational combinations of the coefficients of the dividend. -/
theorem coeff_modByMonic_mem {Φ0 : ℚ[X]} (hΦ : Φ0.Monic) {D : (MvPolynomial σ ℚ)[X]}
    (hD : ∀ i, D.coeff i ∈ Wt (σ := σ) w m) (j : ℕ) :
    (D %ₘ Φ0.map (algebraMap ℚ (MvPolynomial σ ℚ))).coeff j ∈ Wt (σ := σ) w m := by
  have hD' : D = ∑ i ∈ Finset.range (D.natDegree + 1), D.coeff i • (Polynomial.X ^ i : (MvPolynomial σ ℚ)[X]) := by
    conv_lhs => rw [D.as_sum_range' (D.natDegree + 1) (Nat.lt_succ_self _)]
    simp [Polynomial.smul_eq_C_mul, Polynomial.C_mul_X_pow_eq_monomial]
  have hmod : D %ₘ Φ0.map (algebraMap ℚ (MvPolynomial σ ℚ)) =
      ∑ i ∈ Finset.range (D.natDegree + 1),
        D.coeff i • (((Polynomial.X ^ i : ℚ[X]) %ₘ Φ0).map (algebraMap ℚ (MvPolynomial σ ℚ))) := by
    conv_lhs => rw [hD']
    have := map_sum (modByMonicHom (Φ0.map (algebraMap ℚ (MvPolynomial σ ℚ))))
      (fun i => D.coeff i • (Polynomial.X ^ i : (MvPolynomial σ ℚ)[X])) (Finset.range (D.natDegree + 1))
    simp only [modByMonicHom_apply] at this
    rw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_modByMonic, Polynomial.map_modByMonic _ hΦ]
    simp
  rw [hmod, Polynomial.finsetSum_coeff]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [Polynomial.coeff_smul, Polynomial.coeff_map]
  have : D.coeff i * algebraMap ℚ (MvPolynomial σ ℚ) (((Polynomial.X ^ i : ℚ[X]) %ₘ Φ0).coeff j) =
      (((Polynomial.X ^ i : ℚ[X]) %ₘ Φ0).coeff j) • D.coeff i := by
    rw [Algebra.smul_def, mul_comm]
  simp only [smul_eq_mul]
  rw [this]
  exact Submodule.smul_mem _ _ (hD i)

variable {K : Type*} [CommRing K]

/-- Restriction commutes with the remainder by a monic polynomial with rational coefficients,
and a remainder coefficient of weight below the generator weight vanishes iff its restriction
does. -/
theorem coeff_modByMonic_eq_zero_iff (ρ : MvPolynomial σ ℚ →+* K) {s : MvPolynomial σ ℚ} {n : ℕ}
    (hker : ∀ x, ρ x = 0 → s ∣ x) (hs : s.IsWeightedHomogeneous w n) (hnm : m < n)
    {Φ0 : ℚ[X]} (hΦ : Φ0.Monic) {D : (MvPolynomial σ ℚ)[X]}
    (hD : ∀ i, D.coeff i ∈ Wt (σ := σ) w m) (j : ℕ) :
    (D %ₘ Φ0.map (algebraMap ℚ (MvPolynomial σ ℚ))).coeff j = 0 ↔
      ((D.map ρ) %ₘ (Φ0.map (algebraMap ℚ (MvPolynomial σ ℚ))).map ρ).coeff j = 0 := by
  have hmonic : (Φ0.map (algebraMap ℚ (MvPolynomial σ ℚ))).Monic := hΦ.map _
  rw [← Polynomial.map_modByMonic _ hmonic, Polynomial.coeff_map]
  constructor
  · intro h; rw [h, map_zero]
  · intro h
    exact eq_zero_of_map_eq_zero_of_weight_lt w ρ hker hs
      ((MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).1 (coeff_modByMonic_mem w m hΦ hD j)) hnm h

/-- Divisibility by a monic polynomial with rational coefficients is detected after
restriction, for polynomials whose coefficients are weighted homogeneous of one weight below
the generator weight. -/
theorem dvd_iff_dvd_map_of_weight (ρ : MvPolynomial σ ℚ →+* K) {s : MvPolynomial σ ℚ} {n : ℕ}
    (hker : ∀ x, ρ x = 0 → s ∣ x) (hs : s.IsWeightedHomogeneous w n) (hnm : m < n)
    {Φ0 : ℚ[X]} (hΦ : Φ0.Monic) {D : (MvPolynomial σ ℚ)[X]}
    (hD : ∀ i, D.coeff i ∈ Wt (σ := σ) w m) :
    Φ0.map (algebraMap ℚ (MvPolynomial σ ℚ)) ∣ D ↔
      (Φ0.map (algebraMap ℚ (MvPolynomial σ ℚ))).map ρ ∣ D.map ρ := by
  have hmonic : (Φ0.map (algebraMap ℚ (MvPolynomial σ ℚ))).Monic := hΦ.map _
  constructor
  · exact fun h => Polynomial.map_dvd ρ h
  · intro h
    rw [← Polynomial.modByMonic_eq_zero_iff_dvd hmonic]
    refine Polynomial.ext fun j => ?_
    rw [Polynomial.coeff_zero, coeff_modByMonic_eq_zero_iff w m ρ hker hs hnm hΦ hD j,
      (Polynomial.modByMonic_eq_zero_iff_dvd (hmonic.map ρ)).2 h]
    simp

end SkewCoframeRigidity.Periods
