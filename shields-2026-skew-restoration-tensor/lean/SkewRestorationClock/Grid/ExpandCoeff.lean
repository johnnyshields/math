/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/ExpandCoeff.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Grid.Gridded

/-!
# Coefficients of a product with an expanded series

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:extension`, proof): "Multiplying both trial signals by `r(z^p)` preserves every fixed hole.
The port values are now `a_0 d_{a+j}` and `b_0 ∑_{i ≤ a+j} c_{a+j-i} d_i`."

For a series `ρ` in the coarse variable and any series `f`, the coefficient of `ρ(z^p) f` at the
degree `k` is `∑_{i ≤ k / p} ρ_i f_{k - i p}` (`coeff_expand_mul_sum`).  At a port position
`b p + t` with phase `t < p` this is `∑_{i ≤ b} ρ_i f_{(b - i) p + t}` (`coeff_expand_mul_port`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open PowerSeries

variable {K : Type*} [CommRing K] {p : ℕ}

/-- **The coefficient of `ρ(z^p) f` at degree `k`** is `∑_{i ≤ k / p} ρ_i f_{k - i p}`. -/
theorem coeff_expand_mul_sum (hp : p ≠ 0) (ρ f : K⟦X⟧) (k : ℕ) :
    coeff k (expand p hp ρ * f) =
      ∑ i ∈ Finset.range (k / p + 1), coeff i ρ * coeff (k - i * p) f := by
  classical
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  set F : ℕ → K := fun x => coeff x (expand p hp ρ) * coeff (k - x) f with hF
  have hpos : 0 < p := Nat.pos_of_ne_zero hp
  have hinj : Set.InjOn (fun i => i * p) (Finset.range (k / p + 1) : Set ℕ) := by
    intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_right hpos h
  have h1 : ∑ i ∈ Finset.range (k / p + 1), coeff i ρ * coeff (k - i * p) f =
      ∑ x ∈ (Finset.range (k / p + 1)).image (fun i => i * p), F x := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hF]
    rw [mul_comm i p, coeff_expand_mul]
  rw [h1]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    have : i ≤ k / p := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have := (Nat.le_div_iff_mul_le hpos).1 this
    exact Finset.mem_range.2 (by omega)
  · intro x hx hnx
    by_cases hd : p ∣ x
    · exfalso
      apply hnx
      obtain ⟨i, rfl⟩ := hd
      refine Finset.mem_image.2 ⟨i, ?_, by rw [mul_comm]⟩
      have hxk : p * i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hx)
      exact Finset.mem_range.2 (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hpos).2
        (by rw [mul_comm]; exact hxk)))
    · simp only [hF]
      rw [coeff_expand_of_not_dvd p hp _ hd, zero_mul]

/-- **The coefficient of `ρ(z^p) f` at a port position `b p + t`**, `t < p`, is
`∑_{i ≤ b} ρ_i f_{(b - i) p + t}`. -/
theorem coeff_expand_mul_port (hp : p ≠ 0) (ρ f : K⟦X⟧) (b : ℕ) {t : ℕ} (ht : t < p) :
    coeff (b * p + t) (expand p hp ρ * f) =
      ∑ i ∈ Finset.range (b + 1), coeff i ρ * coeff ((b - i) * p + t) f := by
  have hpos : 0 < p := Nat.pos_of_ne_zero hp
  have hdiv : (b * p + t) / p = b := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt ht, zero_add]
  rw [coeff_expand_mul_sum, hdiv]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hib : i ≤ b := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h1 : i * p ≤ b * p := Nat.mul_le_mul_right p hib
  have h2 : (b - i) * p = b * p - i * p := Nat.sub_mul b i p
  have h3 : b * p + t - i * p = (b - i) * p + t := by omega
  rw [h3]

/-- The sum over `i ≤ b` of `ρ_i g_{b - i}` is the coefficient of the product. -/
theorem sum_range_coeff_mul (ρ g : K⟦X⟧) (b : ℕ) :
    ∑ i ∈ Finset.range (b + 1), coeff i ρ * coeff (b - i) g = coeff b (ρ * g) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

end SkewRestorationClock.Grid
