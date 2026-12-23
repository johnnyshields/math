/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.BulkClock

/-!
# The clock spacing to second order

`BulkClock.ClockData.exists_spacing` is the mean value theorem: two points' phase difference is
their distance times the phase derivative *somewhere between*.  §9 `lem:bulk-clock` of
`../shields-2026-exterior-sinc-hierarchies.tex` wants the derivative *at the left endpoint*,
\[
  \rho_{n,j}-\rho_{n,j+1}=\frac{\pi}{-n\vartheta'(\rho_{n,j})}+O(n^{-2}),
\]
and the difference between the two is exactly what a modulus of continuity for `ϑ'` controls.

The estimate is one subtraction of reciprocals.  The intermediate point is within `y - x` of the
left endpoint, so the two phase derivatives differ by at most `nL(y-x) + K`; the spacing itself is
`O(1/n)`; and both denominators are `O(n)`.  So the discrepancy is `O(1)/O(n²)`, which is
`abs_spacing_sub_le`.  `abs_spacing_sub_le_sq` makes the constant explicit once the phase
difference is bounded and `n` is past `2K/c`.

This completes `lem:bulk-clock`: simplicity, one zero per cell, uniqueness where the cosine is
small, the spacing identity, its `O(1/n)` scale, and now the `O(n^{-2})` refinement.  What the
lemma is *applied* to — that the staircase determinant has this shape — is `lem:bulk-two-channel`,
whose own generic content is `TwoChannel`.

## Main results

* `abs_spacing_sub_le` — **the discrepancy, with its numerator and denominator exhibited**.
* `abs_spacing_sub_le_sq` — and the `C/n²` form.

Sorry-free.
-/

open Filter Set Topology

namespace ExtSinc

namespace ClockData

variable {a b : ℝ} (D : ClockData a b)

/-- **The spacing at the left endpoint, to second order.**  Replacing the mean value theorem's
intermediate point by the left endpoint costs `Δ·(nL(y-x) + K)` over `(nc - K)(nc)`: an `O(1)`
numerator over an `O(n²)` denominator once `Δ` and `y - x` are the `O(1)` and `O(1/n)` the clock
law provides. -/
theorem abs_spacing_sub_le {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ u ∈ Set.Icc a b, ∀ w ∈ Set.Icc a b, |D.θ' u - D.θ' w| ≤ L * |u - w|)
    (n : ℕ) (hn0 : 0 < n) (hn : D.K < (n : ℝ) * D.c) {x y : ℝ} (hlt : x < y)
    (hsub : Set.Icc x y ⊆ Set.Icc a b) :
    |(y - x) - (D.psi n x - D.psi n y) / ((n : ℝ) * (-D.θ' x))|
      ≤ (D.psi n x - D.psi n y) * ((n : ℝ) * L * (y - x) + D.K)
        / (((n : ℝ) * D.c - D.K) * ((n : ℝ) * D.c)) := by
  obtain ⟨ξ, hξ, hid⟩ := D.exists_spacing n hlt hsub
  have hxab : x ∈ Set.Icc a b := hsub (Set.left_mem_Icc.mpr hlt.le)
  have hξab : ξ ∈ Set.Icc a b := hsub (Set.Ioo_subset_Icc_self hξ)
  have hylt : (0 : ℝ) < y - x := sub_pos.mpr hlt
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hnc : (0 : ℝ) < (n : ℝ) * D.c := mul_pos hnpos D.hc
  have hdξ : (n : ℝ) * D.c - D.K ≤ -((n : ℝ) * D.θ' ξ + D.δ' ξ) := by
    have := D.psi_deriv_le n hξab
    linarith
  have hdξpos : (0 : ℝ) < -((n : ℝ) * D.θ' ξ + D.δ' ξ) := lt_of_lt_of_le (by linarith) hdξ
  have hdx : (n : ℝ) * D.c ≤ (n : ℝ) * (-D.θ' x) := by
    have hθ := D.hθ'le x hxab
    nlinarith
  have hdxpos : (0 : ℝ) < (n : ℝ) * (-D.θ' x) := lt_of_lt_of_le hnc hdx
  have hΔ : D.psi n x - D.psi n y = -((n : ℝ) * D.θ' ξ + D.δ' ξ) * (y - x) := by linarith [hid]
  have hΔpos : (0 : ℝ) ≤ D.psi n x - D.psi n y := by rw [hΔ]; positivity
  -- The difference of the two reciprocals, as a generic identity.
  have hgen : ∀ u v w : ℝ, u ≠ 0 → v ≠ 0 → w - u * w / v = u * w * (v - u) / (u * v) := by
    intro u v w hu hv
    field_simp
  have hdiff : (y - x) - (D.psi n x - D.psi n y) / ((n : ℝ) * (-D.θ' x))
      = (D.psi n x - D.psi n y)
        * ((n : ℝ) * (-D.θ' x) - -((n : ℝ) * D.θ' ξ + D.δ' ξ))
        / (-((n : ℝ) * D.θ' ξ + D.δ' ξ) * ((n : ℝ) * (-D.θ' x))) := by
    rw [hΔ]
    exact hgen _ _ _ (ne_of_gt hdξpos) (ne_of_gt hdxpos)
  -- The two phase derivatives differ by at most `nL(y-x) + K`.
  have hnum : |(n : ℝ) * (-D.θ' x) - -((n : ℝ) * D.θ' ξ + D.δ' ξ)|
      ≤ (n : ℝ) * L * (y - x) + D.K := by
    have heq : (n : ℝ) * (-D.θ' x) - -((n : ℝ) * D.θ' ξ + D.δ' ξ)
        = (n : ℝ) * (D.θ' ξ - D.θ' x) + D.δ' ξ := by ring
    have hlip := hLip ξ hξab x hxab
    have hxi : |ξ - x| ≤ y - x := by
      rw [abs_of_pos (sub_pos.mpr hξ.1)]
      linarith [hξ.2]
    have hδ := D.hδ'le ξ hξab
    have h1 : (n : ℝ) * |D.θ' ξ - D.θ' x| ≤ (n : ℝ) * (L * (y - x)) :=
      mul_le_mul_of_nonneg_left (hlip.trans (mul_le_mul_of_nonneg_left hxi hL)) hnpos.le
    calc |(n : ℝ) * (-D.θ' x) - -((n : ℝ) * D.θ' ξ + D.δ' ξ)|
        = |(n : ℝ) * (D.θ' ξ - D.θ' x) + D.δ' ξ| := by rw [heq]
      _ ≤ |(n : ℝ) * (D.θ' ξ - D.θ' x)| + |D.δ' ξ| := abs_add_le _ _
      _ ≤ (n : ℝ) * L * (y - x) + D.K := by
          rw [abs_mul, abs_of_nonneg hnpos.le]
          linarith
  rw [hdiff, abs_div, abs_mul, abs_of_nonneg hΔpos,
    abs_of_pos (mul_pos hdξpos hdxpos)]
  have hnumpos : (0 : ℝ) ≤ (n : ℝ) * L * (y - x) + D.K :=
    le_trans (abs_nonneg _) hnum
  exact div_le_div₀ (mul_nonneg hΔpos hnumpos) (mul_le_mul_of_nonneg_left hnum hΔpos)
    (mul_pos (by linarith) hnc) (mul_le_mul hdξ hdx hnc.le (by linarith))

/-- **The `O(n^{-2})` form.**  Once the phase difference is bounded by `Δ₀` and `n` is past
`2K/c`, the discrepancy is at most `2Δ₀(2LΔ₀/c + K)/(n²c²)` — the clock law's `O(n^{-2})`, with
its constant exhibited in the data. -/
theorem abs_spacing_sub_le_sq {L Δ₀ : ℝ} (hL : 0 ≤ L) (hΔ₀ : 0 ≤ Δ₀) (hK : 0 ≤ D.K)
    (hLip : ∀ u ∈ Set.Icc a b, ∀ w ∈ Set.Icc a b, |D.θ' u - D.θ' w| ≤ L * |u - w|)
    (n : ℕ) (hn0 : 0 < n) (h2K : 2 * D.K ≤ (n : ℝ) * D.c) {x y : ℝ} (hlt : x < y)
    (hsub : Set.Icc x y ⊆ Set.Icc a b) (hΔle : D.psi n x - D.psi n y ≤ Δ₀) :
    |(y - x) - (D.psi n x - D.psi n y) / ((n : ℝ) * (-D.θ' x))|
      ≤ 2 * Δ₀ * (2 * L * Δ₀ / D.c + D.K) / ((n : ℝ) ^ 2 * D.c ^ 2) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hnc : (0 : ℝ) < (n : ℝ) * D.c := mul_pos hnpos D.hc
  have hKlt : D.K < (n : ℝ) * D.c := by linarith
  have hdpos : (0 : ℝ) < (n : ℝ) * D.c - D.K := by linarith
  have hdhalf : (n : ℝ) * D.c / 2 ≤ (n : ℝ) * D.c - D.K := by linarith
  have hyx0 : (0 : ℝ) < y - x := sub_pos.mpr hlt
  have hnL : (0 : ℝ) ≤ (n : ℝ) * L := mul_nonneg hnpos.le hL
  have hnn : (0 : ℝ) ≤ 2 * L * Δ₀ / D.c + D.K :=
    add_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL) hΔ₀) D.hc.le) hK
  -- The spacing is `O(1/n)`.
  have hyx : y - x ≤ 2 * Δ₀ / ((n : ℝ) * D.c) := by
    have h1 := D.sub_le_of_psi_diff n hlt hsub hKlt
    have h2 : (D.psi n x - D.psi n y) / ((n : ℝ) * D.c - D.K) ≤ Δ₀ / ((n : ℝ) * D.c / 2) :=
      div_le_div₀ hΔ₀ hΔle (by linarith) hdhalf
    have h3 : Δ₀ / ((n : ℝ) * D.c / 2) = 2 * Δ₀ / ((n : ℝ) * D.c) := by field_simp
    rw [h3] at h2
    exact h1.trans h2
  -- The numerator is `O(1)`.
  have hlin : (n : ℝ) * L * (y - x) ≤ 2 * L * Δ₀ / D.c := by
    have hstep := mul_le_mul_of_nonneg_left hyx hnL
    have heq : (n : ℝ) * L * (2 * Δ₀ / ((n : ℝ) * D.c)) = 2 * L * Δ₀ / D.c := by
      field_simp
    rw [heq] at hstep
    exact hstep
  have hnum : (D.psi n x - D.psi n y) * ((n : ℝ) * L * (y - x) + D.K)
      ≤ Δ₀ * (2 * L * Δ₀ / D.c + D.K) :=
    mul_le_mul hΔle (by linarith) (add_nonneg (mul_nonneg hnL hyx0.le) hK) hΔ₀
  -- The denominator is `O(n²)`.
  have hsq : (0 : ℝ) < (n : ℝ) ^ 2 * D.c ^ 2 / 2 := by
    have := pow_pos hnc 2
    nlinarith
  have hden : (n : ℝ) ^ 2 * D.c ^ 2 / 2 ≤ ((n : ℝ) * D.c - D.K) * ((n : ℝ) * D.c) := by
    nlinarith
  calc |(y - x) - (D.psi n x - D.psi n y) / ((n : ℝ) * (-D.θ' x))|
      ≤ (D.psi n x - D.psi n y) * ((n : ℝ) * L * (y - x) + D.K)
        / (((n : ℝ) * D.c - D.K) * ((n : ℝ) * D.c)) :=
        abs_spacing_sub_le D hL hLip n hn0 hKlt hlt hsub
    _ ≤ Δ₀ * (2 * L * Δ₀ / D.c + D.K) / ((n : ℝ) ^ 2 * D.c ^ 2 / 2) :=
        div_le_div₀ (mul_nonneg hΔ₀ hnn) hnum hsq hden
    _ = 2 * Δ₀ * (2 * L * Δ₀ / D.c + D.K) / ((n : ℝ) ^ 2 * D.c ^ 2) := by
        rw [div_div_eq_mul_div]
        ring

end ClockData

/-! ### Axiom footprint -/

/--
info: 'ExtSinc.ClockData.abs_spacing_sub_le' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms ClockData.abs_spacing_sub_le

/--
info: 'ExtSinc.ClockData.abs_spacing_sub_le_sq' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms ClockData.abs_spacing_sub_le_sq

end ExtSinc
