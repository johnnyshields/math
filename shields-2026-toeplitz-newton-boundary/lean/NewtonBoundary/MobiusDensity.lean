import NewtonBoundary.QuadraticPacket

/-!
# The band density at the Möbius stratum

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, §4 «M\"obius collapse and the
point-to-band opening» (`sec:mobius-opening`), `cor:mobius-density`
(`eq:mobius-density-estimate`).

`cor:phase-density` gives the limiting measure the density `-θ'/π` on `(-1,1)` with
`θ(x) = \arccos 𝔠(x)`, so that

    d𝜇/dx = 𝔠'(x) / (π√(1 - 𝔠(x)²)) .

That much is the §2 import.  What the corollary adds is the comparison of this density with
the arcsine density `1/(π√(1-x²))`, and it consumes the crossed-factor estimates only through
two scalar bounds: `|𝔠(x) - x| ≤ ε(1 - |x|)` on `[-1,1]`, which is `eq:mobius-cos` as
`QuadraticPacket.abs_sub_le_of_deriv_sub_one_le` delivers it, and `|𝔠'(x) - 1| ≤ ε`, which is
its hypothesis.  Both are proved with `ε = O(E^{1/2})` there, so the estimate below is
`eq:mobius-density-estimate` with the same `ε`.

Proved here:

* `abs_one_sub_sq_sub_le` — the paper's `1 - 𝔠² = (1-x²)(1 + O(ε))`, from
  `1 - 𝔠² = (1-x²) - (𝔠-x)(𝔠+x)` with `|𝔠+x| ≤ 3` and `(1-|x|) ≤ (1-x²)`.
* `abs_sqrt_ratio_sub_one_le` — the same comparison after the square root, with constant `6`.
* `abs_density_mul_arcsine_inv_sub_one_le` and `abs_density_sub_arcsine_le` — the estimate
  itself, in the two forms the corollary states it: the density measured against the arcsine
  density is `1 + O(ε)` uniformly on `(-1,1)`, and the two densities differ by
  `O(ε)/(π√(1-x²))`, which is `O(ε)` uniformly on each compact subset.

The constant is `8ε` rather than an unnamed `O(ε)`.  Nothing here is a measure-theoretic
statement: absolute continuity and the identification of the density are `cor:phase-density`,
quoted from `Shields2026Classification` like the rest of §2, and `density` below is that
density written out.

Sorry-free.
-/

namespace NewtonBoundary

open scoped Real

/-! ### The comparison of `1 - 𝔠²` with `1 - x²` -/

/-- **`cor:mobius-density`, the quadratic comparison.**  `1 - 𝔠² = (1-x²) - (𝔠-x)(𝔠+x)`, so
the two differ by at most `3ε(1-x²)`: the first factor is `O(ε(1-|x|))` by `eq:mobius-cos`,
the second is bounded by `3`, and `(1-|x|) ≤ (1-x²)` on `[-1,1]`. -/
theorem abs_one_sub_sq_sub_le {c x ε : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hε : 0 ≤ ε)
    (hc : |c - x| ≤ ε * (1 - |x|)) (hsum : |c + x| ≤ 3) :
    |(1 - c ^ 2) - (1 - x ^ 2)| ≤ 3 * ε * (1 - x ^ 2) := by
  obtain ⟨hx1, hx2⟩ := hx
  have habs : |x| ≤ 1 := abs_le.mpr ⟨hx1, hx2⟩
  have hfac : (1 : ℝ) - |x| ≤ 1 - x ^ 2 := by
    have hsq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    nlinarith [abs_nonneg x]
  have hrw : (1 - c ^ 2) - (1 - x ^ 2) = -((c - x) * (c + x)) := by ring
  rw [hrw, abs_neg, abs_mul]
  calc |c - x| * |c + x| ≤ (ε * (1 - |x|)) * 3 :=
        mul_le_mul hc hsum (abs_nonneg _) (by positivity)
    _ = 3 * ε * (1 - |x|) := by ring
    _ ≤ 3 * ε * (1 - x ^ 2) := by
        exact mul_le_mul_of_nonneg_left hfac (by positivity)

/-- The comparison survives the square root, with the constant doubled.  Writing
`u = 1 - x²` and `v = 1 - 𝔠²`, the ratio `√u/√v` satisfies `|(√u/√v)² - 1| ≤ 6ε` because
`v ≥ u/2`, and `|w - 1| ≤ |w² - 1|` for `w ≥ 0`. -/
theorem abs_sqrt_ratio_sub_one_le {c x ε : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hε : 0 ≤ ε)
    (hsmall : 3 * ε ≤ 1 / 2) (hc : |c - x| ≤ ε * (1 - |x|)) (hsum : |c + x| ≤ 3) :
    |Real.sqrt (1 - x ^ 2) / Real.sqrt (1 - c ^ 2) - 1| ≤ 6 * ε := by
  obtain ⟨hx1, hx2⟩ := hx
  have hu : (0 : ℝ) < 1 - x ^ 2 := by nlinarith
  have hcmp := abs_one_sub_sq_sub_le ⟨hx1.le, hx2.le⟩ hε hc hsum
  rw [abs_le] at hcmp
  -- `v` sits between `(1 - 3ε)u` and `(1 + 3ε)u`, so in particular `v ≥ u/2 > 0`.
  have hvlo : (1 - x ^ 2) / 2 ≤ 1 - c ^ 2 := by nlinarith [hcmp.1]
  have hv : (0 : ℝ) < 1 - c ^ 2 := lt_of_lt_of_le (by positivity) hvlo
  set A := Real.sqrt (1 - x ^ 2) with hA
  set B := Real.sqrt (1 - c ^ 2) with hB
  have hApos : 0 < A := Real.sqrt_pos.mpr hu
  have hBpos : 0 < B := Real.sqrt_pos.mpr hv
  have hA2 : A ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hu.le
  have hB2 : B ^ 2 = 1 - c ^ 2 := Real.sq_sqrt hv.le
  set w := A / B with hw
  have hwpos : 0 < w := div_pos hApos hBpos
  have hw2 : w ^ 2 = (1 - x ^ 2) / (1 - c ^ 2) := by
    rw [hw, div_pow, hA2, hB2]
  -- `|w² - 1| ≤ 6ε`, from `|u - v| ≤ 3εu` and `v ≥ u/2`.
  have hsq : |w ^ 2 - 1| ≤ 6 * ε := by
    have hkey : w ^ 2 - 1 = ((1 - x ^ 2) - (1 - c ^ 2)) / (1 - c ^ 2) := by
      rw [hw2]; field_simp
    have hnum : |(1 - x ^ 2) - (1 - c ^ 2)| ≤ 3 * ε * (1 - x ^ 2) := by
      rw [abs_sub_comm]
      exact abs_one_sub_sq_sub_le ⟨hx1.le, hx2.le⟩ hε hc hsum
    rw [hkey, abs_div, abs_of_pos hv, div_le_iff₀ hv]
    nlinarith [hnum, hvlo, hε]
  -- `|w - 1| ≤ |w² - 1|` because `w + 1 ≥ 1`.
  have hfactor : |w ^ 2 - 1| = |w - 1| * (w + 1) := by
    rw [show w ^ 2 - 1 = (w - 1) * (w + 1) by ring, abs_mul,
      abs_of_pos (by linarith : (0 : ℝ) < w + 1)]
  nlinarith [abs_nonneg (w - 1), hfactor, hsq]

/-! ### The density estimate -/

/-- The density of `cor:phase-density` at rank one, written out: with
`θ(x) = \arccos 𝔠(x)`, the limiting measure has density `-θ'/π = 𝔠'/(π√(1-𝔠²))` on
`(-1,1)`. -/
noncomputable def density (c' c : ℝ) : ℝ := c' / (π * Real.sqrt (1 - c ^ 2))

/-- The arcsine density `1/(π√(1-x²))` of `eq:arcsine`. -/
noncomputable def arcsineDensity (x : ℝ) : ℝ := 1 / (π * Real.sqrt (1 - x ^ 2))

/-- **`cor:mobius-density`, `eq:mobius-density-estimate`.**  Measured against the arcsine
density, the band density is `1 + O(ε)` uniformly on `(-1,1)`, with the explicit constant
`8`:

    (d𝜇/dx) · π√(1-x²) = 1 + O(ε) .

The two inputs are `eq:mobius-cos` in the form `|𝔠(x) - x| ≤ ε(1-|x|)` and the derivative
bound `|𝔠'(x) - 1| ≤ ε`, both proved in `QuadraticPacket` with `ε = O(E^{1/2})`; the bound
`|𝔠 + x| ≤ 3` follows from either and `|x| ≤ 1`.  Uniformity is the absence of any
`x`-dependence in the constant, not a limit. -/
theorem abs_density_mul_arcsine_inv_sub_one_le {c c' x ε : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1)
    (hε : 0 ≤ ε) (hsmall : 3 * ε ≤ 1 / 2) (hc : |c - x| ≤ ε * (1 - |x|))
    (hsum : |c + x| ≤ 3) (hd : |c' - 1| ≤ ε) :
    |density c' c * (π * Real.sqrt (1 - x ^ 2)) - 1| ≤ 8 * ε := by
  obtain ⟨hx1, hx2⟩ := hx
  have hu : (0 : ℝ) < 1 - x ^ 2 := by nlinarith
  have hcmp := abs_one_sub_sq_sub_le ⟨hx1.le, hx2.le⟩ hε hc hsum
  rw [abs_le] at hcmp
  have hvlo : (1 - x ^ 2) / 2 ≤ 1 - c ^ 2 := by nlinarith [hcmp.1]
  have hv : (0 : ℝ) < 1 - c ^ 2 := lt_of_lt_of_le (by positivity) hvlo
  have hBpos : 0 < Real.sqrt (1 - c ^ 2) := Real.sqrt_pos.mpr hv
  have hpi : (0 : ℝ) < π := Real.pi_pos
  -- The `π`s cancel: the quantity is `c' · √(1-x²)/√(1-𝔠²)`.
  have hrw : density c' c * (π * Real.sqrt (1 - x ^ 2))
      = c' * (Real.sqrt (1 - x ^ 2) / Real.sqrt (1 - c ^ 2)) := by
    rw [density]
    field_simp
  set w := Real.sqrt (1 - x ^ 2) / Real.sqrt (1 - c ^ 2) with hw
  have hwbound := abs_sqrt_ratio_sub_one_le ⟨hx1, hx2⟩ hε hsmall hc hsum
  have hwpos : 0 < w := div_pos (Real.sqrt_pos.mpr hu) hBpos
  -- `w ≤ 2` from `|w - 1| ≤ 6ε ≤ 1`.
  have hwle : w ≤ 2 := by
    rw [abs_le] at hwbound
    linarith [hwbound.2]
  rw [hrw]
  have hsplit : c' * w - 1 = (c' - 1) * w + (w - 1) := by ring
  calc |c' * w - 1| = |(c' - 1) * w + (w - 1)| := by rw [hsplit]
    _ ≤ |(c' - 1) * w| + |w - 1| := abs_add_le _ _
    _ = |c' - 1| * w + |w - 1| := by rw [abs_mul, abs_of_pos hwpos]
    _ ≤ ε * 2 + 6 * ε := by
        exact add_le_add (mul_le_mul hd hwle hwpos.le hε) hwbound
    _ = 8 * ε := by ring

/-- **`cor:mobius-density`, the difference form.**  The band density differs from the
arcsine density by `8ε` times the arcsine density, hence by `O(ε)` uniformly on every
compact subset of `(-1,1)`, which is the corollary's closing sentence. -/
theorem abs_density_sub_arcsine_le {c c' x ε : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1)
    (hε : 0 ≤ ε) (hsmall : 3 * ε ≤ 1 / 2) (hc : |c - x| ≤ ε * (1 - |x|))
    (hsum : |c + x| ≤ 3) (hd : |c' - 1| ≤ ε) :
    |density c' c - arcsineDensity x| ≤ 8 * ε * arcsineDensity x := by
  obtain ⟨hx1, hx2⟩ := hx
  have hu : (0 : ℝ) < 1 - x ^ 2 := by nlinarith
  have hApos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr hu
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have hden : (0 : ℝ) < π * Real.sqrt (1 - x ^ 2) := by positivity
  have hmain := abs_density_mul_arcsine_inv_sub_one_le ⟨hx1, hx2⟩ hε hsmall hc hsum hd
  have harc : arcsineDensity x = (π * Real.sqrt (1 - x ^ 2))⁻¹ := by
    rw [arcsineDensity, one_div]
  have hrw : density c' c - arcsineDensity x
      = (density c' c * (π * Real.sqrt (1 - x ^ 2)) - 1) * arcsineDensity x := by
    rw [harc]
    field_simp
  rw [hrw, abs_mul, harc, abs_of_pos (by positivity : (0 : ℝ) < (π * Real.sqrt (1 - x ^ 2))⁻¹)]
  exact mul_le_mul_of_nonneg_right hmain (by positivity)

end NewtonBoundary
