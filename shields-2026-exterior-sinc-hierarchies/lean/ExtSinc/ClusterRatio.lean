/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.ClusterSupply

/-!
# Deciding the geometric ratio

`ClusterSupply.eventually_norm_staircaseMinor_sub_amplitude_le` produces every constant of
`eq:exterior-determinant-asymptotic` from the geometry, and returns the ratio

  `q = (s/s₀)^k (s₀/R)`

as data rather than deciding it.  The asymptotic is a decay statement exactly when `q < 1`, and
this module supplies that inequality from the two quantities the paper actually controls: the
cluster's **spread** `s/s₀` and the modulus **gap** `s₀/R`.

The characterization is an equivalence, not a sufficient condition: `q < 1` holds iff the spread
raised to the cluster size stays below the gap's reciprocal, `(s/s₀)^k < R/s₀`.  So a large cluster
needs a proportionally tighter spread, which is the exponent `k` in `eq:bulk-gap` and the reason
the paper's estimate degrades with cluster size.

Confinement is what makes the condition checkable.  A cluster known to lie in an annulus
`σ ≤ ‖a_i‖ ≤ τ` has spread at most `τ/σ`, and because `ClusterSupply` attains both extremes at a
node, the outside bound transfers to `s₀` and `s`.  A cluster degenerate to a single circle of
radius `m < R` can always be confined tightly enough: `exists_confining_radii` produces the annulus
explicitly as `m/c ≤ ‖a_i‖ ≤ mc` with `c^{2k+1} < R/m`, so no limiting argument is needed.

## Main results

* `ratio_lt_one_iff` — `q < 1` iff `(s/s₀)^k < R/s₀`.
* `ratio_lt_one_of_confined` — an annulus confining the cluster decides `q`, by monotonicity.
* `exists_confining_radii` — a cluster on one circle of radius `m < R` admits such an annulus, at
  every cluster size.
* `eventually_norm_staircaseMinor_sub_amplitude_le_geometric` — **the asymptotic as genuine
  geometric decay**, `q < 1` supplied rather than assumed.
* `eventually_norm_staircaseMinor_sub_amplitude_le_of_circle` — the same for a cluster on one
  circle, where no confinement need be exhibited.
* `eventually_norm_staircaseMinor_sub_amplitude_le_of_conjPair` — **the boundary pair decays**,
  since `RankPlacement` puts a nonreal solution and its conjugate at one modulus.

Sorry-free.
-/

open scoped Real
open Complex Filter Metric Set Topology

namespace ExtSinc

variable {k : ℕ} {ρ R : ℝ} {p : ℂ} {H G : ℂ → ℂ} {a : ℕ → ℂ}

/-! ### The ratio, in closed form -/

/-- **`q < 1` is exactly a spread bound.**  The gap `s₀/R` enters only through its reciprocal, so
the whole content of the paper's `q < 1` is that the spread raised to the cluster size stays below
`R/s₀`. -/
theorem ratio_lt_one_iff {s₀ s R : ℝ} {k : ℕ} (hs₀ : 0 < s₀) (hR : 0 < R) :
    (s / s₀) ^ k * (s₀ / R) < 1 ↔ (s / s₀) ^ k < R / s₀ := by
  rw [lt_div_iff₀ hs₀,
    show (s / s₀) ^ k * (s₀ / R) = (s / s₀) ^ k * s₀ / R from by ring, div_lt_one hR]

/-- **An annulus confining the cluster decides the ratio.**  The spread is at most `τ/σ` and the
gap at most `τ/R`, so a ratio below `1` for the annulus is one for the cluster. -/
theorem ratio_lt_one_of_confined {σ τ R s₀ s : ℝ} {k : ℕ} (hσ : 0 < σ) (hR : 0 < R)
    (hσs₀ : σ ≤ s₀) (hs₀s : s₀ ≤ s) (hsτ : s ≤ τ)
    (hconf : (τ / σ) ^ k * (τ / R) < 1) :
    (s / s₀) ^ k * (s₀ / R) < 1 := by
  have hs₀0 : 0 < s₀ := lt_of_lt_of_le hσ hσs₀
  have hs0 : (0 : ℝ) ≤ s := le_trans hs₀0.le hs₀s
  have hτ0 : (0 : ℝ) ≤ τ := le_trans hs0 hsτ
  have hspread : s / s₀ ≤ τ / σ := by gcongr
  have h1 : (s / s₀) ^ k ≤ (τ / σ) ^ k :=
    pow_le_pow_left₀ (div_nonneg hs0 hs₀0.le) hspread k
  have h2 : s₀ / R ≤ τ / R := by gcongr; exact le_trans hs₀s hsτ
  calc (s / s₀) ^ k * (s₀ / R)
      ≤ (τ / σ) ^ k * (s₀ / R) := mul_le_mul_of_nonneg_right h1 (div_nonneg hs₀0.le hR.le)
    _ ≤ (τ / σ) ^ k * (τ / R) := mul_le_mul_of_nonneg_left h2 (pow_nonneg (div_nonneg hτ0 hσ.le) k)
    _ < 1 := hconf

/-! ### A tight annulus exists around any circle inside the gap -/

/-- A power can be brought below any bound above `1` by taking the base close enough to `1` from
above. -/
theorem exists_one_lt_pow_lt {n : ℕ} {y : ℝ} (hy : 1 < y) : ∃ c : ℝ, 1 < c ∧ c ^ n < y := by
  have h : Tendsto (fun c : ℝ => c ^ n) (𝓝[>] (1 : ℝ)) (𝓝 1) := by
    have h0 : Tendsto (fun c : ℝ => c ^ n) (𝓝[>] (1 : ℝ)) (𝓝 ((1 : ℝ) ^ n)) :=
      ((continuous_pow n).continuousAt).continuousWithinAt
    simpa using h0
  obtain ⟨c, hlt, hmem⟩ := ((h.eventually_lt_const hy).and self_mem_nhdsWithin).exists
  exact ⟨c, hmem, hlt⟩

/-- **A cluster on one circle can always be confined tightly enough.**  For a circle of radius
`m` strictly inside the gap radius `R`, and at every cluster size `k`, there is an annulus
`m/c ≤ ‖·‖ ≤ mc` around it whose own ratio is below `1`.  The base `c` is chosen from
`c^{2k+1} < R/m`, so the construction is explicit and holds at every `k` — the exponent is what
forces `c` toward `1` as the cluster grows. -/
theorem exists_confining_radii {m R : ℝ} (hm : 0 < m) (hmR : m < R) (k : ℕ) :
    ∃ σ τ : ℝ, 0 < σ ∧ σ < m ∧ m < τ ∧ τ ≤ R ∧ (τ / σ) ^ k * (τ / R) < 1 := by
  have hR : 0 < R := lt_trans hm hmR
  obtain ⟨c, hc1, hcy⟩ := exists_one_lt_pow_lt (n := 2 * k + 1) ((one_lt_div hm).mpr hmR)
  have hc0 : 0 < c := lt_trans zero_lt_one hc1
  have hcm : c ^ (2 * k + 1) * m < R := (lt_div_iff₀ hm).mp hcy
  have hcle : c ≤ c ^ (2 * k + 1) := le_self_pow₀ hc1.le (by omega)
  have hτR : m * c ≤ R := by
    have h1 : m * c ≤ m * c ^ (2 * k + 1) := mul_le_mul_of_nonneg_left hcle hm.le
    have h2 : m * c ^ (2 * k + 1) < R := by rw [mul_comm]; exact hcm
    linarith
  have hrat : m * c / (m / c) = c ^ 2 := by field_simp
  refine ⟨m / c, m * c, by positivity, div_lt_self hm hc1, lt_mul_of_one_lt_right hm hc1, hτR, ?_⟩
  rw [hrat, ← pow_mul,
    show c ^ (2 * k) * (m * c / R) = c ^ (2 * k + 1) * m / R from by ring, div_lt_one hR]
  exact hcm

/-! ### The asymptotic as geometric decay -/

/-- **Paper §6 `eq:exterior-determinant-asymptotic` as a decay statement.**  Identical to
`ClusterSupply.eventually_norm_staircaseMinor_sub_amplitude_le` except that the ratio is no longer
returned as data: a confining annulus whose own ratio is below `1` forces `q < 1`, so the bound
genuinely decays. -/
theorem eventually_norm_staircaseMinor_sub_amplitude_le_geometric
    (hk : 0 < k) (hρ : 0 < ρ) (hρR : ρ ≤ R)
    {d : ℕ → ℂ} (hp : p ≠ 0) (hH : Differentiable ℂ H)
    (hHcoeff : ∀ j, taylorCoeff H j = PowerSeries.coeff j (hSeries d))
    (hfac : FactoredOn (fun t => H t - p⁻¹) 0 R k a G)
    (hinner : ∀ t : ℂ, ‖t‖ ≤ ρ → H t ≠ p⁻¹)
    (hinj : Function.Injective fun i : Fin k => a i)
    {σ τ : ℝ} (hσ : 0 < σ) (hconfined : ∀ i : Fin k, σ ≤ ‖a i‖ ∧ ‖a i‖ ≤ τ)
    (hconf : (τ / σ) ^ k * (τ / R) < 1) :
    ∃ q K : ℝ, 0 ≤ q ∧ q < 1 ∧ 0 ≤ K ∧
      ∀ᶠ n in atTop,
        ‖staircaseMinor p d k n
            - exteriorAmplitude p (fun i : Fin k => a i) (fun i : Fin k => -deriv H (a i))
                * (∏ i : Fin k, a i) ^ (-(n : ℤ))‖
          ≤ K * q ^ n * ‖(∏ i : Fin k, a i) ^ (-(n : ℤ))‖ := by
  obtain ⟨s₀, s, K, hs₀, hs₀s, hsR, hK, ⟨i₀, hi₀⟩, ⟨i₁, hi₁⟩, hbound⟩ :=
    eventually_norm_staircaseMinor_sub_amplitude_le hk hρ hρR hp hH hHcoeff hfac hinner hinj
  have hR : 0 < R := lt_of_lt_of_le hρ hρR
  have hq : (0 : ℝ) ≤ (s / s₀) ^ k * (s₀ / R) :=
    mul_nonneg (pow_nonneg (div_nonneg (le_trans hs₀.le hs₀s) hs₀.le) k)
      (div_nonneg hs₀.le hR.le)
  refine ⟨(s / s₀) ^ k * (s₀ / R), K, hq, ?_, hK, hbound⟩
  refine ratio_lt_one_of_confined hσ hR ?_ hs₀s ?_ hconf
  · rw [hi₀]; exact (hconfined i₀).1
  · rw [hi₁]; exact (hconfined i₁).2

/-- **The asymptotic decays for a cluster on one circle.**  Here no annulus need be exhibited:
`exists_confining_radii` produces one at the cluster's own size, so the modulus gap `m < R` alone
gives the decay. -/
theorem eventually_norm_staircaseMinor_sub_amplitude_le_of_circle
    (hk : 0 < k) (hρ : 0 < ρ) (hρR : ρ ≤ R)
    {d : ℕ → ℂ} (hp : p ≠ 0) (hH : Differentiable ℂ H)
    (hHcoeff : ∀ j, taylorCoeff H j = PowerSeries.coeff j (hSeries d))
    (hfac : FactoredOn (fun t => H t - p⁻¹) 0 R k a G)
    (hinner : ∀ t : ℂ, ‖t‖ ≤ ρ → H t ≠ p⁻¹)
    (hinj : Function.Injective fun i : Fin k => a i)
    {m : ℝ} (hm : 0 < m) (hmR : m < R) (hcircle : ∀ i : Fin k, ‖a i‖ = m) :
    ∃ q K : ℝ, 0 ≤ q ∧ q < 1 ∧ 0 ≤ K ∧
      ∀ᶠ n in atTop,
        ‖staircaseMinor p d k n
            - exteriorAmplitude p (fun i : Fin k => a i) (fun i : Fin k => -deriv H (a i))
                * (∏ i : Fin k, a i) ^ (-(n : ℤ))‖
          ≤ K * q ^ n * ‖(∏ i : Fin k, a i) ^ (-(n : ℤ))‖ := by
  obtain ⟨σ, τ, hσ, hσm, hmτ, -, hconf⟩ := exists_confining_radii hm hmR k
  refine eventually_norm_staircaseMinor_sub_amplitude_le_geometric hk hρ hρR hp hH hHcoeff hfac
    hinner hinj hσ (fun i => ?_) hconf
  rw [hcircle i]
  exact ⟨hσm.le, hmτ.le⟩

/-- **A cluster whose nodes share a modulus decays**, with the circle's radius read off the
cluster rather than supplied: the zero-free inner disk puts it above `ρ > 0` and the zero count
puts it below `R`. -/
theorem eventually_norm_staircaseMinor_sub_amplitude_le_of_equal_moduli
    (hk : 0 < k) (hρ : 0 < ρ) (hρR : ρ ≤ R)
    {d : ℕ → ℂ} (hp : p ≠ 0) (hH : Differentiable ℂ H)
    (hHcoeff : ∀ j, taylorCoeff H j = PowerSeries.coeff j (hSeries d))
    (hfac : FactoredOn (fun t => H t - p⁻¹) 0 R k a G)
    (hinner : ∀ t : ℂ, ‖t‖ ≤ ρ → H t ≠ p⁻¹)
    (hinj : Function.Injective fun i : Fin k => a i)
    (hsame : ∀ i j : Fin k, ‖a i‖ = ‖a j‖) :
    ∃ q K : ℝ, 0 ≤ q ∧ q < 1 ∧ 0 ≤ K ∧
      ∀ᶠ n in atTop,
        ‖staircaseMinor p d k n
            - exteriorAmplitude p (fun i : Fin k => a i) (fun i : Fin k => -deriv H (a i))
                * (∏ i : Fin k, a i) ^ (-(n : ℤ))‖
          ≤ K * q ^ n * ‖(∏ i : Fin k, a i) ^ (-(n : ℤ))‖ := by
  have hann := hfac.cluster_mem_annulus hinner (⟨0, hk⟩ : Fin k)
  exact eventually_norm_staircaseMinor_sub_amplitude_le_of_circle hk hρ hρR hp hH hHcoeff hfac
    hinner hinj (lt_trans hρ hann.1) hann.2 fun i => hsame i ⟨0, hk⟩

/-- **The boundary pair's asymptotic decays.**  `RankPlacement` puts a nonreal solution and its
conjugate at one modulus, so a rank-two cluster made of such a pair is on a circle and the previous
result applies with no confinement to exhibit. -/
theorem eventually_norm_staircaseMinor_sub_amplitude_le_of_conjPair
    (hρ : 0 < ρ) (hρR : ρ ≤ R)
    {d : ℕ → ℂ} (hp : p ≠ 0) (hH : Differentiable ℂ H)
    (hHcoeff : ∀ j, taylorCoeff H j = PowerSeries.coeff j (hSeries d))
    (hfac : FactoredOn (fun t => H t - p⁻¹) 0 R 2 a G)
    (hinner : ∀ t : ℂ, ‖t‖ ≤ ρ → H t ≠ p⁻¹)
    (hinj : Function.Injective fun i : Fin 2 => a i)
    (hconj : a 1 = (starRingEnd ℂ) (a 0)) :
    ∃ q K : ℝ, 0 ≤ q ∧ q < 1 ∧ 0 ≤ K ∧
      ∀ᶠ n in atTop,
        ‖staircaseMinor p d 2 n
            - exteriorAmplitude p (fun i : Fin 2 => a i) (fun i : Fin 2 => -deriv H (a i))
                * (∏ i : Fin 2, a i) ^ (-(n : ℤ))‖
          ≤ K * q ^ n * ‖(∏ i : Fin 2, a i) ^ (-(n : ℤ))‖ := by
  refine eventually_norm_staircaseMinor_sub_amplitude_le_of_equal_moduli (by norm_num) hρ hρR hp hH
    hHcoeff hfac hinner hinj fun i j => ?_
  have h : ∀ l : Fin 2, ‖a (l : ℕ)‖ = ‖a 0‖ := by
    intro l
    fin_cases l
    · rfl
    · change ‖a 1‖ = ‖a 0‖
      rw [hconj, RCLike.norm_conj]
  rw [h i, h j]

/-! ### Axiom footprint -/

/--
info: 'ExtSinc.ratio_lt_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ratio_lt_one_iff

/--
info: 'ExtSinc.ratio_lt_one_of_confined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ratio_lt_one_of_confined

/--
info: 'ExtSinc.exists_confining_radii' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exists_confining_radii

/--
info: 'ExtSinc.eventually_norm_staircaseMinor_sub_amplitude_le_geometric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eventually_norm_staircaseMinor_sub_amplitude_le_geometric

/--
info: 'ExtSinc.eventually_norm_staircaseMinor_sub_amplitude_le_of_circle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eventually_norm_staircaseMinor_sub_amplitude_le_of_circle

/--
info: 'ExtSinc.eventually_norm_staircaseMinor_sub_amplitude_le_of_equal_moduli' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eventually_norm_staircaseMinor_sub_amplitude_le_of_equal_moduli

/--
info: 'ExtSinc.eventually_norm_staircaseMinor_sub_amplitude_le_of_conjPair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eventually_norm_staircaseMinor_sub_amplitude_le_of_conjPair

end ExtSinc
