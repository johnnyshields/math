/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.ClusterAsymptotic

/-!
# Supplying the asymptotic's constants from the geometry

`ClusterAsymptotic.norm_staircaseMinor_sub_amplitude_le` proves
`eq:exterior-determinant-asymptotic` on `D_{n,k}(p)` over five constants: the cluster's extreme
moduli `s₀ ≤ ‖a_i‖ ≤ s`, a bound `M` for the resolvent on the outer circle, a bound `B` for the
residue mass, and the slot-ratio constant `Cg`.  None of the five is an assumption about the
paper; each is produced here from the zero count and the modulus gap already in hand.

* `s₀` and `s` are the min and max of `‖a_i‖` over a nonempty finite index — positive because the
  gap keeps the cluster off the origin, and below `R` because the zero count keeps it inside.
* `M` exists because the resolvent is continuous on the outer circle, which is compact: it has no
  pole there, the cluster being strictly inside.
* `B` is the residue mass itself, raised to at least `1` so the slot-ratio identity applies.
* `Cg` is `ClusterResidue.outerSlotBound_eq_geom`'s own constant, and the smallness
  `Cg(s₀/R)^{n+k} ≤ 1` holds for all large `n` because `s₀ < R`.

So `eventually_norm_staircaseMinor_sub_amplitude_le` states the asymptotic over the zero count,
the gap and distinctness alone — the same three hypotheses
`PencilCoefficients.det_staircase_cluster_pencil` takes.  What it does not decide is whether the
ratio `q = (s/s₀)^k(s₀/R)` is below `1`; that is the modulus gap dominating the cluster's spread,
and it is returned as data for the caller to check.

## Main results

* `exists_cluster_moduli` — the extreme moduli, with `0 < s₀ ≤ s < R`, each attained at a node.
* `exists_resolvent_bound` — the resolvent is bounded on the outer circle.
* `eventually_norm_staircaseMinor_sub_amplitude_le` — **the asymptotic, over the geometry alone**.

Sorry-free.
-/

open scoped Real
open Complex Filter Metric Set Topology

namespace ExtSinc

variable {k : ℕ} {ρ R : ℝ} {p : ℂ} {H G : ℂ → ℂ} {a : ℕ → ℂ}

/-! ### The extreme moduli -/

/-- **The cluster's extreme moduli.**  Positive because the gap keeps it off the origin, below `R`
because the zero count keeps it inside.

Both extremes are **attained** at a node, which is what lets an outside confinement `σ ≤ ‖a i‖ ≤ τ`
be read back as `σ ≤ s₀` and `s ≤ τ`: a bound holding at every node holds at the two that realize
the extremes. -/
theorem exists_cluster_moduli (hk : 0 < k) (hρ : 0 < ρ)
    (hfac : FactoredOn (fun t => H t - p⁻¹) 0 R k a G)
    (hinner : ∀ t : ℂ, ‖t‖ ≤ ρ → H t ≠ p⁻¹) :
    ∃ s₀ s : ℝ, 0 < s₀ ∧ (∀ i : Fin k, s₀ ≤ ‖a i‖) ∧ (∀ i : Fin k, ‖a i‖ ≤ s) ∧ s < R ∧
      (∃ i : Fin k, s₀ = ‖a i‖) ∧ (∃ i : Fin k, s = ‖a i‖) := by
  haveI : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := Finset.univ_nonempty
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' hne fun i : Fin k => ‖a i‖
  obtain ⟨i₁, -, hi₁⟩ := Finset.exists_mem_eq_sup' hne fun i : Fin k => ‖a i‖
  refine ⟨Finset.univ.inf' hne fun i : Fin k => ‖a i‖,
    Finset.univ.sup' hne fun i : Fin k => ‖a i‖, ?_,
    fun i => Finset.inf'_le (fun i : Fin k => ‖a i‖) (Finset.mem_univ i),
    fun i => Finset.le_sup' (fun i : Fin k => ‖a i‖) (Finset.mem_univ i), ?_,
    ⟨i₀, hi₀⟩, ⟨i₁, hi₁⟩⟩
  · rw [hi₀]
    exact lt_trans hρ (hfac.cluster_mem_annulus hinner i₀).1
  · rw [hi₁]
    exact (hfac.cluster_mem_annulus hinner i₁).2

/-! ### The resolvent on the outer circle -/

/-- **The resolvent is bounded on the outer circle.**  The cluster is strictly inside, so the
denominator has no zero there; the circle is compact and the function continuous, so the bound
exists. -/
theorem exists_resolvent_bound (hR : 0 < R) (hp : p ≠ 0) (hH : Differentiable ℂ H)
    (hfac : FactoredOn (fun t => H t - p⁻¹) 0 R k a G) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖(1 - p * H z)⁻¹‖ ≤ M := by
  have hnesph : (Metric.sphere (0 : ℂ) R).Nonempty := by
    refine ⟨(R : ℂ), ?_⟩
    simp [abs_of_pos hR]
  have hden : ∀ z ∈ Metric.sphere (0 : ℂ) R, 1 - p * H z ≠ 0 := by
    intro z hz
    have hzn : ‖z‖ = R := by simpa [Complex.dist_eq] using hz
    refine hfac.pencil_ne_zero hp (Metric.sphere_subset_closedBall hz) ?_
    rintro ⟨i, rfl⟩
    have hlt : ‖a (i : ℕ)‖ < R := by
      simpa [Complex.dist_eq] using hfac.mem_ball (i : ℕ) i.isLt
    exact absurd hzn (ne_of_lt hlt)
  have hcont : ContinuousOn (fun z => ‖(1 - p * H z)⁻¹‖) (Metric.sphere (0 : ℂ) R) :=
    ((continuousOn_const.sub (continuousOn_const.mul hH.continuous.continuousOn)).inv₀
      hden).norm
  obtain ⟨z₀, hz₀, hmax⟩ := (isCompact_sphere (0 : ℂ) R).exists_isMaxOn hnesph hcont
  exact ⟨‖(1 - p * H z₀)⁻¹‖, norm_nonneg _, fun z hz => hmax hz⟩

/-! ### The asymptotic, over the geometry alone -/

/-- **Paper §6 `eq:exterior-determinant-asymptotic`, over the zero count, the gap and
distinctness.**  Every constant is produced: the extreme moduli from the cluster, the resolvent
bound from compactness of the outer circle, the residue mass from itself, and the smallness of the
slot ratio from `s₀ < R`.

What is returned as data rather than decided is the ratio `q = (s/s₀)^k(s₀/R)`.  It is below `1`
exactly when the modulus gap dominates the cluster's spread — the paper's `q < 1` — and that is a
statement about the symbol, not about this assembly.  `ClusterRatio` decides it from a confining
annulus. -/
theorem eventually_norm_staircaseMinor_sub_amplitude_le (hk : 0 < k) (hρ : 0 < ρ) (hρR : ρ ≤ R)
    {d : ℕ → ℂ} (hp : p ≠ 0) (hH : Differentiable ℂ H)
    (hHcoeff : ∀ j, taylorCoeff H j = PowerSeries.coeff j (hSeries d))
    (hfac : FactoredOn (fun t => H t - p⁻¹) 0 R k a G)
    (hinner : ∀ t : ℂ, ‖t‖ ≤ ρ → H t ≠ p⁻¹)
    (hinj : Function.Injective fun i : Fin k => a i) :
    ∃ s₀ s K : ℝ, 0 < s₀ ∧ s₀ ≤ s ∧ s < R ∧ 0 ≤ K ∧
      (∃ i : Fin k, s₀ = ‖a i‖) ∧ (∃ i : Fin k, s = ‖a i‖) ∧
      ∀ᶠ n in atTop,
        ‖staircaseMinor p d k n
            - exteriorAmplitude p (fun i : Fin k => a i) (fun i : Fin k => -deriv H (a i))
                * (∏ i : Fin k, a i) ^ (-(n : ℤ))‖
          ≤ K * ((s / s₀) ^ k * (s₀ / R)) ^ n * ‖(∏ i : Fin k, a i) ^ (-(n : ℤ))‖ := by
  haveI : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  have hR : 0 < R := lt_of_lt_of_le hρ hρR
  obtain ⟨s₀, s, hs₀, hlo, hhi, hsR, hat₀, hat₁⟩ := exists_cluster_moduli hk hρ hfac hinner
  obtain ⟨M, hM, hGM⟩ := exists_resolvent_bound hR hp hH hfac
  have hs : 0 < s := lt_of_lt_of_le hs₀ (le_trans (hlo ⟨0, hk⟩) (hhi ⟨0, hk⟩))
  have hs₀s : s₀ ≤ s := le_trans (hlo ⟨0, hk⟩) (hhi ⟨0, hk⟩)
  -- The residue mass, kept away from zero so the slot-ratio identity applies.
  set B : ℝ := max 1 (∑ i : Fin k, ‖(p * -deriv H (a i))⁻¹‖) with hBdef
  have hB : ∑ i : Fin k, ‖(p * -deriv H (a i))⁻¹‖ ≤ B := le_max_right _ _
  have hB1 : (1 : ℝ) ≤ B := le_max_left _ _
  have hB0 : B ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hB1)
  -- The slot-ratio constant.
  set Cg : ℝ := R * M * max 1 R ^ (2 * ((k : ℤ) - 1))
      / (B * max 1 s ^ (2 * ((k : ℤ) - 1))) with hCgdef
  have hMsR : (0 : ℝ) < max 1 R ^ (2 * ((k : ℤ) - 1)) :=
    zpow_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 R)) _
  have hMss : (0 : ℝ) < max 1 s ^ (2 * ((k : ℤ) - 1)) :=
    zpow_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 s)) _
  have hCg : 0 ≤ Cg := by
    rw [hCgdef]
    positivity
  refine ⟨s₀, s, (Nat.factorial k : ℝ) * (B * max 1 s ^ (2 * ((k : ℤ) - 1))) ^ k
      * ((s₀ ^ k) ^ k)⁻¹ * ((2 ^ k - 1) * Cg * (s₀ / R) ^ k),
    hs₀, hs₀s, hsR, ?_, hat₀, hat₁, ?_⟩
  · have h2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have : (0 : ℝ) ≤ 2 ^ k - 1 := by linarith
    have hB0' : (0 : ℝ) ≤ B := le_trans zero_le_one hB1
    positivity
  -- The smallness of the slot ratio holds eventually.
  have hratio : (0 : ℝ) ≤ s₀ / R := by positivity
  have hratio1 : s₀ / R < 1 := by
    rw [div_lt_one hR]
    exact lt_of_le_of_lt (le_trans (hlo ⟨0, hk⟩) (hhi ⟨0, hk⟩)) hsR
  have hsmall : ∀ᶠ n : ℕ in atTop, Cg * (s₀ / R) ^ (n + k) ≤ 1 := by
    have htend : Tendsto (fun n : ℕ => Cg * (s₀ / R) ^ (n + k)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (s₀ / R) ^ (n + k)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one hratio hratio1).comp
            (tendsto_add_atTop_nat k)
      simpa using h1.const_mul Cg
    exact (Filter.Tendsto.eventually_lt_const (by norm_num : (0 : ℝ) < 1) htend).mono
      fun n hn => hn.le
  filter_upwards [hsmall] with n hn
  refine norm_staircaseMinor_sub_amplitude_le hρ hρR hp hH hHcoeff hfac hinner hinj
    hs₀ hs hlo hhi hM hGM hB hCg n ?_ hn
  rw [hCgdef]
  exact outerSlotBound_eq_geom hR hs₀ hB0 n

/-! ### Axiom footprint -/

/--
info: 'ExtSinc.exists_cluster_moduli' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exists_cluster_moduli

/--
info: 'ExtSinc.exists_resolvent_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exists_resolvent_bound

/--
info: 'ExtSinc.eventually_norm_staircaseMinor_sub_amplitude_le' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms eventually_norm_staircaseMinor_sub_amplitude_le

end ExtSinc
