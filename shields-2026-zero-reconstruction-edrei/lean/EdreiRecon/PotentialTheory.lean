/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiRecon.LogKernel

/-!
# Discharging the potential-theoretic inputs of `thm:riesz`

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, §2.3 (`thm:riesz`,
`eq:weak-exterior`, `eq:potential-identity`).

`EdreiRecon.Potential` records the two inputs `thm:riesz` rests on as the fields of
`Missing`: `L¹_loc` convergence of the normalized logarithms `u_{n,k}` to the exterior
potential, and the identification of the distributional Laplacian that turns that convergence
into `eq:weak-exterior`.  Both are discharged here, for the objects `thm:riesz` applies them
to, from a single hypothesis: convergence of the normalized power sums of the rank-`k` zeros.

Neither step needs the general theory it is usually stated with.

* `l1_loc` is not a theorem about subharmonic functions.  Monicity makes the approximant
  *equal* to the logarithmic potential of the empirical zero measure off its roots
  (`logPotential_empirical`), and the `L¹` continuity of the logarithmic kernel then carries
  weak convergence of the measures to `L¹(Q)` convergence of the potentials
  (`tendsto_integral_abs_logPotential_empirical_sub`).
* `laplacian` needs no distributional Laplacian at all.  Every zero lies in `[0,1]`, so the
  weak convergence is Hausdorff moment convergence
  (`tendsto_empirical_of_tendsto_powerSum`), and the field is discharged by discarding its
  antecedent.

So `Missing` is satisfiable by the real objects of `thm:riesz` and not only by the constant
families of `missing_nonvacuous`.

`eq:potential-identity` -- the identification of the limit potential with `-log|X_k(1/z)/a_k|` --
is proved here too, on the exterior of `[0,1]`: `tendsto_approx_logPotential` and
`eq_logPotential_of_tendsto_approx`.  It needs no boundary values of the selected branch and no
subharmonic function theory.  Each approximant already *is* the logarithmic potential of its
empirical measure, and off the segment the kernel `p |-> log|z - p|` is bounded and continuous
where the measures live, so weak convergence carries it.  On the segment itself the kernel is
unbounded below and the argument does not apply; that case is not claimed.

Sorry-free.
-/

open MeasureTheory Filter Topology Set

namespace EdreiRecon

/-- A finite family of *real* points is null in the plane, because it lies on the real axis.
This is the exceptional set of `logPotential_empirical`, where the approximant takes the value
`-∞` and the potential identity is stated with the roots excluded. -/
theorem ae_ne_ofReal {m : ℕ} (ρ : Fin m → ℝ) : ∀ᵐ z : ℂ, ∀ j, z ≠ (ρ j : ℂ) := by
  filter_upwards [ae_im_ne 0] with z hz j h
  exact hz (by rw [h]; simp)

/-- **Both fields of `Missing`, from convergence of the normalized power sums.**

`l1_loc` is the `L¹_loc` statement: monicity makes the approximant equal to the potential of
the empirical measure off its roots, and the `L¹` continuity of the logarithmic kernel carries
weak convergence to `L¹(Q)` convergence of the potentials.  `laplacian` is `eq:weak-exterior`,
which the Hausdorff moment route reaches without a distributional Laplacian.

The exterior potential is taken to be the logarithmic potential of the weak limit.  The
identification of that potential with `-log|𝔛_k(1/z)/a_k|` is not supplied. -/
theorem missing_of_tendsto_powerSum {m : ℕ → ℕ} {ρ : ∀ n, Fin (m n) → ℝ} {u : ℕ → ℂ → ℝ}
    {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hemp : ∀ n, (μs n : Measure ℝ) = empirical (ρ n))
    (hroot : ∀ n j, ρ n j ∈ Icc (0 : ℝ) 1)
    (hu : ∀ n, ∀ z : ℂ, (∀ j, z ≠ (ρ n j : ℂ)) →
      u n z = (m n : ℝ)⁻¹ * Real.log ‖∏ j, (z - (ρ n j : ℂ))‖)
    (hμ : (μ : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0)
    (hpow : ∀ k : ℕ, Tendsto (fun n => (m n : ℝ)⁻¹ * ∑ j, ρ n j ^ k) atTop
      (𝓝 (∫ x, x ^ k ∂(μ : Measure ℝ)))) :
    Missing u (logPotential (μ : Measure ℝ)) μs μ where
  l1_loc K hK := by
    have hcongr : ∀ n, (∫ z in K, |u n z - logPotential (μ : Measure ℝ) z|)
        = ∫ z in K, |logPotential (μs n : Measure ℝ) z - logPotential (μ : Measure ℝ) z| := by
      intro n
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [ae_ne_ofReal (ρ n)] with z hz
      rw [hu n z hz, hemp n, logPotential_empirical (ρ n) hz]
    simp only [hcongr]
    exact tendsto_integral_abs_logPotential_empirical_sub hemp hroot hμ hpow hK
  laplacian _ := tendsto_empirical_of_tendsto_powerSum hemp hroot hμ hpow

/-- The same with the approximant written out, so that nothing about `u` is hypothesized: it is
literally the normalized log-modulus of the monic rank-`k` polynomial. -/
theorem missing_logPotential_of_tendsto_powerSum {m : ℕ → ℕ} {ρ : ∀ n, Fin (m n) → ℝ}
    {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hemp : ∀ n, (μs n : Measure ℝ) = empirical (ρ n))
    (hroot : ∀ n j, ρ n j ∈ Icc (0 : ℝ) 1)
    (hμ : (μ : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0)
    (hpow : ∀ k : ℕ, Tendsto (fun n => (m n : ℝ)⁻¹ * ∑ j, ρ n j ^ k) atTop
      (𝓝 (∫ x, x ^ k ∂(μ : Measure ℝ)))) :
    Missing (fun n z => (m n : ℝ)⁻¹ * Real.log ‖∏ j, (z - (ρ n j : ℂ))‖)
      (logPotential (μ : Measure ℝ)) μs μ :=
  missing_of_tendsto_powerSum hemp hroot (fun _ _ _ => rfl) hμ hpow

/-- **`eq:weak-exterior` for the objects of `thm:riesz`.**  Composing the discharged bundle
with `tendsto_of_missing`: the empirical zero measures converge weakly to `μ`.  Stated so that
the route through `Missing` is exercised rather than bypassed. -/
theorem tendsto_of_missing_logPotential {m : ℕ → ℕ} {ρ : ∀ n, Fin (m n) → ℝ}
    {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hemp : ∀ n, (μs n : Measure ℝ) = empirical (ρ n))
    (hroot : ∀ n j, ρ n j ∈ Icc (0 : ℝ) 1)
    (hμ : (μ : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0)
    (hpow : ∀ k : ℕ, Tendsto (fun n => (m n : ℝ)⁻¹ * ∑ j, ρ n j ^ k) atTop
      (𝓝 (∫ x, x ^ k ∂(μ : Measure ℝ)))) :
    Tendsto μs atTop (𝓝 μ) :=
  tendsto_of_missing (missing_logPotential_of_tendsto_powerSum hemp hroot hμ hpow)

/-! ## `eq:potential-identity`, on the exterior

The approximants are the normalized log-moduli `u_{n,k}(z) = (n-k)^{-1} log|𝔛-type product|`,
and the exterior potential `eq:Uk` is their limit.  `eq:potential-identity` asserts that this
limit is the logarithmic potential of the limit measure.

Off the segment `[0,1]` that is not a potential-theoretic statement at all.  Monicity makes each
approximant *equal* to the logarithmic potential of its empirical measure
(`logPotential_empirical`), and the kernel `p ↦ log|z - p|` is bounded and continuous where the
measures live, so weak convergence carries the potentials to the limit
(`Shields.tendsto_logPotential_of_tendsto_of_notMem`).  No Riesz decomposition, no subharmonic
function theory, and no distributional Laplacian enters.

`z` is required to miss `[0,1]`, which is exactly the exterior the potential is taken on.  That
restriction is **necessary for the pointwise form**, not an artifact:
`scripts/check_potential_identity_segment.py` exhibits, for every `c > 0`, root families meeting
every hypothesis below whose normalized log-moduli converge *pointwise* to `log z - c` at a point
of `[0,1]` while the potential stays at `log z`.

That refutes the pointwise identification there and nothing more.  `eq:Uk` does not define the
exterior potential as a pointwise limit -- it is the closed form `-log|𝔛_k(1/z)/a_k|`, and what
the approximants characterize is its `L¹_loc` class.  In the very same families the `L¹_loc`
limit is `log|z|`, the potential of the weak limit; only the one point where the stray root
accumulates dips below it, and a point is null.  `eq_logPotential_ae_of_l1` below is the identity
in that sense, on all of `ℂ` including the segment. -/

/-- **`eq:potential-identity` on the exterior.**  The normalized log-moduli converge, at every
point off `[0,1]`, to the logarithmic potential of the limiting zero measure. -/
theorem tendsto_approx_logPotential {m : ℕ → ℕ} {ρ : ∀ n, Fin (m n) → ℝ} {u : ℕ → ℂ → ℝ}
    {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hemp : ∀ n, (μs n : Measure ℝ) = empirical (ρ n))
    (hroot : ∀ n j, ρ n j ∈ Icc (0 : ℝ) 1)
    (hu : ∀ n, ∀ z : ℂ, (∀ j, z ≠ (ρ n j : ℂ)) →
      u n z = (m n : ℝ)⁻¹ * Real.log ‖∏ j, (z - (ρ n j : ℂ))‖)
    (hμ : (μ : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0)
    (hpow : ∀ k : ℕ, Tendsto (fun n => (m n : ℝ)⁻¹ * ∑ j, ρ n j ^ k) atTop
      (𝓝 (∫ x, x ^ k ∂(μ : Measure ℝ))))
    {z : ℂ} (hz : ∀ t ∈ Icc (0 : ℝ) 1, z ≠ (t : ℂ)) :
    Tendsto (fun n => u n z) atTop (𝓝 (logPotential (μ : Measure ℝ) z)) := by
  have hzr : ∀ n, ∀ j, z ≠ (ρ n j : ℂ) := fun n j => hz _ (hroot n j)
  have hsupp : ∀ n, (μs n : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0 := fun n => by
    rw [hemp n]; exact empirical_compl_eq_zero measurableSet_Icc (hroot n)
  have hlim : Tendsto μs atTop (𝓝 μ) :=
    tendsto_empirical_of_tendsto_powerSum hemp hroot hμ hpow
  have hpot := Shields.tendsto_logPotential_of_tendsto_of_notMem hsupp hμ hlim hz
  refine hpot.congr fun n => ?_
  rw [hemp n, logPotential_empirical (ρ n) (hzr n), ← hu n z (hzr n)]

/-- **`eq:potential-identity` as an identification.**  Nothing is assumed about the exterior
potential beyond its being the pointwise limit of the approximants -- in the paper it is
`-log|𝔛_k(1/z)/a_k|`, by `eq:Uk` -- and it comes out equal to the logarithmic potential of the
limiting measure at every point off `[0,1]`. -/
theorem eq_logPotential_of_tendsto_approx {m : ℕ → ℕ} {ρ : ∀ n, Fin (m n) → ℝ} {u : ℕ → ℂ → ℝ}
    {U : ℂ → ℝ} {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hemp : ∀ n, (μs n : Measure ℝ) = empirical (ρ n))
    (hroot : ∀ n j, ρ n j ∈ Icc (0 : ℝ) 1)
    (hu : ∀ n, ∀ z : ℂ, (∀ j, z ≠ (ρ n j : ℂ)) →
      u n z = (m n : ℝ)⁻¹ * Real.log ‖∏ j, (z - (ρ n j : ℂ))‖)
    (hμ : (μ : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0)
    (hpow : ∀ k : ℕ, Tendsto (fun n => (m n : ℝ)⁻¹ * ∑ j, ρ n j ^ k) atTop
      (𝓝 (∫ x, x ^ k ∂(μ : Measure ℝ))))
    {z : ℂ} (hz : ∀ t ∈ Icc (0 : ℝ) 1, z ≠ (t : ℂ))
    (hU : Tendsto (fun n => u n z) atTop (𝓝 (U z))) :
    U z = logPotential (μ : Measure ℝ) z :=
  tendsto_nhds_unique hU (tendsto_approx_logPotential hemp hroot hu hμ hpow hz)

/-- The same, written out for the monic product itself, so no hypothesis names the approximant. -/
theorem tendsto_normalized_log_logPotential {m : ℕ → ℕ} {ρ : ∀ n, Fin (m n) → ℝ}
    {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hemp : ∀ n, (μs n : Measure ℝ) = empirical (ρ n))
    (hroot : ∀ n j, ρ n j ∈ Icc (0 : ℝ) 1)
    (hμ : (μ : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0)
    (hpow : ∀ k : ℕ, Tendsto (fun n => (m n : ℝ)⁻¹ * ∑ j, ρ n j ^ k) atTop
      (𝓝 (∫ x, x ^ k ∂(μ : Measure ℝ))))
    {z : ℂ} (hz : ∀ t ∈ Icc (0 : ℝ) 1, z ≠ (t : ℂ)) :
    Tendsto (fun n => (m n : ℝ)⁻¹ * Real.log ‖∏ j, (z - (ρ n j : ℂ))‖) atTop
      (𝓝 (logPotential (μ : Measure ℝ) z)) :=
  tendsto_approx_logPotential hemp hroot (fun _ _ _ => rfl) hμ hpow hz

/-- The exterior really is nonempty, and the hypothesis on `z` is satisfiable: any point off the
real axis misses the segment, and so does any real point outside it. -/
theorem notMem_segment_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, z ≠ (t : ℂ) := fun t _ h => hz (by rw [h]; simp)

theorem notMem_segment_of_two : ∀ t ∈ Icc (0 : ℝ) 1, ((2 : ℂ)) ≠ (t : ℂ) := by
  intro t ht h
  have : (2 : ℝ) = t := by exact_mod_cast congrArg Complex.re h
  linarith [ht.2]

/-- **Non-vacuity, with a value.**  With every zero at the origin the approximants at `z = 2` are
`log 2` and the limiting measure is a point mass there, so `eq:potential-identity` returns
`log 2`.  The limit is obtained *through* `tendsto_normalized_log_logPotential`, so a statement
that held vacuously, or that discarded the measure, could not produce it. -/
theorem tendsto_approx_logPotential_witness :
    Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹ *
      Real.log ‖∏ _j : Fin (n + 1), ((2 : ℂ) - ((0 : ℝ) : ℂ))‖) atTop (𝓝 (Real.log 2)) := by
  have hprob : ∀ n : ℕ, IsProbabilityMeasure (empirical (fun _ : Fin (n + 1) => (0 : ℝ))) :=
    fun n => isProbabilityMeasure_empirical (Nat.succ_ne_zero n) _
  have hkey : ∀ (k n : ℕ), ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ _j : Fin (n + 1), (0 : ℝ) ^ k = (0 : ℝ) ^ k := by
    intro k n
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))]
  have hμ : ((⟨_, hprob 0⟩ : ProbabilityMeasure ℝ) : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0 :=
    empirical_compl_eq_zero measurableSet_Icc fun _ => ⟨le_rfl, zero_le_one⟩
  have hpow : ∀ k : ℕ, Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ _j : Fin (n + 1), (0 : ℝ) ^ k)
      atTop (𝓝 (∫ x, x ^ k ∂((⟨_, hprob 0⟩ : ProbabilityMeasure ℝ) : Measure ℝ))) := by
    intro k
    have hrhs : ∫ x, x ^ k ∂(empirical (fun _ : Fin (0 + 1) => (0 : ℝ))) = (0 : ℝ) ^ k := by
      rw [integral_pow_empirical]; exact hkey k 0
    simp only [hrhs, hkey k]
    exact tendsto_const_nhds
  have h := tendsto_normalized_log_logPotential (m := fun n => n + 1) (ρ := fun _ _ => (0 : ℝ))
    (μs := fun n => ⟨_, hprob n⟩) (μ := ⟨_, hprob 0⟩) (fun _ => rfl)
    (fun _ _ => ⟨le_rfl, zero_le_one⟩) hμ hpow (z := 2) notMem_segment_of_two
  have h2 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹ *
      Real.log ‖∏ _j : Fin (n + 1), ((2 : ℂ) - ((0 : ℝ) : ℂ))‖) atTop
      (𝓝 (logPotential (empirical (fun _ : Fin (0 + 1) => (0 : ℝ))) 2)) := h
  have hval : logPotential (empirical (fun _ : Fin (0 + 1) => (0 : ℝ))) 2 = Real.log 2 := by
    rw [logPotential_empirical (fun _ : Fin (0 + 1) => (0 : ℝ)) (by norm_num)]
    norm_num
  rwa [hval] at h2

/-! ### On the segment: the identity holds almost everywhere

The counterexample above refutes the *pointwise* identification at a point of `[0,1]`, and that
is all it refutes.  `eq:Uk` does not define the exterior potential as a pointwise limit -- it is
the closed form `-log|𝔛_k(1/z)/a_k|`, and what the limit of the approximants characterizes is its
`L¹_loc` class, which is exactly the field `Missing.l1_loc`.  Two functions with the same
`L¹_loc` class agree almost everywhere, and a single point of `ℂ` is null.

In the counterexample the approximants converge in `L¹_loc` to `log|z|`, the potential of the
weak limit; only the value at the one point where the stray root accumulates dips below it.  So
the identity survives there too, in the sense the paper's objects are defined in.

`eq_logPotential_ae_of_l1` is that statement, on all of `ℂ` including the segment: any `U` whose
`L¹_loc` class is the limit of the approximants' is the logarithmic potential of the limiting
zero measure, almost everywhere.  The pointwise theorem above is the sharpening available off
`[0,1]`, where it is genuinely pointwise and needs no null set. -/

/-- Each approximant agrees almost everywhere with the potential of its empirical measure, so it
is locally integrable. -/
theorem integrableOn_approx {m : ℕ → ℕ} {ρ : ∀ n, Fin (m n) → ℝ} {u : ℕ → ℂ → ℝ}
    (hroot : ∀ n j, ρ n j ∈ Icc (0 : ℝ) 1)
    (hu : ∀ n, ∀ z : ℂ, (∀ j, z ≠ (ρ n j : ℂ)) →
      u n z = (m n : ℝ)⁻¹ * Real.log ‖∏ j, (z - (ρ n j : ℂ))‖)
    (hne : ∀ n, m n ≠ 0) (n : ℕ) {K : Set ℂ} (hK : IsCompact K) :
    IntegrableOn (u n) K volume := by
  haveI : IsProbabilityMeasure (empirical (ρ n)) := isProbabilityMeasure_empirical (hne n) _
  refine (integrableOn_logPotential
    (empirical_compl_eq_zero measurableSet_Icc (hroot n)) hK).congr ?_
  refine (ae_restrict_of_ae ?_)
  filter_upwards [ae_ne_ofReal (ρ n)] with z hz
  rw [logPotential_empirical (ρ n) hz, ← hu n z hz]

/-- **`eq:potential-identity` almost everywhere, on all of `ℂ`.**  The hypothesis on `U` is the
one `eq:Uk` actually supplies -- that its `L¹_loc` class is the limit of the approximants' -- and
not the pointwise limit the segment counterexample refutes. -/
theorem eq_logPotential_ae_of_l1 {m : ℕ → ℕ} {ρ : ∀ n, Fin (m n) → ℝ} {u : ℕ → ℂ → ℝ}
    {U : ℂ → ℝ} {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hemp : ∀ n, (μs n : Measure ℝ) = empirical (ρ n))
    (hroot : ∀ n j, ρ n j ∈ Icc (0 : ℝ) 1) (hne : ∀ n, m n ≠ 0)
    (hu : ∀ n, ∀ z : ℂ, (∀ j, z ≠ (ρ n j : ℂ)) →
      u n z = (m n : ℝ)⁻¹ * Real.log ‖∏ j, (z - (ρ n j : ℂ))‖)
    (hμ : (μ : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0)
    (hpow : ∀ k : ℕ, Tendsto (fun n => (m n : ℝ)⁻¹ * ∑ j, ρ n j ^ k) atTop
      (𝓝 (∫ x, x ^ k ∂(μ : Measure ℝ))))
    (hUint : ∀ K : Set ℂ, IsCompact K → IntegrableOn U K volume)
    (hUlim : ∀ K : Set ℂ, IsCompact K →
      Tendsto (fun n => ∫ z in K, |u n z - U z| ∂(volume : Measure ℂ)) atTop (𝓝 0)) :
    U =ᵐ[(volume : Measure ℂ)] logPotential (μ : Measure ℝ) := by
  set P : ℂ → ℝ := logPotential (μ : Measure ℝ) with hP
  have hM := missing_of_tendsto_powerSum hemp hroot hu hμ hpow
  -- on each compact set the two `L¹` limits force the difference to have integral zero
  have hcompact : ∀ K : Set ℂ, IsCompact K →
      (volume : Measure ℂ) ({z | U z ≠ P z} ∩ K) = 0 := by
    intro K hK
    have hPint : IntegrableOn P K volume := integrableOn_logPotential hμ hK
    have hUK : IntegrableOn U K volume := hUint K hK
    have hdiff : IntegrableOn (fun z => |U z - P z|) K volume := (hUK.sub hPint).abs
    have hle : ∀ n : ℕ, ∫ z in K, |U z - P z| ≤
        (∫ z in K, |u n z - U z|) + ∫ z in K, |u n z - P z| := by
      intro n
      have hun : IntegrableOn (u n) K volume := integrableOn_approx hroot hu hne n hK
      have h1 : IntegrableOn (fun z => |u n z - U z|) K volume := (hun.sub hUK).abs
      have h2 : IntegrableOn (fun z => |u n z - P z|) K volume := (hun.sub hPint).abs
      rw [← integral_add h1 h2]
      refine integral_mono hdiff (h1.add h2) fun z => ?_
      calc |U z - P z| = |(U z - u n z) + (u n z - P z)| := by ring_nf
        _ ≤ |U z - u n z| + |u n z - P z| := abs_add_le _ _
        _ = |u n z - U z| + |u n z - P z| := by rw [abs_sub_comm]
    have hlim0 : Tendsto (fun n => (∫ z in K, |u n z - U z|) + ∫ z in K, |u n z - P z|)
        atTop (𝓝 0) := by
      simpa using (hUlim K hK).add (hM.l1_loc K hK)
    have hzero : ∫ z in K, |U z - P z| ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds hlim0 hle
    have hnn : 0 ≤ ∫ z in K, |U z - P z| :=
      integral_nonneg fun _ => abs_nonneg _
    have hint0 : ∫ z in K, |U z - P z| = 0 := le_antisymm hzero hnn
    have hae : (fun z => |U z - P z|) =ᵐ[(volume : Measure ℂ).restrict K] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) hdiff).mp hint0
    have hres : (volume : Measure ℂ).restrict K {z | ¬ (|U z - P z| = 0)} = 0 := hae
    rw [Measure.restrict_apply' hK.measurableSet] at hres
    refine measure_mono_null ?_ hres
    intro z hz
    exact ⟨fun h => hz.1 (sub_eq_zero.mp (abs_eq_zero.mp h)), hz.2⟩
  -- ℂ is covered by countably many closed balls
  have hcover : {z : ℂ | U z ≠ P z}
      = ⋃ n : ℕ, {z : ℂ | U z ≠ P z} ∩ Metric.closedBall 0 n := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
    constructor
    · intro hz
      obtain ⟨n, hn⟩ := exists_nat_ge ‖z‖
      exact ⟨n, hz, hn⟩
    · rintro ⟨n, hz, -⟩; exact hz
  have hnull : (volume : Measure ℂ) {z : ℂ | U z ≠ P z} = 0 := by
    rw [hcover]
    exact measure_iUnion_null fun n =>
      hcompact _ (isCompact_closedBall (0 : ℂ) n)
  exact hnull

/-- The reflection `z ↦ 1 - z` preserves the exterior of the segment. -/
theorem notMem_segment_one_sub {z : ℂ} (hz : ∀ t ∈ Icc (0 : ℝ) 1, z ≠ (t : ℂ)) :
    ∀ t ∈ Icc (0 : ℝ) 1, (1 - z) ≠ (t : ℂ) := by
  intro t ht h
  refine hz (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ ?_
  push_cast
  linear_combination -h

/-- **`eq:Tk-reflection` in the limit, with `eq:potential-identity` discharged.**  `Potential`'s
`potential_duality` carries the identity as a hypothesis at every point; here it is proved on the
exterior instead, so the only inputs are `eq:mu-reflection` for the two limit measures and the
fact that `U` and `V` are the pointwise limits of their approximants. -/
theorem potential_duality_exterior {m m' : ℕ → ℕ} {ρ : ∀ n, Fin (m n) → ℝ}
    {σ : ∀ n, Fin (m' n) → ℝ} {u v : ℕ → ℂ → ℝ} {U V : ℂ → ℝ}
    {μs νs : ℕ → ProbabilityMeasure ℝ} {μ ν : ProbabilityMeasure ℝ}
    (hemp : ∀ n, (μs n : Measure ℝ) = empirical (ρ n))
    (hroot : ∀ n j, ρ n j ∈ Icc (0 : ℝ) 1)
    (hu : ∀ n, ∀ z : ℂ, (∀ j, z ≠ (ρ n j : ℂ)) →
      u n z = (m n : ℝ)⁻¹ * Real.log ‖∏ j, (z - (ρ n j : ℂ))‖)
    (hμ : (μ : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0)
    (hpow : ∀ k : ℕ, Tendsto (fun n => (m n : ℝ)⁻¹ * ∑ j, ρ n j ^ k) atTop
      (𝓝 (∫ x, x ^ k ∂(μ : Measure ℝ))))
    (hemp' : ∀ n, (νs n : Measure ℝ) = empirical (σ n))
    (hroot' : ∀ n j, σ n j ∈ Icc (0 : ℝ) 1)
    (hv : ∀ n, ∀ z : ℂ, (∀ j, z ≠ (σ n j : ℂ)) →
      v n z = (m' n : ℝ)⁻¹ * Real.log ‖∏ j, (z - (σ n j : ℂ))‖)
    (hν : (ν : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0)
    (hpow' : ∀ k : ℕ, Tendsto (fun n => (m' n : ℝ)⁻¹ * ∑ j, σ n j ^ k) atTop
      (𝓝 (∫ x, x ^ k ∂(ν : Measure ℝ))))
    (hmeas : (μ : Measure ℝ) = (ν : Measure ℝ).map reflect)
    {z : ℂ} (hz : ∀ t ∈ Icc (0 : ℝ) 1, z ≠ (t : ℂ))
    (hU : Tendsto (fun n => u n z) atTop (𝓝 (U z)))
    (hV : Tendsto (fun n => v n (1 - z)) atTop (𝓝 (V (1 - z)))) :
    U z = V (1 - z) := by
  rw [eq_logPotential_of_tendsto_approx hemp hroot hu hμ hpow hz hU,
    eq_logPotential_of_tendsto_approx hemp' hroot' hv hν hpow' (notMem_segment_one_sub hz) hV,
    hmeas, logPotential_map_reflect]

end EdreiRecon
