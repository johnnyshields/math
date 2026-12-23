/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiRecon.Stability
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Prod

/-!
# The dual `W₁` against the transport cost

`Stability.W1` is `W₁` in its dual (Kantorovich--Rubinstein) form: the supremum of
`∫f dμ - ∫f dν` over globally `1`-Lipschitz `f` with `f 0 = 0`.  The paper uses `W₁` only
through that side, so the definition is faithful to its use, but it leaves open whether the
object deserves the name — whether it agrees with the transport-cost definition.

Mathlib carries no Wasserstein distance, no coupling API and no Kantorovich--Rubinstein duality
theorem, at revision `8e45b054` or in any open pull request (searched by statement shape as well
as by name).  So the duality theorem itself is not available to cite.

**One of the two inequalities does not need it.**  For any coupling `π` of `μ` and `ν` and any
`1`-Lipschitz `f`,

  `∫f dμ - ∫f dν = ∫ (f(x) - f(y)) dπ ≤ ∫ |x - y| dπ`,

so the dual supremum is at most every transport cost: `W1_le_transportCost`, and hence at most
the Monge--Kantorovich infimum (`W1_le_infTransportCost`).  Nothing here is a coupling
construction; the marginal conditions are used only to move the two integrals onto `π`.

This is the direction that matters for how the paper uses `W₁`.  `Stability` bounds germ
differences *above* by `W1`, so `W1 ≤ W₁` makes every such bound at least as strong as the
statement with the Wasserstein distance in it.  What remains open is the reverse inequality —
that the supremum is attained, which is Kantorovich's theorem — and it is not consumed anywhere.

Sorry-free.
-/

open MeasureTheory Set

namespace EdreiRecon

section Coupling

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure π] in
/-- A coupling is carried by the square its marginals are carried by. -/
theorem ae_mem_Icc_prod (h1 : π.map Prod.fst = μ) (h2 : π.map Prod.snd = ν)
    (hμ : ∀ᵐ p ∂μ, p ∈ Icc (0 : ℝ) 1) (hν : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ z ∂π, z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ Icc (0 : ℝ) 1 := by
  have hf : ∀ᵐ z ∂π, z.1 ∈ Icc (0 : ℝ) 1 := by
    rw [← h1] at hμ
    exact (ae_map_iff measurable_fst.aemeasurable measurableSet_Icc).1 hμ
  have hs : ∀ᵐ z ∂π, z.2 ∈ Icc (0 : ℝ) 1 := by
    rw [← h2] at hν
    exact (ae_map_iff measurable_snd.aemeasurable measurableSet_Icc).1 hν
  filter_upwards [hf, hs] with z hz1 hz2 using ⟨hz1, hz2⟩

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
/-- The transport cost of a coupling carried by the unit square is finite. -/
theorem integrable_dist_of_coupling (h1 : π.map Prod.fst = μ) (h2 : π.map Prod.snd = ν)
    (hμ : ∀ᵐ p ∂μ, p ∈ Icc (0 : ℝ) 1) (hν : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) 1) :
    Integrable (fun z : ℝ × ℝ => |z.1 - z.2|) π := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards [ae_mem_Icc_prod h1 h2 hμ hν] with z hz
  rw [Real.norm_eq_abs, abs_abs, abs_le]
  constructor <;> [linarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2];
    linarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]]

/-- A test function composed with a coordinate projection is integrable against a coupling. -/
private theorem integrable_comp {f : ℝ → ℝ} (hf : f ∈ testFunctions)
    (g : ℝ × ℝ → ℝ) (hg : Continuous g)
    (hgb : ∀ᵐ z ∂π, |g z| ≤ 1) : Integrable (fun z : ℝ × ℝ => f (g z)) π := by
  refine (integrable_const (1 : ℝ)).mono' (hf.1.continuous.comp hg).aestronglyMeasurable ?_
  filter_upwards [hgb] with z hz
  have hd := hf.1.dist_le_mul (g z) 0
  rw [Real.dist_eq, Real.dist_eq, hf.2, sub_zero, sub_zero] at hd
  have : |f (g z)| ≤ |g z| := by simpa using hd
  rw [Real.norm_eq_abs]
  linarith

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
/-- **The dual `W₁` is at most every transport cost.**

For a `1`-Lipschitz `f` the integrand `f(x) - f(y)` is dominated pointwise by `|x - y|`, and
the marginal conditions turn `∫f dμ - ∫f dν` into a single integral against the coupling.  No
coupling is constructed and Kantorovich's theorem is not used. -/
theorem W1_le_transportCost (h1 : π.map Prod.fst = μ) (h2 : π.map Prod.snd = ν)
    (hμ : ∀ᵐ p ∂μ, p ∈ Icc (0 : ℝ) 1) (hν : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) 1) :
    W1 μ ν ≤ ∫ z, |z.1 - z.2| ∂π := by
  have hsq := ae_mem_Icc_prod h1 h2 hμ hν
  have hb1 : ∀ᵐ z ∂π, |z.1| ≤ 1 := by
    filter_upwards [hsq] with z hz
    rw [abs_of_nonneg hz.1.1]; exact hz.1.2
  have hb2 : ∀ᵐ z ∂π, |z.2| ≤ 1 := by
    filter_upwards [hsq] with z hz
    rw [abs_of_nonneg hz.2.1]; exact hz.2.2
  have hcost := integrable_dist_of_coupling h1 h2 hμ hν
  refine csSup_le ⟨0, ⟨fun _ => 0,
    ⟨(LipschitzWith.const (0 : ℝ)).weaken (by norm_num), rfl⟩, by simp⟩⟩ ?_
  rintro _ ⟨f, hf, rfl⟩
  simp only
  have hif : Integrable (fun z : ℝ × ℝ => f z.1) π :=
    integrable_comp hf _ continuous_fst hb1
  have hig : Integrable (fun z : ℝ × ℝ => f z.2) π :=
    integrable_comp hf _ continuous_snd hb2
  -- move both integrals onto the coupling
  have hmu : (∫ p, f p ∂μ) = ∫ z, f z.1 ∂π := by
    rw [← h1, integral_map measurable_fst.aemeasurable]
    · rw [h1]
      exact hf.1.continuous.aestronglyMeasurable
  have hnu : (∫ p, f p ∂ν) = ∫ z, f z.2 ∂π := by
    rw [← h2, integral_map measurable_snd.aemeasurable]
    · rw [h2]
      exact hf.1.continuous.aestronglyMeasurable
  rw [hmu, hnu, ← integral_sub hif hig]
  refine integral_mono (hif.sub hig) hcost fun z => ?_
  have hd := hf.1.dist_le_mul z.1 z.2
  rw [Real.dist_eq, Real.dist_eq] at hd
  have habs : |f z.1 - f z.2| ≤ |z.1 - z.2| := by simpa using hd
  linarith [le_abs_self (f z.1 - f z.2)]

/-- The set of transport costs of couplings of `μ` and `ν`. -/
def transportCosts (μ ν : Measure ℝ) : Set ℝ :=
  {c | ∃ π : Measure (ℝ × ℝ), IsProbabilityMeasure π ∧ π.map Prod.fst = μ ∧
    π.map Prod.snd = ν ∧ c = ∫ z, |z.1 - z.2| ∂π}

/-- Couplings exist: the product measure is one, so the infimum below is over a nonempty
set. -/
theorem transportCosts_nonempty (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : (transportCosts μ ν).Nonempty :=
  ⟨_, μ.prod ν, inferInstance, by rw [Measure.map_fst_prod, measure_univ, one_smul],
    by rw [Measure.map_snd_prod, measure_univ, one_smul], rfl⟩

/-- **The dual `W₁` is at most the Monge--Kantorovich infimum.**  `W1_le_transportCost` at every
coupling, with the product measure witnessing that there is one. -/
theorem W1_le_infTransportCost (hμ : ∀ᵐ p ∂μ, p ∈ Icc (0 : ℝ) 1)
    (hν : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) 1) : W1 μ ν ≤ sInf (transportCosts μ ν) := by
  refine le_csInf (transportCosts_nonempty μ ν) ?_
  rintro c ⟨π, hπ, h1, h2, rfl⟩
  exact W1_le_transportCost h1 h2 hμ hν

end Coupling

end EdreiRecon
