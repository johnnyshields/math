/-
# The fugacity image of the two endpoint atoms

Formalizes `shields-2026-edrei-spectral-classification.tex`,
`rem:rational-fugacity-atoms`, which reads the atomic limit `eq:atomic-measure` of
`cor:atomic-compactification` through the fugacity coordinate
`eq:fugacity-coordinate` of `cor:fugacity-transport`.

`EdreiClass.Transfer` supplies `ξ(p) = -(1-p)/p` with its bijection `(0,1) ≃ (-∞,0)`,
and `EdreiClass.PowerSums` supplies the mixture `θ_0δ_0 + θ_1δ_1 + ω ν`.  Joining
them needs one fact neither file states: **the two endpoints of `[0,1]` have the same
image.**  `ξ(1) = 0` is the true value and `ξ(0) = 0` is Lean's junk value for
`-1/0`, so pushing the mixture forward along `ξ` without further care puts a single
atom of mass `θ_0 + θ_1` at `ξ = 0`.  That is `map_atomicMix_singleton_zero`, stated
here so the collision is visible rather than latent — it is precisely the confusion
the remark exists to forbid, and it typechecks.

The remark's own statement is the restricted one.  `ξ` has no finite value at the
left endpoint: `tendsto_fugacity_nhdsGT_zero` is `ξ(p) → -∞` as `p ↓ 0`, so the
`θ_0` atom has no image on the finite axis and exists in the compactification
`[-∞,0]` only.  The measure the remark transports is therefore the mixture
restricted to `p > 0`, whose image has total mass `1 - θ_0` on `(-∞,0]`
(`map_restrict_atomicMix_univ`) with the atom at `ξ = 0` of mass `θ_1`
(`map_restrict_atomicMix_singleton_zero`).  The restriction is what makes the
statement true rather than off by `θ_0`.

Sorry-free.
-/
import EdreiClass.PowerSums
import EdreiClass.SincEdge

open Filter Topology Set MeasureTheory
open scoped ENNReal

namespace EdreiClass

/-! ## The collision of the two endpoints

`ξ(1) = 0` is the value `rem:rational-fugacity-atoms` uses; `ξ(0) = 0` is the junk
value of `-1/0`.  Nothing separates them, so the fiber of `ξ` over `0` is both
endpoints of `[0,1]`. -/

/-- `ξ(0) = 0`, Lean's junk value for the division by zero in `eq:fugacity-coordinate`.
The map has no finite value at `p = 0`; see `tendsto_fugacity_nhdsGT_zero`. -/
@[simp] theorem fugacity_zero : fugacity 0 = 0 := by
  rw [fugacity]; simp

/-- `ξ(1) = 0`: the true value, and the reason the `θ_1` atom of `eq:atomic-measure`
survives at `ξ = 0`. -/
@[simp] theorem fugacity_one : fugacity 1 = 0 := by
  rw [fugacity]; norm_num

/-- **The junk-value collision.**  The two endpoints of `[0,1]` have the same image
under `ξ`, one by its true value and one by `div_zero`. -/
theorem fugacity_zero_eq_fugacity_one : fugacity 0 = fugacity 1 := by
  rw [fugacity_zero, fugacity_one]

/-- The fiber of `ξ` over `0` is `{0, 1}`, not `{1}`. -/
theorem fugacity_preimage_zero : fugacity ⁻¹' {(0 : ℝ)} = {0, 1} := by
  ext p
  simp only [mem_preimage, mem_singleton_iff, mem_insert_iff, fugacity, div_eq_zero_iff,
    neg_eq_zero, sub_eq_zero]
  constructor
  · rintro (h | h)
    · exact Or.inr h.symm
    · exact Or.inl h
  · rintro (rfl | rfl) <;> norm_num

/-! ## The escape of the left endpoint -/

/-- **`rem:rational-fugacity-atoms`, the escape.**  `ξ(p) → -∞` as `p ↓ 0`.  The atom
`θ_0δ_0` of `eq:atomic-measure` therefore has no image on the finite axis, and exists
only in the compactification `[-∞,0]`. -/
theorem tendsto_fugacity_nhdsGT_zero : Tendsto fugacity (𝓝[>] (0 : ℝ)) atBot := by
  have hinv : Tendsto (fun p : ℝ => -p⁻¹) (𝓝[>] (0 : ℝ)) atBot :=
    tendsto_neg_atBot_iff.mpr tendsto_inv_nhdsGT_zero
  have h : Tendsto (fun p : ℝ => 1 + -p⁻¹) (𝓝[>] (0 : ℝ)) atBot :=
    tendsto_atBot_add_const_left _ 1 hinv
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  rw [← sub_eq_add_neg, ← fugacity_eq_one_sub_inv (mem_Ioi.mp hp).ne']

/-! ## The transported mixture

Throughout, `ν` is the continuous part `μ^cont_{f,k}` of `eq:atomic-measure`: a
probability measure with no mass at or below `0` and no atom at `1`.  Both conditions
are what "continuous part" means for a measure whose atoms have been split off, and
`measure_Iic_zero_eq_zero` derives the first from the pair `ν([0,1]ᶜ) = 0`,
`ν{0} = 0` in which `eq:atomic-measure` supplies it. -/

/-- For a measure carried by `[0,1]` with no atom at `0` there is no mass at or below
`0`. -/
theorem measure_Iic_zero_eq_zero {ν : Measure ℝ}
    (hsupp : ν (Icc (0 : ℝ) 1)ᶜ = 0) (h0 : ν {(0 : ℝ)} = 0) : ν (Iic 0) = 0 := by
  refine measure_mono_null (t := {(0 : ℝ)} ∪ (Icc (0 : ℝ) 1)ᶜ) ?_ (measure_union_null h0 hsupp)
  intro p hp
  rcases eq_or_ne p 0 with rfl | hne
  · exact Or.inl rfl
  · exact Or.inr fun hmem => hne (le_antisymm hp hmem.1)

variable {θ₀ θ₁ ω : ℝ} {ν : Measure ℝ}

/-- **What the remark forbids.**  Pushing `eq:atomic-measure` forward along `ξ` without
first removing the left endpoint merges the two atoms: the fiber of `ξ` over `0` is
`{0,1}`, so `{0}` receives `θ_0 + θ_1` rather than `θ_1`.  Nothing in the types
prevents this, which is why every statement below restricts to `p > 0` first. -/
theorem map_atomicMix_singleton_zero (h0 : 0 ≤ θ₀) (h1 : 0 ≤ θ₁)
    (hν0 : ν {(0 : ℝ)} = 0) (hν1 : ν {(1 : ℝ)} = 0) :
    ((PowerSums.atomicMix θ₀ θ₁ ω ν).map fugacity) {(0 : ℝ)} = ENNReal.ofReal (θ₀ + θ₁) := by
  rw [Measure.map_apply measurable_fugacity (measurableSet_singleton 0), fugacity_preimage_zero]
  have hpair : ν ({(0 : ℝ), 1}) = 0 := by
    rw [Set.insert_eq]; exact measure_union_null hν0 hν1
  simp only [PowerSums.atomicMix, Measure.add_apply, Measure.smul_apply, smul_eq_mul, hpair,
    mul_zero, add_zero,
    Measure.dirac_apply_of_mem (show (0 : ℝ) ∈ ({(0 : ℝ), 1} : Set ℝ) by simp),
    Measure.dirac_apply_of_mem (show (1 : ℝ) ∈ ({(0 : ℝ), 1} : Set ℝ) by simp), mul_one]
  rw [ENNReal.ofReal_add h0 h1]

/-- **`rem:rational-fugacity-atoms`, the mass on the finite axis.**  With the left
endpoint removed first — which `tendsto_fugacity_nhdsGT_zero` says is where the `θ_0`
atom goes — the transported measure has total mass `1 - θ_0` on `(-∞,0]`.

The restriction to `p > 0` is not cosmetic: without it the total mass is `1`, the
missing `θ_0` having been merged into the atom at `ξ = 0`. -/
theorem map_restrict_atomicMix_univ [IsProbabilityMeasure ν]
    (h1 : 0 ≤ θ₁) (hω : 0 ≤ ω) (hsum : θ₀ + θ₁ + ω = 1) (hν0 : ν (Iic 0) = 0) :
    (((PowerSums.atomicMix θ₀ θ₁ ω ν).restrict (Ioi 0)).map fugacity) univ
      = ENNReal.ofReal (1 - θ₀) := by
  rw [Measure.map_apply measurable_fugacity MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  have hIoi : ν (Ioi (0 : ℝ)) = 1 := by
    have hc : Ioi (0 : ℝ) = (Iic (0 : ℝ))ᶜ := by ext x; simp
    rw [hc, prob_compl_eq_one_sub measurableSet_Iic, hν0, tsub_zero]
  have hd0 : (Measure.dirac (0 : ℝ)) (Ioi (0 : ℝ)) = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Ioi, Set.indicator_of_notMem (by simp)]
  have hd1 : (Measure.dirac (1 : ℝ)) (Ioi (0 : ℝ)) = 1 :=
    Measure.dirac_apply_of_mem (by norm_num)
  simp only [PowerSums.atomicMix, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    hd0, hd1, hIoi, mul_zero, mul_one, zero_add]
  rw [← ENNReal.ofReal_add h1 hω]
  congr 1
  linarith

/-- **`rem:rational-fugacity-atoms`, the surviving atom.**  On the restricted measure
the mass over `ξ = 0` is exactly `θ_1`: the fiber `{0,1}` of `ξ` meets `(0,∞)` in `{1}`
alone.  Contrast `map_atomicMix_singleton_zero`, where it is `θ_0 + θ_1`. -/
theorem map_restrict_atomicMix_singleton_zero (hν1 : ν {(1 : ℝ)} = 0) :
    (((PowerSums.atomicMix θ₀ θ₁ ω ν).restrict (Ioi 0)).map fugacity) {(0 : ℝ)}
      = ENNReal.ofReal θ₁ := by
  have hms : MeasurableSet (fugacity ⁻¹' {(0 : ℝ)}) :=
    measurable_fugacity (measurableSet_singleton 0)
  rw [Measure.map_apply measurable_fugacity (measurableSet_singleton 0),
    Measure.restrict_apply hms, fugacity_preimage_zero]
  have hcut : ({(0 : ℝ), 1} ∩ Ioi (0 : ℝ)) = {(1 : ℝ)} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Ioi]
    constructor
    · rintro ⟨rfl | rfl, hx⟩
      · exact absurd hx (lt_irrefl 0)
      · rfl
    · rintro rfl; exact ⟨Or.inr rfl, by norm_num⟩
  have hd0 : (Measure.dirac (0 : ℝ)) {(1 : ℝ)} = 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_singleton 1),
      Set.indicator_of_notMem (by norm_num)]
  rw [hcut]
  simp only [PowerSums.atomicMix, Measure.add_apply, Measure.smul_apply, smul_eq_mul, hd0,
    hν1, Measure.dirac_apply_of_mem (Set.mem_singleton (1 : ℝ)), mul_zero, mul_one, zero_add,
    add_zero]

end EdreiClass
