/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import EdreiClass.Band

/-!
# The rank-`k` interface charge of `prop:collision-filter`

Formalizes `shields-2026-edrei-spectral-classification.tex`, §8 «Exterior inverse-root
envelopes and Riesz measures» (`prop:collision-filter`, `eq:Uk`, `thm:riesz`) and the activity
clause of §9's `thm:principal-pair`.

`prop:collision-filter` has three clauses.  The two away from the interface are combinatorial
and are proved in `Rigidity` (`prod_range_swap_eq`): a collision exchanging ranks `j, j+1`
leaves the selected product `𝔛_k` untouched when `j + 1 < k` or `k ≤ j`.  The third — that the
`j = k` interface carries charge **exactly where the two sheets exchange dominance** — is the
one this file supplies.

## The local model

`eq:Uk` reads `𝒰_{f,k} = -log|𝔛_k/a_k|` off the *modulus-minimal* `k`-subset, so where two
subsets compete the potential is the **larger** of the two sheets: `potential vp vm = max vp vm`
with `vp, vm` harmonic.  Two facts make that model the right one and are not assumed here:

* the sheets really are harmonic — `Mathlib.AnalyticAt.harmonicAt_log_norm` gives `log ‖f‖`
  harmonic wherever `f` is analytic and nonvanishing, which is what `ℜ_±` are on the disc of
  `thm:principal-pair`'s last paragraph, where `t_+ ≠ t_-` lets both branches be chosen
  analytically;
* the competitors are exactly **two** — `EdreiClass.PacketGap.prod_erase_lt_of_gap`, which is
  `eq:packet-gaps`: every other `k`-subset of the packet is separated from the pair's two by a
  factor bounded away from `1`.

## What is proved

* `circleAverage_lt_circleAverage`, strict monotonicity of the circle average, which Mathlib
  carries only in the non-strict form `circleAverage_mono`.
* `circleAverage_potential_eq_of_le` — **the inactive case carries no charge.**  If one sheet
  dominates on the whole disc, the potential equals it there, so it is harmonic and its
  circle average equals its center value exactly.
* `lt_circleAverage_potential` and `lt_circleAverage_potential_of_exchange` — **the active
  case carries charge.**  Where the two sheets exchange dominance on the circle, the mean
  value of the potential strictly exceeds its center value.  The second form takes the two
  signs at `c ± iR`, which is where `Band.dominance_exchange` — the last paragraph of
  `thm:principal-pair`, itself `lem:real-switching` plus the conjugation antisymmetry of
  `d = v_+ - v_-` — delivers them.

## What is not proved, and why

The **density** of the charge — the jump in the normal derivative of `𝒰_{f,k}` across the
interface — is not delivered, and the mean-value defect `circleAverage 𝒰 c R - 𝒰 c > 0` stands
in for it.  Mathlib at revision `8e45b0548034eeda677a64e1e0b07837390835b6` carries a *pointwise*
Laplacian for `C²` functions (`InnerProductSpace.laplacian`) and `HarmonicAt`, and neither
subharmonic functions, nor the Riesz decomposition, nor a measure-valued distributional
Laplacian.  The textbook route to the density consumes exactly those: `min(u_+,u_-) = u_- +
½(d - |d|)` with `d` harmonic, so the charge is `-½Δ|d|`, which is `|∇d|` against one-dimensional
Hausdorff measure on `{d = 0}` — a co-area computation.  Hausdorff measure is present
(`MeasureTheory.Measure.hausdorffMeasure`) and the divergence theorem is present on a box; the
co-area formula and the Riesz decomposition are not.  `Potential`'s `Missing` bundle records
the same absence from the other side.

`prop:collision-filter` itself asserts only *carries charge* / *carries no charge*, so the
dichotomy proved here is the proposition's own statement; the density belongs to `thm:riesz`.

Sorry-free.
-/

open Set Filter Topology Metric Real InnerProductSpace

namespace EdreiClass

namespace InterfaceCharge

/-! ## Strict monotonicity of the circle average -/

/-- If `f ≤ g` on the circle and the inequality is strict at one of its points, then the
circle average is strictly smaller.  `circleAverage_mono` is the non-strict version. -/
theorem circleAverage_lt_circleAverage {c : ℂ} {R : ℝ} {f g : ℂ → ℝ}
    (hf : ContinuousOn f (sphere c |R|)) (hg : ContinuousOn g (sphere c |R|))
    (hle : ∀ z ∈ sphere c |R|, f z ≤ g z) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Icc 0 (2 * π))
    (hlt : f (circleMap c R θ₀) < g (circleMap c R θ₀)) :
    circleAverage f c R < circleAverage g c R := by
  have hmap : ∀ θ : ℝ, circleMap c R θ ∈ sphere c |R| := circleMap_mem_sphere' c R
  have hfc : ContinuousOn (fun θ => f (circleMap c R θ)) (Icc 0 (2 * π)) :=
    hf.comp (continuous_circleMap c R).continuousOn fun θ _ => hmap θ
  have hgc : ContinuousOn (fun θ => g (circleMap c R θ)) (Icc 0 (2 * π)) :=
    hg.comp (continuous_circleMap c R).continuousOn fun θ _ => hmap θ
  have hint := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    two_pi_pos hfc hgc (fun θ _ => hle _ (hmap θ)) ⟨θ₀, hθ₀, hlt⟩
  rw [circleAverage_def, circleAverage_def, smul_eq_mul, smul_eq_mul]
  exact mul_lt_mul_of_pos_left hint (inv_pos.mpr two_pi_pos)

/-! ## The two-sheet local model of `eq:Uk` -/

/-- **The local model of `eq:Uk` at the `k|k+1` interface.**  `𝒰_{f,k} = -log|𝔛_k/a_k|`
selects the *modulus-minimal* `k`-subset, so where two subsets compete the potential is the
larger of the two sheets `-log|ℜ_±|`.  `EdreiClass.PacketGap.prod_erase_lt_of_gap` is what
makes the competitors exactly two: with `eq:packet-gaps` every other subset of the packet is
separated by a factor bounded away from `1`. -/
noncomputable def potential (vp vm : ℂ → ℝ) : ℂ → ℝ := fun z => max (vp z) (vm z)

theorem potential_apply (vp vm : ℂ → ℝ) (z : ℂ) : potential vp vm z = max (vp z) (vm z) := rfl

theorem le_potential_left (vp vm : ℂ → ℝ) (z : ℂ) : vp z ≤ potential vp vm z := le_max_left _ _

theorem le_potential_right (vp vm : ℂ → ℝ) (z : ℂ) : vm z ≤ potential vp vm z := le_max_right _ _

variable {c : ℂ} {R : ℝ} {vp vm : ℂ → ℝ}

theorem continuousOn_of_harmonicOnNhd (h : HarmonicOnNhd vm (closedBall c |R|)) :
    ContinuousOn vm (sphere c |R|) :=
  ((HarmonicOnNhd.contDiffOn h).continuousOn).mono sphere_subset_closedBall

/-! ## The dichotomy of `prop:collision-filter` at `j = k` -/

/-- **`prop:collision-filter`, the inactive case: no charge.**  If one sheet dominates on the
whole disc — the paper's "one sheet stays dominant on both sides" — then the potential equals
that sheet there, so it is harmonic and satisfies the mean-value equality exactly. -/
theorem circleAverage_potential_eq_of_le (hvm : HarmonicOnNhd vm (closedBall c |R|))
    (hle : ∀ z ∈ closedBall c |R|, vp z ≤ vm z) :
    circleAverage (potential vp vm) c R = potential vp vm c := by
  have hsphere : Set.EqOn (potential vp vm) vm (sphere c |R|) := fun z hz =>
    max_eq_right (hle z (sphere_subset_closedBall hz))
  have hcentre : potential vp vm c = vm c :=
    max_eq_right (hle c (mem_closedBall_self (abs_nonneg R)))
  rw [circleAverage_congr_sphere hsphere, InnerProductSpace.HarmonicOnNhd.circleAverage_eq hvm,
      hcentre]

/-- **`prop:collision-filter`, the active case: charge.**  Where the two sheets exchange
dominance on the circle, the mean value of the potential strictly exceeds its center value.
That defect is the Riesz charge of the interface in the only sense available at this
revision of Mathlib, which carries no subharmonic functions and no Riesz measure; the
*density* of the charge — the jump in the normal derivative — is not delivered. -/
theorem lt_circleAverage_potential (hvp : HarmonicOnNhd vp (closedBall c |R|))
    (hvm : HarmonicOnNhd vm (closedBall c |R|))
    {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ∈ Icc 0 (2 * π)) (hθ₂ : θ₂ ∈ Icc 0 (2 * π))
    (h₁ : vp (circleMap c R θ₁) < vm (circleMap c R θ₁))
    (h₂ : vm (circleMap c R θ₂) < vp (circleMap c R θ₂)) :
    potential vp vm c < circleAverage (potential vp vm) c R := by
  have hcp : ContinuousOn vp (sphere c |R|) := continuousOn_of_harmonicOnNhd hvp
  have hcm : ContinuousOn vm (sphere c |R|) := continuousOn_of_harmonicOnNhd hvm
  have hcU : ContinuousOn (potential vp vm) (sphere c |R|) := hcp.sup hcm
  have hp : circleAverage vp c R < circleAverage (potential vp vm) c R := by
    refine circleAverage_lt_circleAverage hcp hcU (fun z _ => le_potential_left vp vm z) hθ₁ ?_
    exact lt_of_lt_of_le h₁ (le_potential_right vp vm _)
  have hm : circleAverage vm c R < circleAverage (potential vp vm) c R := by
    refine circleAverage_lt_circleAverage hcm hcU (fun z _ => le_potential_right vp vm z) hθ₂ ?_
    exact lt_of_lt_of_le h₂ (le_potential_left vp vm _)
  rw [InnerProductSpace.HarmonicOnNhd.circleAverage_eq hvp] at hp
  rw [InnerProductSpace.HarmonicOnNhd.circleAverage_eq hvm] at hm
  rw [potential_apply]
  exact max_lt hp hm

/-! ## The two angles supplied by `lem:real-switching` -/

theorem circleMap_three_pi_div_two (c : ℂ) (R : ℝ) :
    circleMap c R (3 * π / 2) = c - (R : ℂ) * Complex.I := by
  have h3 : (3 : ℝ) * π / 2 = π + π / 2 := by ring
  rw [circleMap, h3]
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_mul_I]
  simp
  ring

/-- **`prop:collision-filter` at an interior point of the band.**  On a circle centered on the
real axis the top and bottom points are `c ± iR`, and `Band.dominance_exchange` — the last
paragraph of `thm:principal-pair`, which is `lem:real-switching` plus the conjugation
antisymmetry of `d = v_+ - v_-` — supplies the two opposite signs there.  Feeding them to
`lt_circleAverage_potential` gives the charge. -/
theorem lt_circleAverage_potential_of_exchange
    (hvp : HarmonicOnNhd vp (closedBall c |R|)) (hvm : HarmonicOnNhd vm (closedBall c |R|))
    (hup : vp (c + (R : ℂ) * Complex.I) < vm (c + (R : ℂ) * Complex.I))
    (hdown : vm (c - (R : ℂ) * Complex.I) < vp (c - (R : ℂ) * Complex.I)) :
    potential vp vm c < circleAverage (potential vp vm) c R := by
  refine lt_circleAverage_potential hvp hvm (θ₁ := π / 2) (θ₂ := 3 * π / 2)
    ⟨by positivity, by linarith [pi_pos]⟩ ⟨by positivity, by linarith [pi_pos]⟩ ?_ ?_
  · rw [circleMap_pi_div_two]; exact hup
  · rw [circleMap_three_pi_div_two]; exact hdown

/-! ## Non-vacuity

The two sheets `∓ Im z` are harmonic, exchange dominance across the real axis, and have
`|Im z|` for their maximum; the theorem then asserts a strictly positive mean-value defect at
the origin, which is the model case of an active interface. -/

private theorem harmonicOnNhd_neg_im (s : Set ℂ) : HarmonicOnNhd (fun z : ℂ => -z.im) s := by
  intro x _
  refine harmonicAt_congr_nhds ?_ |>.mpr (AnalyticAt.harmonicAt_im (f := fun z : ℂ => -z)
    (analyticAt_id.neg))
  filter_upwards with z using by simp

private theorem harmonicOnNhd_im (s : Set ℂ) : HarmonicOnNhd (fun z : ℂ => z.im) s :=
  fun _ _ => AnalyticAt.harmonicAt_im (f := fun z : ℂ => z) analyticAt_id

example : potential (fun z : ℂ => -z.im) (fun z : ℂ => z.im) 0
    < circleAverage (potential (fun z : ℂ => -z.im) (fun z : ℂ => z.im)) 0 1 := by
  refine lt_circleAverage_potential_of_exchange (harmonicOnNhd_neg_im _) (harmonicOnNhd_im _)
    ?_ ?_ <;> norm_num

/-! ## Axiom footprint -/

/-- info: 'EdreiClass.InterfaceCharge.circleAverage_lt_circleAverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms circleAverage_lt_circleAverage

/-- info: 'EdreiClass.InterfaceCharge.circleAverage_potential_eq_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms circleAverage_potential_eq_of_le

/-- info: 'EdreiClass.InterfaceCharge.lt_circleAverage_potential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lt_circleAverage_potential

/-- info: 'EdreiClass.InterfaceCharge.lt_circleAverage_potential_of_exchange' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms lt_circleAverage_potential_of_exchange

end InterfaceCharge

end EdreiClass
