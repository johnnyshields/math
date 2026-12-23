/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.EdgeProfile
import Shields.Analysis.Complex.Vitali

/-!
# The §7 phase count over Vitali's theorem

`EdgePacketRatio.tendsto_edgePacketRatio` proves `eq:staircase-sinc` **pointwise** in `λ`, because
`TrueProfile.tendsto_morseProfileEdgeRatio` is pointwise.
`EdgeProfile.eventually_zero_count_edgeProfile` consumes `TendstoUniformlyOn`.  That mismatch was
the last thing standing between `eq:staircase-sinc` and the phase count of
`eq:staircase-shifted-edge`.

The bridge is **Vitali's convergence theorem** — a locally uniformly bounded family of holomorphic
functions converging pointwise converges locally uniformly — which is paper-independent and lives
in `Shields.Analysis.Complex.Vitali`.  Against Mathlib `8e45b054` there is no Vitali and no
Montel: `Analysis/LocallyConvex/Montel.lean` is about Montel *spaces*, an unrelated
functional-analytic notion, and `Analysis/Complex/LocallyUniformLimit.lean` carries the
Weierstrass direction, not this one.  No open pull request supplies either.

What the shared theorem asks for instead of uniformity is a **bound** on a slightly larger disk of
parameters, which is far weaker and is what a normal family supplies.  This module applies it to
the profile.

**It still asks for the pointwise limit at every point of the closed ball**, and that is not
nothing: `TrueProfile.tendsto_morseProfileEdgeRatio`, and so `tendsto_edgePacketRatio` through it,
is stated at *real positive* `λ`, while the paper says "locally uniformly for complex `λ`".  The
classical remedy is the strong form of Vitali — pointwise convergence on any set with an
accumulation point suffices — whose proof runs through Montel (normality by Arzelà–Ascoli) and the
identity theorem; Mathlib carries neither, so that strengthening is a further development and is
recorded as one rather than assumed.

## Main results

* `eventually_zero_count_edgeProfile_of_bddOn` — **the §7 phase count from a pointwise limit and a
  bound**, which is `eq:staircase-shifted-edge`'s count over `eq:staircase-sinc` as proved.

Sorry-free.
-/

open Filter Topology Metric

namespace ExtSinc

variable {ι : Type*} {L : Filter ι} {F : ι → ℂ → ℂ} {M : ℝ}

/-! ### The §7 phase count, over a pointwise limit and a bound -/

/-- **The phase count of `eq:staircase-shifted-edge`, from `eq:staircase-sinc` as proved.**

`EdgePacketRatio.tendsto_edgePacketRatio` delivers the limit **pointwise** in `λ`;
`EdgeProfile.eventually_zero_count_edgeProfile` wants it uniformly.  Vitali closes the gap on a
disk `closedBall c₀ ρ` carrying every window and the compact set, at the price of a *bound* on a
slightly larger disk — which is what a normal family supplies and what the staircase ratios
plainly have, the numerator and denominator both being `D_{n,k}` at parameters in a fixed
compact.

So the paper's "exactly `N₀` scaled zeros with `0 ≤ λ ≤ M`" now follows from the pointwise
`eq:staircase-sinc` together with a bound.  Analyticity on each window is not a separate
hypothesis: differentiability on the ambient open disk gives it. -/
theorem eventually_zero_count_edgeProfile_of_bddOn {C : ℝ} (hC : 0 < C)
    [L.NeBot] {N₀ : ℕ} (j : Fin N₀ → ℤ) (hj : ∀ m, j m ≠ 0) (w : Fin N₀ → ℝ)
    (hw : ∀ m, 0 < w m) (hwC : ∀ m, w m < (2 * |((j m : ℤ) : ℝ)| - 1) * C)
    {c₀ : ℂ} {ρ P : ℝ} (hρ : 0 ≤ ρ) (hρP : ρ < P)
    (hFd : ∀ i, DifferentiableOn ℂ (F i) (ball c₀ P))
    (hFM : ∀ i, ∀ z ∈ ball c₀ P, ‖F i z‖ ≤ M)
    (hptw : ∀ z ∈ closedBall c₀ ρ, Tendsto (fun i => F i z) L (𝓝 (edgeProfile C z)))
    (hwin : ∀ m, closedBall (((j m : ℤ) : ℂ) ^ 2 * (C : ℂ)) (w m) ⊆ closedBall c₀ ρ)
    {K : Set ℂ} (hK : IsCompact K) (hKsub : K ⊆ closedBall c₀ ρ)
    (hKslit : ∀ z ∈ K, z ∈ Complex.slitPlane)
    (hKne : ∀ z ∈ K, ∀ l : ℤ, l ≠ 0 → z ≠ ((l : ℂ)) ^ 2 * (C : ℂ)) :
    ∀ᶠ i in L, (∀ m : Fin N₀, ∃! v : ℂ,
        v ∈ closedBall (((j m : ℤ) : ℂ) ^ 2 * (C : ℂ)) (w m) ∧ F i v = 0) ∧
      (∀ z ∈ K, F i z ≠ 0) := by
  have hball : closedBall c₀ ρ ⊆ ball c₀ P := closedBall_subset_ball hρP
  have huni : TendstoUniformlyOn F (edgeProfile C) L (closedBall c₀ ρ) :=
    Shields.tendstoUniformlyOn_of_bddOn_of_tendsto hρP hρ hFd hFM hptw
  have hana : ∀ i, AnalyticOnNhd ℂ (F i) (ball c₀ P) :=
    fun i => (hFd i).analyticOnNhd isOpen_ball
  refine eventually_zero_count_edgeProfile hC j hj w hw hwC
    (fun i m => (hana i).mono (fun z hz => hball (hwin m hz))) hK hKslit hKne
    (fun m => huni.mono ((sphere_subset_closedBall).trans (hwin m))) (huni.mono hKsub)

/-! ### Axiom footprint -/

/--
info: 'ExtSinc.eventually_zero_count_edgeProfile_of_bddOn' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms eventually_zero_count_edgeProfile_of_bddOn

end ExtSinc
