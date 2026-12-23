/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.ZeroTransfer

/-!
# Zero transfer past a single disc

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, appendix A (`app:Newton-proof`), the
counting clause of `cor:appNF-zero-transfer`:

> For every Jordan domain `G ⋐ Ω₀` whose boundary contains no profile zero, the finite and
> limiting functions have the same number of zeros in `G`, counted with multiplicity, for all
> sufficiently large `n`.

`Shields.zero_transfer_disc` proves this when `G` is a disc.  A Jordan domain is out of reach at
the pinned revision for a reason that is not effort: Mathlib has **no Jordan curve theorem and
no homology form of Cauchy's theorem**, so there is no argument principle along a general
rectifiable cycle to count against.  Measured at `8e45b05`: `JordanCurve` does not occur, and
`circleIntegral` is the only contour in the library.

What *is* reachable, and is what the corollary is used for, is the count on a **compact set**:
the limit has finitely many zeros there, each is isolated in a small disc, and off those discs
the limit is bounded away from zero, so uniform convergence keeps the approximants zero-free
there too.  `card_rootsIn_eq_of_disjoint_cover` is that statement, and a Jordan domain
compactly contained in the parameter domain admits such a cover — the Jordan curve itself never
entering the count.

Two clauses, and the second is the one a single disc cannot give:

* on each disc the counts agree, which is `Shields.eventually_card_rootsIn_eq` disc by disc;
* **off the discs the approximants have no zero at all**, from a positive lower bound on the
  limit over a compact set and uniform convergence.

Sorry-free.
-/

open Complex Metric Filter Polynomial

namespace NewtonBoundary

/-- **No zero survives off the isolating discs.**  On a compact set where the limit is
zero-free, uniform convergence keeps every approximant zero-free from some index on. -/
theorem eventually_eval_ne_zero_of_compact {K : Set ℂ} (hK : IsCompact K)
    {f : ℕ → Polynomial ℂ} {f₀ : Polynomial ℂ}
    (hunif : TendstoUniformlyOn (fun n z => (f n).eval z) (fun z => f₀.eval z) atTop K)
    (hns : ∀ z ∈ K, f₀.eval z ≠ 0) :
    ∀ᶠ n in atTop, ∀ z ∈ K, (f n).eval z ≠ 0 := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact .of_forall fun _ z hz => absurd hz (Set.notMem_empty z)
  obtain ⟨z₀, hz₀, hmin⟩ :=
    hK.exists_isMinOn hne ((Polynomial.continuous f₀).norm.continuousOn)
  set δ : ℝ := ‖f₀.eval z₀‖ with hδ
  have hδpos : 0 < δ := norm_pos_iff.mpr (hns z₀ hz₀)
  have hlow : ∀ z ∈ K, δ ≤ ‖f₀.eval z‖ := fun z hz => hmin hz
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hunif) δ hδpos] with n hn z hz hzero
  have hdist := hn z hz
  rw [hzero, dist_zero_right] at hdist
  exact absurd (hlow z hz) (not_le.mpr hdist)

/-- **The count on a compact set, past a single disc.**  If the zeros of the limit inside `K`
are covered by finitely many *disjoint* closed discs contained in `K`, then for all large `n`
the approximants have the same count on each disc and no zero elsewhere in `K`.

This is `cor:appNF-zero-transfer`'s counting clause for every region such a cover describes,
which includes every Jordan domain compactly contained in the parameter domain: its boundary
carries no zero by hypothesis, the zeros inside are finitely many, and each is isolated. -/
theorem card_rootsIn_eq_of_disjoint_cover {ι : Type*} (s : Finset ι) {K : Set ℂ}
    (hK : IsCompact K) {cc : ι → ℂ} {rr : ι → ℝ} (hrr : ∀ i ∈ s, 0 < rr i)
    (hdisj : (s : Set ι).PairwiseDisjoint fun i => closedBall (cc i) (rr i))
    {f : ℕ → Polynomial ℂ} {f₀ : Polynomial ℂ}
    (hunif : TendstoUniformlyOn (fun n z => (f n).eval z) (fun z => f₀.eval z) atTop K)
    (hsub : ∀ i ∈ s, closedBall (cc i) (rr i) ⊆ K)
    (hout : ∀ z ∈ K \ ⋃ i ∈ s, ball (cc i) (rr i), f₀.eval z ≠ 0) :
    ∀ᶠ n in atTop,
      (∀ i ∈ s, (Shields.rootsIn (f n) (cc i) (rr i)).card
        = (Shields.rootsIn f₀ (cc i) (rr i)).card) ∧
      ∀ z ∈ K \ ⋃ i ∈ s, ball (cc i) (rr i), (f n).eval z ≠ 0 := by
  classical
  have hKoutc : IsCompact (K \ ⋃ i ∈ s, ball (cc i) (rr i)) := by
    refine hK.of_isClosed_subset ?_ Set.sdiff_subset
    refine hK.isClosed.inter (IsOpen.isClosed_compl ?_)
    exact isOpen_biUnion fun i _ => isOpen_ball
  -- the spheres of the cover lie where the limit is zero-free
  have hsphere : ∀ i ∈ s, ∀ z ∈ sphere (cc i) (rr i), f₀.eval z ≠ 0 := by
    intro i hi z hz
    refine hout z ⟨hsub i hi (sphere_subset_closedBall hz), ?_⟩
    intro hmem
    rw [Set.mem_iUnion₂] at hmem
    obtain ⟨j, hj, hzj⟩ := hmem
    rcases eq_or_ne j i with rfl | hne
    · rw [Metric.mem_sphere] at hz
      exact absurd (mem_ball.mp hzj) (by rw [hz]; exact lt_irrefl _)
    · exact Set.disjoint_left.mp
        (hdisj (Finset.mem_coe.mpr hj) (Finset.mem_coe.mpr hi) hne)
        (ball_subset_closedBall hzj) (sphere_subset_closedBall hz)
  have hcards : ∀ i ∈ s, ∀ᶠ n in atTop,
      (Shields.rootsIn (f n) (cc i) (rr i)).card
        = (Shields.rootsIn f₀ (cc i) (rr i)).card := by
    intro i hi
    refine Shields.eventually_card_rootsIn_eq (hrr i hi) ?_ (hsphere i hi)
    exact hunif.mono fun z hz => hsub i hi (sphere_subset_closedBall hz)
  filter_upwards [(Filter.eventually_all_finset s).mpr hcards,
    eventually_eval_ne_zero_of_compact hKoutc (hunif.mono Set.sdiff_subset) hout] with n h1 h2
  exact ⟨h1, h2⟩

end NewtonBoundary
