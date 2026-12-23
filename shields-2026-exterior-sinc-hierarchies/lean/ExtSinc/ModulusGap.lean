/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.Hurwitz
import ExtSinc.RankPlacement

/-!
# The modulus gap is locally uniform in the level, and uniform on a compact

`lem:bulk-two-channel` of `../shields-2026-exterior-sinc-hierarchies.tex` needs one `q_0 < 1`
bounding the ratios of `eq:bulk-gap` for every `p` in a compact interval, and gets it from the
pointwise gaps by continuity of the ordered moduli.  This module carries that passage in two
pieces, neither of which needs the ordered moduli as functions.

**A zero-free annulus is stable.**  If no solution of `h(t) = w_0` has modulus in `[ρ, σ]`, then
none of `h(t) = w` does either, for `w` near `w_0`: the annulus is compact, `h - w_0` is continuous
and nonvanishing there, so it is bounded below, and a level within that bound cannot be met.  So
every solution of the perturbed level inside the `σ`-disk is already inside the `ρ`-disk, and the
count in the `ρ`-disk is the one at `w_0` (`Hurwitz.eventually_factoredOn_sub_const`).  Read on
the ordered moduli: `s_m` stays below `ρ` and `s_{m+1}` stays above `σ`, so the ratio stays below
`ρ/σ < 1`.

**A local bound on a compact set is a uniform one.**  A finite subcover, and the largest of
finitely many numbers below `1` is below `1`.

The pointwise input is exactly what `RankPlacement` proves: no node's modulus lies strictly
between two consecutive ones, so the middle third of the gap is a solution-free annulus.  What is
*not* here is the wiring to the paper's parametrization `w(p) = 1 - 1/p`, which needs the
per-parameter zero count that `thm:exterior-cluster` supplies.

## Main results

* `eventually_annulus_solution_free` — **a zero-free annulus is stable** under a small change of
  level.
* `eventually_modulus_gap` — hence every solution in the `σ`-disk is in the `ρ`-disk.
* `eventually_gap_and_count` — with the count in the `ρ`-disk unchanged.
* `eventually_modulus_ratio_lt` — the ratio of an inner to an outer modulus stays below `ρ/σ`.
* `exists_annulus_solution_free`, `exists_eventually_ratio_lt` — **the pointwise gap supplies the
  annulus**, and hence a ratio bound below `1` on a neighborhood of the level.
* `exists_uniform_of_local_lt_one` — **local bounds below `1` on a compact set give one `q_0 < 1`**.

Sorry-free.
-/

open Set Filter Topology

namespace ExtSinc

/-! ### A zero-free annulus survives a small change of level -/

/-- **A zero-free annulus is stable.**  On the compact annulus `ρ ≤ ‖t‖ ≤ σ` the continuous
function `h - w₀` is nonvanishing, hence bounded below; a level within that bound is not attained
there either. -/
theorem eventually_annulus_solution_free {ρ σ : ℝ} {h : ℂ → ℂ} {w₀ : ℂ}
    (hcont : ContinuousOn h {t : ℂ | ρ ≤ ‖t‖ ∧ ‖t‖ ≤ σ})
    (hne : ∀ t : ℂ, ρ ≤ ‖t‖ → ‖t‖ ≤ σ → h t ≠ w₀) :
    ∀ᶠ w in 𝓝 w₀, ∀ t : ℂ, ρ ≤ ‖t‖ → ‖t‖ ≤ σ → h t ≠ w := by
  set A : Set ℂ := {t : ℂ | ρ ≤ ‖t‖ ∧ ‖t‖ ≤ σ} with hA
  have hAc : IsCompact A := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have h1 : IsClosed {t : ℂ | ρ ≤ ‖t‖} := isClosed_le continuous_const continuous_norm
      have h2 : IsClosed {t : ℂ | ‖t‖ ≤ σ} := isClosed_le continuous_norm continuous_const
      exact h1.inter h2
    · refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨σ, fun t ht => ?_⟩
      simpa [Complex.dist_eq] using ht.2
  have hsub : ContinuousOn (fun t => h t - w₀) A := hcont.sub continuousOn_const
  have hne' : ∀ t ∈ A, h t - w₀ ≠ 0 := fun t ht => sub_ne_zero.mpr (hne t ht.1 ht.2)
  obtain ⟨m, hm, hlb⟩ := exists_pos_forall_le_norm hAc hsub hne'
  filter_upwards [Metric.ball_mem_nhds w₀ hm] with w hw t ht1 ht2 hval
  have hmem : t ∈ A := ⟨ht1, ht2⟩
  have h1 : ‖h t - w₀‖ < m := by
    rw [hval, ← dist_eq_norm]
    exact Metric.mem_ball.mp hw
  exact absurd (hlb t hmem) (not_le.mpr h1)

/-- **Every solution inside the outer disk is already inside the inner one**, for every level near
one whose solutions avoid the annulus. -/
theorem eventually_modulus_gap {ρ σ : ℝ} {h : ℂ → ℂ} {w₀ : ℂ}
    (hcont : ContinuousOn h {t : ℂ | ρ ≤ ‖t‖ ∧ ‖t‖ ≤ σ})
    (hne : ∀ t : ℂ, ρ ≤ ‖t‖ → ‖t‖ ≤ σ → h t ≠ w₀) :
    ∀ᶠ w in 𝓝 w₀, ∀ t : ℂ, ‖t‖ ≤ σ → h t = w → ‖t‖ < ρ := by
  filter_upwards [eventually_annulus_solution_free hcont hne] with w hw t ht hval
  by_contra hge
  exact hw t (not_lt.mp hge) ht hval

/-- **The gap and the count together.**  Near `w₀` the inner disk carries the same number of
solutions and the annulus carries none, so on the ordered moduli `s_m < ρ` and `σ < s_{m+1}`. -/
theorem eventually_gap_and_count {ρ σ : ℝ} (hρ : 0 < ρ) (hρσ : ρ ≤ σ) {h : ℂ → ℂ} {w₀ : ℂ}
    (hh : AnalyticOnNhd ℂ h (Metric.closedBall 0 ρ))
    (hcont : ContinuousOn h {t : ℂ | ρ ≤ ‖t‖ ∧ ‖t‖ ≤ σ})
    (hne : ∀ t : ℂ, ρ ≤ ‖t‖ → ‖t‖ ≤ σ → h t ≠ w₀)
    {m : ℕ} {a : ℕ → ℂ} {G : ℂ → ℂ}
    (hfac : FactoredOn (fun t => h t - w₀) 0 ρ m a G) :
    ∀ᶠ w in 𝓝 w₀,
      (∃ (a' : ℕ → ℂ) (G' : ℂ → ℂ), FactoredOn (fun t => h t - w) 0 ρ m a' G') ∧
      (∀ t : ℂ, ‖t‖ ≤ σ → h t = w → ‖t‖ < ρ) := by
  have hsph : ∀ t ∈ Metric.sphere (0 : ℂ) ρ, h t - w₀ ≠ 0 := by
    intro t ht
    have hnorm : ‖t‖ = ρ := by simpa [Complex.dist_eq] using ht
    exact sub_ne_zero.mpr (hne t hnorm.ge (hnorm.le.trans hρσ))
  filter_upwards [eventually_factoredOn_sub_const hρ hh hsph hfac,
    eventually_modulus_gap hcont hne] with w h1 h2
  exact ⟨h1, h2⟩

/-- **The ratio of an inner to an outer modulus stays below `ρ/σ`.**  This is `eq:bulk-gap` at one
parameter, with the bound produced by the annulus rather than assumed. -/
theorem eventually_modulus_ratio_lt {ρ σ : ℝ} (hρ : 0 < ρ) (hρσ : ρ ≤ σ) {h : ℂ → ℂ} {w₀ : ℂ}
    (hcont : ContinuousOn h {t : ℂ | ρ ≤ ‖t‖ ∧ ‖t‖ ≤ σ})
    (hne : ∀ t : ℂ, ρ ≤ ‖t‖ → ‖t‖ ≤ σ → h t ≠ w₀) :
    ∀ᶠ w in 𝓝 w₀, ∀ t t' : ℂ, h t = w → h t' = w → ‖t‖ ≤ σ → σ < ‖t'‖ →
      ‖t‖ / ‖t'‖ < ρ / σ := by
  filter_upwards [eventually_modulus_gap hcont hne] with w hw t t' hval _ ht ht'
  have hσ : 0 < σ := lt_of_lt_of_le hρ hρσ
  have ht'0 : 0 < ‖t'‖ := lt_trans hσ ht'
  have hlt : ‖t‖ < ρ := hw t ht hval
  calc ‖t‖ / ‖t'‖ < ρ / ‖t'‖ := by gcongr
    _ < ρ / σ := by gcongr

/-! ### The pointwise gap supplies the annulus -/

/-- **Radii separating two consecutive moduli.**  Where a zero count has no node of modulus
strictly between `u` and `v`, the annulus on the middle third of `[u, v]` carries no solution at
all: every solution in the disk is a node.  This is what turns `RankPlacement`'s pointwise gap
`s_{k-1} < s_k` into the hypothesis the stability lemmas want. -/
theorem exists_annulus_solution_free {R' : ℝ} {h : ℂ → ℂ} {w₀ : ℂ} {k : ℕ} {a : ℕ → ℂ} {G : ℂ → ℂ}
    (hfac : FactoredOn (fun t => h t - w₀) 0 R' k a G) {u v : ℝ} (huv : u < v) (hv : v ≤ R')
    (hnone : ∀ i : Fin k, ‖a i‖ ≤ u ∨ v ≤ ‖a i‖) :
    ∃ ρ σ : ℝ, u < ρ ∧ ρ < σ ∧ σ < v ∧ ∀ t : ℂ, ρ ≤ ‖t‖ → ‖t‖ ≤ σ → h t ≠ w₀ := by
  refine ⟨u + (v - u) / 3, u + 2 * (v - u) / 3, by linarith, by linarith, by linarith,
    fun t ht1 ht2 hval => ?_⟩
  have hball : t ∈ Metric.closedBall (0 : ℂ) R' := by
    simp only [Metric.mem_closedBall, Complex.dist_eq, sub_zero]
    linarith
  obtain ⟨i, hik, hia⟩ := (hfac.eq_zero_iff hball).mp (by
    show h t - w₀ = 0
    rw [hval, sub_self])
  have hnorm : ‖a (⟨i, hik⟩ : Fin k)‖ = ‖t‖ := by rw [show a (⟨i, hik⟩ : Fin k) = t from hia]
  rcases hnone ⟨i, hik⟩ with hle | hge
  · rw [hnorm] at hle; linarith
  · rw [hnorm] at hge; linarith

/-- **From a pointwise modulus gap to a ratio bound on a whole neighborhood of the level.**  The
gap gives radii whose annulus is solution-free, the annulus survives a small change of level, and
the resulting ratio bound `ρ/σ` is below `1`.  This is `eq:bulk-gap` locally, with the constant
produced rather than assumed. -/
theorem exists_eventually_ratio_lt {R' : ℝ} {h : ℂ → ℂ} {w₀ : ℂ} {k : ℕ} {a : ℕ → ℂ} {G : ℂ → ℂ}
    (hfac : FactoredOn (fun t => h t - w₀) 0 R' k a G)
    (hh : AnalyticOnNhd ℂ h (Metric.closedBall 0 R'))
    {u v : ℝ} (hu : 0 < u) (huv : u < v) (hv : v ≤ R')
    (hnone : ∀ i : Fin k, ‖a i‖ ≤ u ∨ v ≤ ‖a i‖) :
    ∃ ρ σ : ℝ, 0 < ρ ∧ ρ < σ ∧ ρ / σ < 1 ∧
      ∀ᶠ w in 𝓝 w₀, ∀ t t' : ℂ, h t = w → h t' = w → ‖t‖ ≤ σ → σ < ‖t'‖ →
        ‖t‖ / ‖t'‖ < ρ / σ := by
  obtain ⟨ρ, σ, hρ, hρσ, hσ, hfree⟩ := exists_annulus_solution_free hfac huv hv hnone
  have hρ0 : 0 < ρ := lt_trans hu hρ
  have hcont : ContinuousOn h {t : ℂ | ρ ≤ ‖t‖ ∧ ‖t‖ ≤ σ} := by
    refine hh.continuousOn.mono fun t ht => ?_
    simp only [Metric.mem_closedBall, Complex.dist_eq, sub_zero]
    exact le_trans ht.2 (le_trans hσ.le hv)
  exact ⟨ρ, σ, hρ0, hρσ, (div_lt_one (lt_trans hρ0 hρσ)).mpr hρσ,
    eventually_modulus_ratio_lt hρ0 hρσ.le hcont hfree⟩

/-! ### A local bound below one, on a compact set, is a uniform one -/

/-- **From local to uniform.**  If every point of a compact set has a neighborhood on which the
quantity stays below some number `< 1`, one number `< 1` works throughout: take the largest of the
finitely many produced by a subcover. -/
theorem exists_uniform_of_local_lt_one {I : Set ℝ} (hI : IsCompact I) (r : ℝ → ℝ)
    (hloc : ∀ p ∈ I, ∃ q < (1 : ℝ), ∀ᶠ p' in 𝓝 p, p' ∈ I → r p' < q) :
    ∃ q₀ < (1 : ℝ), ∀ p ∈ I, r p < q₀ := by
  classical
  choose q hq hU using hloc
  obtain ⟨t, hcover⟩ := hI.elim_nhds_subcover'
    (fun p hp => {p' | p' ∈ I → r p' < q p hp}) (fun p hp => hU p hp)
  rcases t.eq_empty_or_nonempty with hemp | hne
  · refine ⟨0, by norm_num, fun p hp => ?_⟩
    have hmem := hcover hp
    rw [hemp] at hmem
    simp at hmem
  · refine ⟨t.sup' hne fun x => q x.1 x.2, (Finset.sup'_lt_iff hne).mpr
      fun x _ => hq x.1 x.2, fun p hp => ?_⟩
    obtain ⟨x, hx, hmem⟩ := Set.mem_iUnion₂.mp (hcover hp)
    exact lt_of_lt_of_le (hmem hp) (Finset.le_sup' (f := fun x : {y // y ∈ I} => q x.1 x.2) hx)

/-! ### Axiom footprint -/

/--
info: 'ExtSinc.eventually_annulus_solution_free' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms eventually_annulus_solution_free

/--
info: 'ExtSinc.eventually_gap_and_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms eventually_gap_and_count

/--
info: 'ExtSinc.eventually_modulus_ratio_lt' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms eventually_modulus_ratio_lt

/--
info: 'ExtSinc.exists_uniform_of_local_lt_one' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms exists_uniform_of_local_lt_one

/--
info: 'ExtSinc.exists_eventually_ratio_lt' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms exists_eventually_ratio_lt

end ExtSinc
