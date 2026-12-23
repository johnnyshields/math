/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.ModulusGap
import ExtSinc.LevelCountExact

/-!
# The selected cluster, and its stability in the level and in the parameter

`thm:exterior-cluster` and §9 select a cluster by a zero count and then need two things of it that
the count alone does not say: that the cluster **is** the smallest-modulus solutions, and that it
does not change when the level moves.  Both are here.

`NestedCount.ZeroCountOn F ρ n` already carries the ingredients — a factorization with `n` roots
inside a radius `r < ρ`, and no solution in the annulus `r ≤ ‖z‖ < ρ`.  So the `n` displayed roots
**exhaust** the solutions of modulus below `ρ`: a solution in the annulus is excluded outright, and
one inside `r` is a root of the factorization.  That is `Shields.ZeroCountOn.nodes_exhaust`, and it
is what "the cluster the count selects is the `k` smallest-modulus solutions" means.

The stability is `ModulusGap` applied to the two ingredients at once: the factorization survives a
small change of level by Rouché, and the annulus survives it because `h - w_0` is bounded below on
the compact annulus.  The witness radius has to be pulled in from `ρ` to some `σ < ρ` to make the
annulus compact, so the conclusion is `ZeroCountOn ... σ n` rather than at `ρ` — which is what the
statement produces rather than assumes.

Finally the paper's parametrization.  `lem:bulk-two-channel` moves the *parameter* `p`, and the
level is `w(p) = 1 - 1/p`, continuous away from the origin; so the level moves continuously and the
count does not move at all.

## Main results

* `Shields.ZeroCountOn.nodes_exhaust` — **the selected cluster is every solution below the radius**.
* `exists_eventually_zeroCountOn` — **the count and its cluster survive a small change of level**.
* `exists_eventually_zeroCountOn_param` — the same in the parameter, through `w(p) = 1 - 1/p`.
* `ZeroCountOnCl`, `eventually_zeroCountOnCl` — **a count with margin survives at its own radius**.
* `eq_of_locallyConstant` — a locally constant `ℕ`-valued function on a preconnected set is
  constant.
* `count_eq_of_isPreconnected` — **the count is the same at every parameter of a connected set**.
* `eventually_exists_root_near` — **a simple solution moves continuously with the level**.
* `exists_continuousAt_root` — **and a continuous root selection exists**, which is what the
  amplitude's continuity consumes.

Sorry-free.
-/

open Set Filter Topology

namespace ExtSinc

/-! ### The selected cluster exhausts the solutions below the radius -/

/-- **The cluster a zero count selects is every solution of modulus below the radius.**  A
solution in the annulus is excluded by the count's own zero-free clause, and one inside the
witness radius is a root of the factorization.  So the `n` displayed roots are the `n`
smallest-modulus solutions, with nothing missed. -/
theorem _root_.Shields.ZeroCountOn.nodes_exhaust {F : ℂ → ℂ} {ρ : ℝ} {n : ℕ}
    (h : ZeroCountOn F ρ n) :
    ∃ (r : ℝ) (b : ℕ → ℂ) (H : ℂ → ℂ), 0 < r ∧ r < ρ ∧ FactoredOn F 0 r n b H ∧
      (∀ i < n, ‖b i‖ < r) ∧
      ∀ z : ℂ, ‖z‖ < ρ → F z = 0 → ∃ i < n, b i = z := by
  obtain ⟨r, b, H, hr0, hrρ, hfac, hann⟩ := h
  refine ⟨r, b, H, hr0, hrρ, hfac, fun i hi => ?_, fun z hz hz0 => ?_⟩
  · simpa [dist_zero_right] using Metric.mem_ball.mp (hfac.mem_ball i hi)
  · have hlt : ‖z‖ < r := by
      by_contra hge
      exact hann z (not_lt.mp hge) hz hz0
    have hmem : z ∈ Metric.closedBall (0 : ℂ) r := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hlt.le
    exact (hfac.eq_zero_iff hmem).mp hz0

/-! ### The count survives a small change of level -/

/-- **The zero count and the cluster it selects are stable in the level.**  Rouché carries the
factorization at the witness radius, and the compact annulus above it carries no solution of any
nearby level; together they are a zero count for every level near `w₀`, at a radius the statement
produces. -/
theorem exists_eventually_zeroCountOn {h : ℂ → ℂ} {w₀ : ℂ} {ρ : ℝ} {n : ℕ}
    (hh : AnalyticOnNhd ℂ h (Metric.closedBall 0 ρ))
    (hcount : ZeroCountOn (fun z => h z - w₀) ρ n) :
    ∃ σ : ℝ, 0 < σ ∧ σ < ρ ∧
      ∀ᶠ w in 𝓝 w₀, ZeroCountOn (fun z => h z - w) σ n := by
  obtain ⟨r, b, H, hr0, hrρ, hfac, hann⟩ := hcount
  refine ⟨(r + ρ) / 2, by linarith, by linarith, ?_⟩
  set σ : ℝ := (r + ρ) / 2 with hσ
  have hrσ : r < σ := by rw [hσ]; linarith
  have hσρ : σ < ρ := by rw [hσ]; linarith
  -- The closed annulus `r ≤ ‖t‖ ≤ σ` carries no solution of the level `w₀`.
  have hne : ∀ t : ℂ, r ≤ ‖t‖ → ‖t‖ ≤ σ → h t ≠ w₀ := by
    intro t ht1 ht2 hval
    refine hann t ht1 (lt_of_le_of_lt ht2 hσρ) ?_
    change h t - w₀ = 0
    rw [hval, sub_self]
  have hsubball : {t : ℂ | r ≤ ‖t‖ ∧ ‖t‖ ≤ σ} ⊆ Metric.closedBall (0 : ℂ) ρ := by
    intro t ht
    simpa [Metric.mem_closedBall, dist_zero_right] using le_trans ht.2 hσρ.le
  have hcont : ContinuousOn h {t : ℂ | r ≤ ‖t‖ ∧ ‖t‖ ≤ σ} := hh.continuousOn.mono hsubball
  -- The factorization at the witness radius survives too.
  have hhr : AnalyticOnNhd ℂ h (Metric.closedBall 0 r) :=
    hh.mono (Metric.closedBall_subset_closedBall hrρ.le)
  have hsph : ∀ t ∈ Metric.sphere (0 : ℂ) r, h t - w₀ ≠ 0 := by
    intro t ht
    have hnorm : ‖t‖ = r := by simpa [dist_zero_right] using ht
    exact sub_ne_zero.mpr (hne t hnorm.ge (hnorm.le.trans hrσ.le))
  filter_upwards [eventually_factoredOn_sub_const hr0 hhr hsph hfac,
    eventually_annulus_solution_free hcont hne] with w h1 h2
  obtain ⟨a', G', hfac'⟩ := h1
  exact ⟨r, a', G', hr0, hrσ, hfac', fun z hz1 hz2 h0 =>
    h2 z hz1 hz2.le (sub_eq_zero.mp h0)⟩

/-! ### The paper's parametrization -/

/-- **The same in the parameter.**  The level of `lem:bulk-two-channel` is `w(p) = 1 - 1/p`,
continuous away from the origin, so a count at `p₀` is a count at every nearby `p`.  This is the
wiring from the level-set statements to the parameter the paper moves. -/
theorem exists_eventually_zeroCountOn_param {h : ℂ → ℂ} {p₀ : ℝ} (hp₀ : p₀ ≠ 0) {ρ : ℝ} {n : ℕ}
    (hh : AnalyticOnNhd ℂ h (Metric.closedBall 0 ρ))
    (hcount : ZeroCountOn (fun z => h z - ((1 - 1 / p₀ : ℝ) : ℂ)) ρ n) :
    ∃ σ : ℝ, 0 < σ ∧ σ < ρ ∧
      ∀ᶠ p in 𝓝 p₀, ZeroCountOn (fun z => h z - ((1 - 1 / p : ℝ) : ℂ)) σ n := by
  obtain ⟨σ, hσ0, hσρ, hev⟩ := exists_eventually_zeroCountOn hh hcount
  refine ⟨σ, hσ0, hσρ, ?_⟩
  have hcontp : Tendsto (fun p : ℝ => ((1 - 1 / p : ℝ) : ℂ)) (𝓝 p₀)
      (𝓝 ((1 - 1 / p₀ : ℝ) : ℂ)) := by
    refine (Complex.continuous_ofReal.tendsto _).comp ?_
    exact (continuousAt_const.sub ((continuousAt_const).div continuousAt_id hp₀))
  exact hcontp.eventually hev

/-! ### A count with margin, and constancy on a connected set of parameters -/

/-- A zero count whose zero-free annulus is **closed** at the outer radius.  The extra margin is
what makes the count survive a change of level *at its own radius* rather than at a smaller one,
which is what a fixed-radius count function needs. -/
def ZeroCountOnCl (F : ℂ → ℂ) (ρ : ℝ) (n : ℕ) : Prop :=
  ∃ (r : ℝ) (b : ℕ → ℂ) (H : ℂ → ℂ), 0 < r ∧ r < ρ ∧ FactoredOn F 0 r n b H ∧
    ∀ z, r ≤ ‖z‖ → ‖z‖ ≤ ρ → F z ≠ 0

theorem ZeroCountOnCl.toZeroCountOn {F : ℂ → ℂ} {ρ : ℝ} {n : ℕ} (h : ZeroCountOnCl F ρ n) :
    ZeroCountOn F ρ n := by
  obtain ⟨r, b, H, hr0, hrρ, hfac, hann⟩ := h
  exact ⟨r, b, H, hr0, hrρ, hfac, fun z hz1 hz2 => hann z hz1 hz2.le⟩

/-- **A count with margin survives at its own radius.**  Same two ingredients as before — Rouché
for the factorization, boundedness below on the compact annulus for the zero-free part — but the
annulus is already closed, so nothing has to be pulled in. -/
theorem eventually_zeroCountOnCl {h : ℂ → ℂ} {w₀ : ℂ} {ρ : ℝ} {n : ℕ}
    (hh : AnalyticOnNhd ℂ h (Metric.closedBall 0 ρ))
    (hcount : ZeroCountOnCl (fun z => h z - w₀) ρ n) :
    ∀ᶠ w in 𝓝 w₀, ZeroCountOnCl (fun z => h z - w) ρ n := by
  obtain ⟨r, b, H, hr0, hrρ, hfac, hann⟩ := hcount
  have hne : ∀ t : ℂ, r ≤ ‖t‖ → ‖t‖ ≤ ρ → h t ≠ w₀ := by
    intro t ht1 ht2 hval
    refine hann t ht1 ht2 ?_
    change h t - w₀ = 0
    rw [hval, sub_self]
  have hsubball : {t : ℂ | r ≤ ‖t‖ ∧ ‖t‖ ≤ ρ} ⊆ Metric.closedBall (0 : ℂ) ρ := by
    intro t ht
    simpa [Metric.mem_closedBall, dist_zero_right] using ht.2
  have hcont : ContinuousOn h {t : ℂ | r ≤ ‖t‖ ∧ ‖t‖ ≤ ρ} := hh.continuousOn.mono hsubball
  have hhr : AnalyticOnNhd ℂ h (Metric.closedBall 0 r) :=
    hh.mono (Metric.closedBall_subset_closedBall hrρ.le)
  have hsph : ∀ t ∈ Metric.sphere (0 : ℂ) r, h t - w₀ ≠ 0 := by
    intro t ht
    have hnorm : ‖t‖ = r := by simpa [dist_zero_right] using ht
    exact sub_ne_zero.mpr (hne t hnorm.ge (hnorm.le.trans hrρ.le))
  filter_upwards [eventually_factoredOn_sub_const hr0 hhr hsph hfac,
    eventually_annulus_solution_free hcont hne] with w h1 h2
  obtain ⟨a', G', hfac'⟩ := h1
  exact ⟨r, a', G', hr0, hrρ, hfac', fun z hz1 hz2 h0 => h2 z hz1 hz2 (sub_eq_zero.mp h0)⟩

/-- **A locally constant `ℕ`-valued function on a preconnected set is constant.**  The points
where it agrees with its value at `p₀`, and the points where it does not, are each covered by
their own open neighborhoods; a point in both overlaps would carry two values. -/
theorem eq_of_locallyConstant {I : Set ℝ} (hI : IsPreconnected I) (N : ℝ → ℕ)
    (hloc : ∀ p ∈ I, ∀ᶠ q in 𝓝 p, q ∈ I → N q = N p)
    {p₀ p₁ : ℝ} (h₀ : p₀ ∈ I) (h₁ : p₁ ∈ I) : N p₁ = N p₀ := by
  classical
  choose W hWsub hWopen hWmem using fun p (hp : p ∈ I) => mem_nhds_iff.mp (hloc p hp)
  set A : Set ℝ := ⋃ (p : ℝ) (hp : p ∈ I) (_ : N p = N p₀), W p hp with hA
  set B : Set ℝ := ⋃ (p : ℝ) (hp : p ∈ I) (_ : N p ≠ N p₀), W p hp with hB
  have hAopen : IsOpen A := isOpen_iUnion fun p => isOpen_iUnion fun hp =>
    isOpen_iUnion fun _ => hWopen p hp
  have hBopen : IsOpen B := isOpen_iUnion fun p => isOpen_iUnion fun hp =>
    isOpen_iUnion fun _ => hWopen p hp
  have hcover : I ⊆ A ∪ B := by
    intro p hp
    by_cases hval : N p = N p₀
    · exact Or.inl (Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hp,
        Set.mem_iUnion.mpr ⟨hval, hWmem p hp⟩⟩⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hp,
        Set.mem_iUnion.mpr ⟨hval, hWmem p hp⟩⟩⟩)
  -- Membership in either union pins the value.
  have hAval : ∀ q ∈ A, q ∈ I → N q = N p₀ := by
    intro q hq hqI
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hq
    obtain ⟨hpI, hp'⟩ := Set.mem_iUnion.mp hp
    obtain ⟨hval, hqW⟩ := Set.mem_iUnion.mp hp'
    exact (hWsub p hpI hqW hqI).trans hval
  have hBval : ∀ q ∈ B, q ∈ I → N q ≠ N p₀ := by
    intro q hq hqI
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hq
    obtain ⟨hpI, hp'⟩ := Set.mem_iUnion.mp hp
    obtain ⟨hval, hqW⟩ := Set.mem_iUnion.mp hp'
    rw [hWsub p hpI hqW hqI]
    exact hval
  have hBempty : ¬ (I ∩ B).Nonempty := by
    intro hne
    obtain ⟨q, hqI, hqA, hqB⟩ := hI A B hAopen hBopen hcover
      ⟨p₀, h₀, Set.mem_iUnion.mpr ⟨p₀, Set.mem_iUnion.mpr ⟨h₀,
        Set.mem_iUnion.mpr ⟨rfl, hWmem p₀ h₀⟩⟩⟩⟩ hne
    exact hBval q hqB hqI (hAval q hqA hqI)
  by_contra hne
  exact hBempty ⟨p₁, h₁, Set.mem_iUnion.mpr ⟨p₁, Set.mem_iUnion.mpr ⟨h₁,
    Set.mem_iUnion.mpr ⟨hne, hWmem p₁ h₁⟩⟩⟩⟩

/-- **The count is constant on a connected set of parameters.**  It is locally constant, because
a count with margin survives a small change of level and the level moves continuously with the
parameter; then connectedness does the rest.  This is the uniform-over-an-interval statement
`lem:bulk-two-channel` wants, with the interval's connectedness doing the work a finite subcover
would otherwise do. -/
theorem count_eq_of_isPreconnected {I : Set ℝ} (hI : IsPreconnected I) {ρ : ℝ}
    {h : ℂ → ℂ} {c : ℝ → ℂ} (hh : AnalyticOnNhd ℂ h (Metric.closedBall 0 ρ))
    (hc : ∀ p ∈ I, ContinuousAt c p) {N : ℝ → ℕ}
    (hcount : ∀ p ∈ I, ZeroCountOnCl (fun z => h z - c p) ρ (N p))
    {p₀ p₁ : ℝ} (h₀ : p₀ ∈ I) (h₁ : p₁ ∈ I) : N p₁ = N p₀ := by
  refine eq_of_locallyConstant hI N (fun p hp => ?_) h₀ h₁
  have hev := (hc p hp).eventually (eventually_zeroCountOnCl hh (hcount p hp))
  filter_upwards [hev] with q hq hqI
  exact ZeroCountOn.unique (hcount q hqI).toZeroCountOn hq.toZeroCountOn

/-! ### A simple solution moves continuously with the level -/

/-- **A simple solution moves continuously.**  Around a simple solution `a₀` of `h(z) = w₀` that is
the only one in a closed disk, every nearby level has exactly one solution in that disk — so the
solution is within `r` of `a₀` for every level near `w₀`, which is continuity in `ε`–`δ` form.

Rouché does it: `h - w₀` factors with the single root `a₀`, and a constant perturbation smaller
than `|h - w₀|` on the boundary circle keeps the count at one.  This is the input the amplitude's
continuity needs — `ClusterUniform.continuousOn_clusterWeight` takes the nodes as continuous data
and returns the weight's continuity, and `clusterWeight_pos` its nonvanishing. -/
theorem eventually_exists_root_near {h : ℂ → ℂ} {w₀ a₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hh : AnalyticOnNhd ℂ h (Metric.closedBall a₀ r))
    (hval : h a₀ = w₀) (hd : deriv (fun z => h z - w₀) a₀ ≠ 0)
    (hne : ∀ z ∈ Metric.closedBall a₀ r, z ≠ a₀ → h z ≠ w₀) :
    ∀ᶠ w in 𝓝 w₀, ∃ z ∈ Metric.ball a₀ r, h z = w ∧
      ∀ y ∈ Metric.closedBall a₀ r, h y = w → y = z := by
  have hf : AnalyticOnNhd ℂ (fun z => h z - w₀) (Metric.closedBall a₀ r) :=
    fun z hz => (hh z hz).sub analyticAt_const
  have hfc : (fun z => h z - w₀) a₀ = 0 := by change h a₀ - w₀ = 0; rw [hval, sub_self]
  have hne' : ∀ z ∈ Metric.closedBall a₀ r, z ≠ a₀ → (fun z => h z - w₀) z ≠ 0 := by
    intro z hz hza
    change h z - w₀ ≠ 0
    exact sub_ne_zero.mpr (hne z hz hza)
  have hfac0 := factoredOn_one_of_simple_zero hr hf hfc hd hne'
  have hsph : ∀ t ∈ Metric.sphere a₀ r, h t - w₀ ≠ 0 := by
    intro t ht
    have hdist : dist t a₀ = r := Metric.mem_sphere.mp ht
    refine sub_ne_zero.mpr (hne t (Metric.sphere_subset_closedBall ht) ?_)
    intro he
    rw [he, dist_self] at hdist
    exact hr.ne hdist
  filter_upwards [eventually_factoredOn_sub_const hr hh hsph hfac0] with w hw
  obtain ⟨a', G', hfac⟩ := hw
  refine ⟨a' 0, hfac.mem_ball 0 Nat.one_pos, ?_, ?_⟩
  · have := hfac.root_eq_zero (i := 0) Nat.one_pos
    exact sub_eq_zero.mp this
  · intro y hy hyw
    obtain ⟨j, hj, hja⟩ := (hfac.eq_zero_iff hy).mp (by show h y - w = 0; rw [hyw, sub_self])
    rw [← hja, Nat.lt_one_iff.mp hj]

/-- **A continuous root selection exists.**  Around a simple isolated solution, the unique nearby
solution, chosen for each parameter, is a function continuous at that parameter: given `ε`, the
count at radius `min ε r₀` produces a solution there, and the uniqueness at radius `r₀` forces it
to be the chosen one.

With this, `ClusterUniform.continuousOn_clusterWeight` applies to the selected nodes, and
`clusterWeight_pos` with `ClusterUniform.exists_pos_le_of_isCompact` turns that into the positive
lower bound for the amplitude on a compact set. -/
theorem exists_continuousAt_root {h : ℂ → ℂ} {c : ℝ → ℂ} {p₀ : ℝ} {a₀ : ℂ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hc : ContinuousAt c p₀)
    (hh : AnalyticOnNhd ℂ h (Metric.closedBall a₀ r₀))
    (hval : h a₀ = c p₀) (hd : deriv (fun z => h z - c p₀) a₀ ≠ 0)
    (hne : ∀ z ∈ Metric.closedBall a₀ r₀, z ≠ a₀ → h z ≠ c p₀) :
    ∃ α : ℝ → ℂ, α p₀ = a₀ ∧
      (∀ᶠ p in 𝓝 p₀, h (α p) = c p ∧ α p ∈ Metric.ball a₀ r₀) ∧ ContinuousAt α p₀ := by
  classical
  -- The unique-solution property at the outer radius, as a predicate on the parameter.
  set P : ℝ → Prop := fun p => ∃ z ∈ Metric.ball a₀ r₀, h z = c p ∧
    ∀ y ∈ Metric.closedBall a₀ r₀, h y = c p → y = z with hP
  have hPev : ∀ᶠ p in 𝓝 p₀, P p :=
    hc.eventually (eventually_exists_root_near hr₀ hh hval hd hne)
  set α : ℝ → ℂ := fun p => if hp : P p then Classical.choose hp else a₀ with hα
  have hspec : ∀ p (hp : P p), α p ∈ Metric.ball a₀ r₀ ∧ h (α p) = c p ∧
      ∀ y ∈ Metric.closedBall a₀ r₀, h y = c p → y = α p := by
    intro p hp
    simpa only [hα, dite_eq_left hp] using Classical.choose_spec hp
  have hP₀ : P p₀ := ⟨a₀, Metric.mem_ball_self hr₀, hval, fun y hy hyv => by
    by_contra hya
    exact hne y hy hya hyv⟩
  have hα₀ : α p₀ = a₀ := by
    obtain ⟨-, -, huniq⟩ := hspec p₀ hP₀
    exact (huniq a₀ (Metric.mem_closedBall_self hr₀.le) hval).symm
  refine ⟨α, hα₀, ?_, ?_⟩
  · filter_upwards [hPev] with p hp
    obtain ⟨hmem, hv, -⟩ := hspec p hp
    exact ⟨hv, hmem⟩
  · rw [ContinuousAt, hα₀, Metric.tendsto_nhds]
    intro ε hε
    set r : ℝ := min ε r₀ with hrdef
    have hrpos : 0 < r := lt_min hε hr₀
    have hrle : r ≤ r₀ := min_le_right _ _
    have hhr : AnalyticOnNhd ℂ h (Metric.closedBall a₀ r) :=
      hh.mono (Metric.closedBall_subset_closedBall hrle)
    have hner : ∀ z ∈ Metric.closedBall a₀ r, z ≠ a₀ → h z ≠ c p₀ := fun z hz =>
      hne z (Metric.closedBall_subset_closedBall hrle hz)
    have hsmall : ∀ᶠ p in 𝓝 p₀, ∃ z ∈ Metric.ball a₀ r, h z = c p ∧
        ∀ y ∈ Metric.closedBall a₀ r, h y = c p → y = z :=
      hc.eventually (eventually_exists_root_near hrpos hhr hval hd hner)
    filter_upwards [hPev, hsmall] with p hp hq
    obtain ⟨z, hzmem, hzv, -⟩ := hq
    obtain ⟨-, -, huniq⟩ := hspec p hp
    have hzα : z = α p := huniq z
      (Metric.closedBall_subset_closedBall hrle (Metric.ball_subset_closedBall hzmem)) hzv
    rw [← hzα]
    exact lt_of_lt_of_le (Metric.mem_ball.mp hzmem) (min_le_left _ _)

/-! ### Axiom footprint -/

/--
info: 'Shields.ZeroCountOn.nodes_exhaust' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Shields.ZeroCountOn.nodes_exhaust

/--
info: 'ExtSinc.exists_eventually_zeroCountOn' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms exists_eventually_zeroCountOn

/--
info: 'ExtSinc.exists_eventually_zeroCountOn_param' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms exists_eventually_zeroCountOn_param

/--
info: 'ExtSinc.eq_of_locallyConstant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms eq_of_locallyConstant

/--
info: 'ExtSinc.count_eq_of_isPreconnected' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms count_eq_of_isPreconnected

/--
info: 'ExtSinc.eventually_exists_root_near' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms eventually_exists_root_near

/--
info: 'ExtSinc.exists_continuousAt_root' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms exists_continuousAt_root

end ExtSinc
