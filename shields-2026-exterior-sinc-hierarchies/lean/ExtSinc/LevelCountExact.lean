/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.LevelCount
import ExtSinc.NestedCount

/-!
# The exact radial level count, at every radius

Formalizes `../shields-2026-exterior-sinc-hierarchies.tex`, §4 «Critical geometry and modulus
ranks» (`sec:geometry`): `thm:level-count` in full, `thm:modulus-ranks`, and
`cor:first-level-isolation`.

`LevelCount` supplies the comparisons — Rouché at an auxiliary radius, the emptiness of the
annulus between it and `R`, the boundary root and its order.  What is added here is the
*arithmetic*: `NestedCount` turns those comparisons into numbers, by restricting a factorization
to a concentric subdisk and by pinning the multiplicity of a single root.

Indices run from `0`, so the paper's `x_1 < x_2 < ⋯` is `x 0 < x 1 < ⋯` and its `j` is this
`j + 1`.  The zeros of `f` inside a circle through the `j`-th gap are `x 0, …, x j`, so the
paper's count `j` reads `j + 1` here and its `j - 1` reads `j`.

## The critical radius

Away from `R = τ_j` the count follows from `LevelCount` and one subtraction.  At `R = τ_j` it
does not: `|f(τ_j)|` is the *maximum* of `|f|` over the gap, so it exceeds `|f|` on every nearby
circle and no comparison moves the contour.  The paper deforms the level instead, tracking two
roots as `s ↑ 1`.  That deformation is carried out here at three radii at once, which is what
makes it finite:

* Rouché on `|z| = τ_j` between `f` and `f - s f(τ_j)` gives the deformed level `j + 1` roots
  inside;
* Rouché on `|z| = r`, for an `r < τ_j` above every other solution of `f(z) = f(τ_j)`, gives it
  the same count there as the limit;
* Rouché on a small disk *centered at* `τ_j` gives it exactly two roots there, because the
  limit has a double root — `eq:critical-second-sign` is what makes the order exactly two.

Those two are the real straddling roots of `exists_straddling_roots`, one inside the critical
circle and one outside.  So the annulus `r ≤ |z| < τ_j` carries exactly one root of the
deformed level, and the count at `r` is one less than the count at `τ_j`.  Nothing is tracked
and no limit is taken: three counts are compared at a single fixed `s`.

## Main results

* `ZeroCountOn` (from `NestedCount`) is the count in an *open* disk, which is what the critical
  radius needs — the interesting root sits on the boundary.
* `zeroCountOn_lpSymbol` — the zeros of `f` inside a circle through the `j`-th gap number
  `j + 1`.
* `zeroCountOn_level_lt`, `zeroCountOn_level_gt` — **`thm:level-count`** off the critical
  radius: `j` below it, `j + 1` above.
* `zeroCountOn_level_critical` — **`thm:level-count` at `R = τ_j`**: `j`.
* `exists_double_root_at_critical` — the boundary root there is exactly double.
* `modulus_ranks` — **`thm:modulus-ranks`**: the two together.
* `exists_isolating_radius`, `not_exists_isolating_radius` — **`cor:first-level-isolation`**,
  both halves.

Sorry-free.
-/

open Complex Filter Metric Set Topology

namespace ExtSinc

variable {γ : ℝ} {x : ℕ → ℝ}

/-- The level function `f - c`, for a real level `c`. -/
noncomputable def levelFn (γ : ℝ) (x : ℕ → ℝ) (c : ℝ) : ℂ → ℂ :=
  fun z => lpSymbol γ x z + -((c : ℝ) : ℂ)

theorem levelFn_eq_zero_iff (c : ℝ) (z : ℂ) :
    levelFn γ x c z = 0 ↔ lpSymbol γ x z = ((c : ℝ) : ℂ) := by
  simp only [levelFn]
  constructor
  · intro h0; linear_combination h0
  · intro h0; linear_combination h0

/-- The level `f(R)`, read as a value, is the level at the point `R`. -/
theorem levelFn_lpReal_eq_zero_iff (h : IsLPData γ x) (R : ℝ) (z : ℂ) :
    levelFn γ x (lpReal γ x R) z = 0 ↔ lpSymbol γ x z = lpSymbol γ x ((R : ℝ) : ℂ) := by
  rw [levelFn_eq_zero_iff, ofReal_lpReal h]

theorem differentiable_levelFn (h : IsLPData γ x) (c : ℝ) :
    Differentiable ℂ (levelFn γ x c) :=
  (differentiable_lpSymbol h).add_const _

theorem analyticOnNhd_levelFn (h : IsLPData γ x) (c : ℝ) (S : Set ℂ) :
    AnalyticOnNhd ℂ (levelFn γ x c) S :=
  fun z _ => (differentiable_levelFn h c).analyticAt z

theorem deriv_levelFn (c : ℝ) (z : ℂ) :
    deriv (levelFn γ x c) z = deriv (lpSymbol γ x) z :=
  deriv_add_const _

/-- The second derivative on the axis is real, exactly as the first is. -/
theorem ofReal_deriv2_lpReal (h : IsLPData γ x) (t : ℝ) :
    ((deriv (deriv (lpReal γ x)) t : ℝ) : ℂ) = deriv (deriv (lpSymbol γ x)) (t : ℂ) := by
  have hr : HasDerivAt (deriv (lpReal γ x)) (deriv (deriv (lpReal γ x)) t) t := by
    rw [(hasDerivAt_deriv_lpReal h t).deriv]
    exact hasDerivAt_deriv_lpReal h t
  have h1 : HasDerivAt (fun y : ℝ => ((deriv (lpReal γ x) y : ℝ) : ℂ))
      ((deriv (deriv (lpReal γ x)) t : ℝ) : ℂ) t := hr.ofReal_comp
  have h2 : HasDerivAt (fun y : ℝ => ((deriv (lpReal γ x) y : ℝ) : ℂ))
      (deriv (deriv (lpSymbol γ x)) (t : ℂ)) t := by
    have hc := (((differentiable_lpSymbol h).deriv) (t : ℂ)).hasDerivAt.comp_ofReal
    refine hc.congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun y => ofReal_deriv_lpReal h y
  exact h1.unique h2

/-! ### The zeros of the symbol, and their number inside a circle -/

theorem lpSymbol_eq_zero_iff (h : IsLPData γ x) (z : ℂ) :
    lpSymbol γ x z = 0 ↔ ∃ n, ((x n : ℝ) : ℂ) = z := by
  rw [lpSymbol, mul_eq_zero]
  constructor
  · rintro (hc | hc)
    · exact absurd hc (Complex.exp_ne_zero _)
    · exact (Shields.canonicalProduct_eq_zero_iff h.ne_zero h.summable_inv_norm z).mp hc
  · rintro ⟨n, hn⟩
    exact Or.inr (Shields.canonicalProduct_eq_zero _ (h.ne_zero n) hn)

/-- The symbol is nonzero on a circle whose radius sits in a gap. -/
theorem lpSymbol_ne_zero_of_norm_mem_gap (h : IsLPOrdered γ x) {j : ℕ} {σ : ℝ}
    (hσ : σ ∈ Ioo (x j) (x (j + 1))) {z : ℂ} (hz : ‖z‖ = σ) : lpSymbol γ x z ≠ 0 := by
  intro h0
  obtain ⟨n, hn⟩ := (lpSymbol_eq_zero_iff h.toIsLPData z).mp h0
  refine h.not_mem_of_mem_gap hσ n ?_
  rw [← hz, ← hn, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (h.pos n)]

/-- **The zeros inside a circle through the `j`-th gap are `x 0, …, x j`.**  Every displayed
root is one of them, each is displayed once because the zeros are simple, and the count follows
by summing over the fibers. -/
theorem zero_count_eq (h : IsLPOrdered γ x) {j : ℕ} {R : ℝ} (hR : R ∈ Ioo (x j) (x (j + 1)))
    {N : ℕ} {a : ℕ → ℂ} {G : ℂ → ℂ} (hfac : FactoredOn (lpSymbol γ x) 0 R N a G) :
    N = j + 1 := by
  classical
  set y : ℕ → ℂ := fun n => ((x n : ℝ) : ℂ) with hy
  have hnorm : ∀ n, ‖y n‖ = x n := fun n => by
    rw [hy]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (h.pos n)]
  have hyinj : Function.Injective y := by
    intro p q hpq
    simp only [hy] at hpq
    exact h.injective (by exact_mod_cast hpq)
  have hball : ∀ i < N, ‖a i‖ < R := fun i hi => by
    simpa [dist_zero_right] using Metric.mem_ball.mp (hfac.mem_ball i hi)
  have hroot : ∀ i < N, ∃ m ≤ j, y m = a i := by
    intro i hi
    obtain ⟨m, hm⟩ := (lpSymbol_eq_zero_iff h.toIsLPData (a i)).mp (hfac.root_eq_zero hi)
    refine ⟨m, ?_, hm⟩
    by_contra hcon
    push Not at hcon
    have h1 : x (j + 1) ≤ x m := h.mono.monotone hcon
    have h2 : ‖a i‖ < R := hball i hi
    rw [← hm, hnorm] at h2
    linarith [hR.2]
  set idx : ℕ → ℕ := fun i => Function.invFun y (a i) with hidx
  have hidxeq : ∀ i < N, y (idx i) = a i := by
    intro i hi
    obtain ⟨m, _, hm⟩ := hroot i hi
    exact Function.invFun_eq ⟨m, hm⟩
  have hmem : ∀ i ∈ Finset.range N, idx i ∈ Finset.range (j + 1) := by
    intro i hi
    obtain ⟨m, hmj, hm⟩ := hroot i (Finset.mem_range.mp hi)
    have heq : idx i = m := hyinj ((hidxeq i (Finset.mem_range.mp hi)).trans hm.symm)
    rw [Finset.mem_range]
    omega
  have hone : ∀ m ∈ Finset.range (j + 1),
      ((Finset.range N).filter fun i => idx i = m).card = 1 := by
    intro m hm
    have hmj : m ≤ j := by have := Finset.mem_range.mp hm; omega
    have heqset : ((Finset.range N).filter fun i => idx i = m)
        = ((Finset.range N).filter fun i => a i = y m) := by
      refine Finset.filter_congr fun i hi => ?_
      constructor
      · intro hh
        rw [← hidxeq i (Finset.mem_range.mp hi), hh]
      · intro hh
        exact hyinj ((hidxeq i (Finset.mem_range.mp hi)).trans hh)
    rw [heqset]
    have hmemball : y m ∈ Metric.closedBall (0 : ℂ) R := by
      rw [Metric.mem_closedBall, dist_zero_right, hnorm]
      exact le_of_lt (lt_of_le_of_lt (h.mono.monotone hmj) hR.1)
    exact hfac.count_eq_one_of_deriv_ne_zero hmemball
      ((lpSymbol_eq_zero_iff h.toIsLPData _).mpr ⟨m, rfl⟩) (deriv_lpSymbol_ne_zero_at_root h m)
  rw [← Finset.card_range N, Finset.card_eq_sum_card_fiberwise hmem,
    Finset.sum_congr rfl hone]
  simp

/-- **The zero count inside a circle through the `j`-th gap.** -/
theorem zeroCountOn_lpSymbol (h : IsLPOrdered γ x) {j : ℕ} {R : ℝ}
    (hR : R ∈ Ioo (x j) (x (j + 1))) : ZeroCountOn (lpSymbol γ x) R (j + 1) := by
  set r := (x j + R) / 2 with hrdef
  have hr1 : x j < r := by rw [hrdef]; linarith [hR.1]
  have hr2 : r < R := by rw [hrdef]; linarith [hR.1]
  have hrpos : 0 < r := lt_trans (h.pos j) hr1
  have hrgap : r ∈ Ioo (x j) (x (j + 1)) := ⟨hr1, lt_trans hr2 hR.2⟩
  obtain ⟨N, a, G, hfac⟩ := exists_factoredOn hrpos (analyticOnNhd_lpSymbol h.toIsLPData _)
    (fun z hz => lpSymbol_ne_zero_of_norm_mem_gap h hrgap
      (by rw [mem_sphere_iff_norm, sub_zero] at hz; exact hz))
  rw [zero_count_eq h hrgap hfac] at hfac
  refine ⟨r, a, G, hrpos, hr2, hfac, fun z hz1 hz2 h0 => ?_⟩
  obtain ⟨n, hn⟩ := (lpSymbol_eq_zero_iff h.toIsLPData z).mp h0
  have hxn : x n = ‖z‖ := by
    rw [← hn, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (h.pos n)]
  have hjn : j < n := by
    by_contra hcon
    have := h.mono.monotone (not_lt.mp hcon)
    rw [hxn] at this
    linarith
  have := h.mono.monotone (Nat.succ_le_of_lt hjn)
  rw [hxn] at this
  linarith [hR.2]

/-! ### The count above the critical radius

Rouché at an auxiliary radius `r ∈ (τ_j, R)` already delivers the count, because the annulus
`r ≤ |z| < R` is empty of solutions. -/

/-- **Paper §4 `thm:level-count`, above the critical radius.** -/
theorem zeroCountOn_level_gt (h : IsLPOrdered γ x) {j : ℕ} {τ : ℝ} (hg : GapCritical γ x j τ)
    {R : ℝ} (hR : R ∈ Ioo τ (x (j + 1))) :
    ZeroCountOn (levelFn γ x (lpReal γ x R)) R (j + 1) := by
  set r := (τ + R) / 2 with hrdef
  have hr1 : τ < r := by rw [hrdef]; linarith [hR.1]
  have hr2 : r < R := by rw [hrdef]; linarith [hR.1]
  have hrpos : 0 < r := lt_trans (lt_trans (h.pos j) hg.mem.1) hr1
  have hrgap : r ∈ Ioo (x j) (x (j + 1)) := ⟨lt_trans hg.mem.1 hr1, lt_trans hr2 hR.2⟩
  obtain ⟨n, a, a', G, G', hfa, hfb⟩ := exists_level_count_upper h hg hR ⟨hr1, hr2⟩
  rw [zero_count_eq h hrgap hfa] at hfb
  refine ⟨r, a', G', hrpos, hr2, hfb.congr (fun z => rfl), fun z hz1 hz2 h0 => ?_⟩
  exact no_level_in_annulus_upper h hg hR ⟨hr1, hr2⟩ hz1 hz2
    ((levelFn_lpReal_eq_zero_iff h.toIsLPData _ z).mp h0)

/-! ### The count below the critical radius

Here the auxiliary radius sits *above* `R`, so the factorization it produces carries one root
too many: the boundary root `z = R`, which is simple.  Restricting to a radius below `R` drops
exactly that one. -/

/-- **Paper §4 `thm:level-count`, below the critical radius.** -/
theorem zeroCountOn_level_lt (h : IsLPOrdered γ x) {j : ℕ} {τ : ℝ} (hg : GapCritical γ x j τ)
    {R : ℝ} (hR : R ∈ Ioo (x j) τ) :
    ZeroCountOn (levelFn γ x (lpReal γ x R)) R j := by
  classical
  have hRpos : 0 < R := lt_trans (h.pos j) hR.1
  obtain ⟨N, a, a', G, G', hfa, hfb'⟩ := exists_level_count_lower h hg hR ⟨hR.2, le_rfl⟩
  have hfb : FactoredOn (levelFn γ x (lpReal γ x R)) 0 τ N a' G' := hfb'.congr (fun z => rfl)
  have hN : N = j + 1 := zero_count_eq h hg.mem hfa
  obtain ⟨r, hrpos, hrR, hrmax⟩ := exists_radius_below hfb hRpos
  have hballnorm : ∀ i < N, ‖a' i‖ < τ := fun i hi => by
    simpa [dist_zero_right] using Metric.mem_ball.mp (hfb.mem_ball i hi)
  have hdich : ∀ i < N, ¬ (‖a' i‖ < r) → a' i = ((R : ℝ) : ℂ) := by
    intro i hi hlt
    have hge : R ≤ ‖a' i‖ := by
      by_contra hcon
      exact hlt (hrmax i hi (not_le.mp hcon))
    rcases eq_or_lt_of_le hge with heq | hgt
    · exact eq_of_level_on_sphere h.toIsLPData hRpos heq.symm
        ((levelFn_lpReal_eq_zero_iff h.toIsLPData _ _).mp (hfb.root_eq_zero hi))
    · exact absurd ((levelFn_lpReal_eq_zero_iff h.toIsLPData _ _).mp (hfb.root_eq_zero hi))
        (no_level_in_annulus_lower h hg hR ⟨hR.2, le_rfl⟩ hgt (hballnorm i hi).le)
  have hRmem : ((R : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) τ := by
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hRpos]
    exact hR.2.le
  have hcount1 : ((Finset.range N).filter fun i => a' i = ((R : ℝ) : ℂ)).card = 1 := by
    refine hfb.count_eq_one_of_deriv_ne_zero hRmem
      ((levelFn_lpReal_eq_zero_iff h.toIsLPData _ _).mpr rfl) ?_
    rw [deriv_levelFn, ← ofReal_deriv_lpReal h.toIsLPData R, Ne,
      Complex.ofReal_eq_zero]
    exact level_simple_at_radius h hg ⟨hR.1, lt_trans hR.2 hg.mem.2⟩ (ne_of_lt hR.2)
  have hsetseq : ((Finset.range N).filter fun i => ¬ (‖a' i - 0‖ < r))
      = ((Finset.range N).filter fun i => a' i = ((R : ℝ) : ℂ)) := by
    refine Finset.filter_congr fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [sub_zero]
    refine ⟨hdich i hi', fun hh => ?_⟩
    rw [hh, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRpos]
    exact not_lt.mpr hrR.le
  have hne : ∀ i < N, ‖a' i - 0‖ ≠ r := by
    intro i hi heq
    rw [sub_zero] at heq
    have h1 : ¬ (‖a' i‖ < r) := by rw [heq]; exact lt_irrefl r
    have h2 := hdich i hi h1
    rw [h2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRpos] at heq
    linarith
  have hres := hfb.restrict (le_of_lt (lt_trans hrR hR.2)) hne
  have hsplit : ((Finset.range N).filter fun i => ‖a' i - 0‖ < r).card
      + ((Finset.range N).filter fun i => ¬ (‖a' i - 0‖ < r)).card = N := by
    have hc := Finset.card_filter_add_card_filter_not (s := Finset.range N)
      (fun i => ‖a' i - 0‖ < r)
    rwa [Finset.card_range] at hc
  rw [hsetseq, hcount1] at hsplit
  have hm : ((Finset.range N).filter fun i => ‖a' i - 0‖ < r).card = j := by omega
  rw [hm] at hres
  refine ⟨r, _, _, hrpos, hrR, hres, fun z hz1 hz2 h0 => ?_⟩
  have hzmem : z ∈ Metric.closedBall (0 : ℂ) τ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_lt (lt_trans hz2 hR.2)
  obtain ⟨i, hi, hiz⟩ := (hfb.eq_zero_iff hzmem).mp h0
  rw [← hiz] at hz1 hz2
  exact absurd hz1 (not_le.mpr (hrmax i hi hz2))

/-! ### The geometry at the critical radius

Three constants, chosen once: a radius `r` below `τ_j` that clears every other solution of
`f(z) = f(τ_j)`, a disk about `τ_j` carrying no other solution, and the cofactor `K` of the
double root.  The order is exactly two because `eq:critical-second-sign` says `f''(τ_j) ≠ 0`,
and `dslope` divides the two factors out without leaving the analytic class. -/

/-- The local data at the critical radius. -/
theorem exists_critical_data (h : IsLPOrdered γ x) {j : ℕ} {τ : ℝ} (hg : GapCritical γ x j τ) :
    ∃ (r ε : ℝ) (K : ℂ → ℂ), x j < r ∧ r < τ ∧ 0 < ε ∧ ε < τ - r ∧ τ + ε < x (j + 1) ∧
      (∀ z, r ≤ ‖z‖ → ‖z‖ < τ → levelFn γ x (lpReal γ x τ) z ≠ 0) ∧
      FactoredOn (levelFn γ x (lpReal γ x τ)) ((τ : ℝ) : ℂ) ε 2 (fun _ => ((τ : ℝ) : ℂ)) K := by
  classical
  set F := levelFn γ x (lpReal γ x τ) with hFdef
  have hFdiff : Differentiable ℂ F := differentiable_levelFn h.toIsLPData _
  have hτpos : 0 < τ := lt_trans (h.pos j) hg.mem.1
  have hFxj : F ((x j : ℝ) : ℂ) ≠ 0 := by
    rw [hFdef, levelFn, (lpSymbol_eq_zero_iff h.toIsLPData _).mpr ⟨j, rfl⟩, zero_add,
      neg_ne_zero, Ne, Complex.ofReal_eq_zero]
    exact lpReal_ne_zero h.toIsLPData (h.not_mem_of_mem_gap hg.mem)
  have hfin : {z ∈ Metric.closedBall (0 : ℂ) τ | F z = 0}.Finite :=
    finite_zeros_of_entire hFdiff hFxj
  -- ### the radius `r`
  set S : Finset ℝ := insert (x j)
    ((hfin.toFinset.filter fun z => z ≠ ((τ : ℝ) : ℂ)).image fun z => ‖z‖) with hSdef
  have hSne : S.Nonempty := ⟨x j, Finset.mem_insert_self _ _⟩
  set M := S.max' hSne with hMdef
  have hMlt : M < τ := by
    refine (Finset.max'_lt_iff S hSne).mpr fun w hw => ?_
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact hg.mem.1
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz
      have hz1' := hfin.mem_toFinset.mp hz1
      have hle : ‖z‖ ≤ τ := by
        simpa [dist_zero_right] using Metric.mem_closedBall.mp hz1'.1
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact absurd (eq_of_level_on_sphere h.toIsLPData hτpos heq
          ((levelFn_lpReal_eq_zero_iff h.toIsLPData _ _).mp hz1'.2)) hz2
      · exact hlt
  have hMge : x j ≤ M := S.le_max' _ (Finset.mem_insert_self _ _)
  set r := (M + τ) / 2 with hrdef
  have hrxj : x j < r := by rw [hrdef]; linarith
  have hrτ : r < τ := by rw [hrdef]; linarith
  have hMr : M < r := by rw [hrdef]; linarith
  have hann : ∀ z, r ≤ ‖z‖ → ‖z‖ < τ → F z ≠ 0 := by
    intro z hz1 hz2 h0
    have hzmem : z ∈ {z ∈ Metric.closedBall (0 : ℂ) τ | F z = 0} :=
      ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hz2.le, h0⟩
    have hzne : z ≠ ((τ : ℝ) : ℂ) := by
      intro hh
      rw [hh, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτpos] at hz2
      exact lt_irrefl _ hz2
    have hle : ‖z‖ ≤ M := S.le_max' _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hzmem, hzne⟩)))
    linarith
  -- ### the punctured disk about `τ`
  have hFxjuniv : AnalyticOnNhd ℂ F Set.univ := fun z _ => hFdiff.analyticAt z
  have hev : ∀ᶠ z in 𝓝[≠] ((τ : ℝ) : ℂ), F z ≠ 0 := by
    rcases (hFdiff.analyticAt ((τ : ℝ) : ℂ)).eventually_eq_zero_or_eventually_ne_zero with
      hbad | hgood
    · exact absurd (hFxjuniv.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (mem_univ _) hbad (mem_univ _)) hFxj
    · exact hgood
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε₀, hε₀pos, hε₀⟩ := hev
  -- ### the double root
  have hFτ : F ((τ : ℝ) : ℂ) = 0 := (levelFn_lpReal_eq_zero_iff h.toIsLPData _ _).mpr rfl
  have hderivFτ : deriv F ((τ : ℝ) : ℂ) = 0 := by
    rw [hFdef, deriv_levelFn, ← ofReal_deriv_lpReal h.toIsLPData τ, hg.crit,
      Complex.ofReal_zero]
  set F₁ := dslope F ((τ : ℝ) : ℂ) with hF₁def
  set K := dslope F₁ ((τ : ℝ) : ℂ) with hKdef
  have hF₁anal : ∀ z, AnalyticAt ℂ F₁ z := fun z =>
    analyticAt_dslope (hFdiff.analyticAt _) (hFdiff.analyticAt z)
  have hKanal : ∀ z, AnalyticAt ℂ K z := fun z => analyticAt_dslope (hF₁anal _) (hF₁anal z)
  have hKdiff : Differentiable ℂ K := fun z => (hKanal z).differentiableAt
  have hFK : ∀ z, F z = (z - ((τ : ℝ) : ℂ)) ^ 2 * K z := by
    intro z
    have h1 : (z - ((τ : ℝ) : ℂ)) • F₁ z = F z - F ((τ : ℝ) : ℂ) := sub_smul_dslope F _ z
    have h2 : (z - ((τ : ℝ) : ℂ)) • K z = F₁ z - F₁ ((τ : ℝ) : ℂ) := sub_smul_dslope F₁ _ z
    have hF₁τ : F₁ ((τ : ℝ) : ℂ) = 0 := by rw [hF₁def, dslope_same]; exact hderivFτ
    rw [hFτ, sub_zero, smul_eq_mul] at h1
    rw [hF₁τ, sub_zero, smul_eq_mul] at h2
    rw [← h1, ← h2]
    ring
  have hderivF : deriv F = fun z : ℂ => (2 : ℂ) * (z - ((τ : ℝ) : ℂ)) * K z
      + (z - ((τ : ℝ) : ℂ)) ^ 2 * deriv K z := by
    funext z
    have hFfun : F = fun u : ℂ => (u - ((τ : ℝ) : ℂ)) ^ 2 * K u := funext hFK
    have hd := (((hasDerivAt_id' (x := z)).sub_const ((τ : ℝ) : ℂ)).fun_pow 2).fun_mul
      (hKdiff z).hasDerivAt
    rw [hFfun, hd.deriv]
    ring
  have hsecond : deriv (deriv F) ((τ : ℝ) : ℂ) ≠ 0 := by
    have hderivFeq : deriv F = deriv (lpSymbol γ x) :=
      funext fun z => by rw [hFdef]; exact deriv_levelFn _ z
    rw [hderivFeq, ← ofReal_deriv2_lpReal h.toIsLPData τ, Ne, Complex.ofReal_eq_zero]
    exact second_deriv_ne_zero h hg.mem hg.crit
  have hKτ : K ((τ : ℝ) : ℂ) ≠ 0 := by
    intro h0
    refine hsecond ?_
    have hA : HasDerivAt (fun z : ℂ => (2 : ℂ) * (z - ((τ : ℝ) : ℂ))) ((2 : ℂ) * 1)
        ((τ : ℝ) : ℂ) := ((hasDerivAt_id' (x := ((τ : ℝ) : ℂ))).sub_const _).const_mul (2 : ℂ)
    have hB := hA.fun_mul (hKdiff _).hasDerivAt
    have hC := ((hasDerivAt_id' (x := ((τ : ℝ) : ℂ))).sub_const ((τ : ℝ) : ℂ)).fun_pow 2
    have hD := hC.fun_mul ((hKdiff.deriv) _).hasDerivAt
    rw [hderivF, (hB.fun_add hD).deriv, h0]
    simp
  -- ### the radius `ε`
  set ε := min (ε₀ / 2) (min ((τ - r) / 2) ((x (j + 1) - τ) / 2)) with hεdef
  have hgap2 : 0 < x (j + 1) - τ := by linarith [hg.mem.2]
  have hεpos : 0 < ε := by
    rw [hεdef]
    exact lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hεε₀ : ε < ε₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hετr : ε < τ - r :=
    lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith)
  have hεgap : τ + ε < x (j + 1) := by
    have : ε ≤ (x (j + 1) - τ) / 2 :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  refine ⟨r, ε, K, hrxj, hrτ, hεpos, hετr, hεgap, hann, ?_, fun z _ => hKanal z, ?_, ?_⟩
  · intro i _
    simpa [dist_self] using hεpos
  · intro z hz
    rcases eq_or_ne z ((τ : ℝ) : ℂ) with rfl | hzne
    · exact hKτ
    · intro h0
      refine hε₀ (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) hεε₀) (by simpa using hzne) ?_
      rw [hFK z, h0, mul_zero]
  · intro z
    rw [hFK z, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]
    ring

/-- **Paper §4 `thm:modulus-ranks`, the double root.**  At the critical level the solution on
the critical circle is `z = τ_j` and it is exactly double. -/
theorem exists_double_root_at_critical (h : IsLPOrdered γ x) {j : ℕ} {τ : ℝ}
    (hg : GapCritical γ x j τ) :
    ∃ ε > 0, ∃ K : ℂ → ℂ, FactoredOn (levelFn γ x (lpReal γ x τ)) ((τ : ℝ) : ℂ) ε 2
      (fun _ => ((τ : ℝ) : ℂ)) K := by
  obtain ⟨r, ε, K, -, -, hεpos, -, -, -, hfac⟩ := exists_critical_data h hg
  exact ⟨ε, hεpos, K, hfac⟩

/-! ### The count at the critical radius -/

/-- **Paper §4 `thm:level-count` at `R = τ_j`.**  Exactly `j` solutions of `f(z) = f(τ_j)` lie
in `|z| < τ_j` — the paper's `j - 1`, in its one-based indexing. -/
theorem zeroCountOn_level_critical (h : IsLPOrdered γ x) {j : ℕ} {τ : ℝ}
    (hg : GapCritical γ x j τ) : ZeroCountOn (levelFn γ x (lpReal γ x τ)) τ j := by
  classical
  obtain ⟨r, ε, K, hrxj, hrτ, hεpos, hετr, hεgap, hann, hfac2⟩ := exists_critical_data h hg
  set F := levelFn γ x (lpReal γ x τ) with hFdef
  set L : ℂ := ((lpReal γ x τ : ℝ) : ℂ) with hLdef
  have hτpos : 0 < τ := lt_trans (h.pos j) hg.mem.1
  have hrpos : 0 < r := lt_trans (h.pos j) hrxj
  have hFdiff : Differentiable ℂ F := differentiable_levelFn h.toIsLPData _
  have hLreal : lpReal γ x τ ≠ 0 := lpReal_ne_zero h.toIsLPData (h.not_mem_of_mem_gap hg.mem)
  have hLnorm : ‖L‖ = |lpReal γ x τ| := by
    rw [hLdef, Complex.norm_real, Real.norm_eq_abs]
  have hLpos : 0 < ‖L‖ := by rw [hLnorm]; exact abs_pos.mpr hLreal
  have hτabs : 0 < |lpReal γ x τ| := by rw [← hLnorm]; exact hLpos
  -- `F` near the critical point, from the double-root factorization
  have hFball : ∀ z ∈ Metric.closedBall ((τ : ℝ) : ℂ) ε, z ≠ ((τ : ℝ) : ℂ) → F z ≠ 0 := by
    intro z hz hzne h0
    have := hfac2.eq z
    rw [h0, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero] at this
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (sub_ne_zero.mpr hzne))
      (sub_ne_zero.mpr hzne)) (hfac2.ne_zero z hz)) this.symm
  -- ### the modulus floor off the critical disk
  set A : Set ℂ :=
    (Metric.closedBall (0 : ℂ) τ \ Metric.ball (0 : ℂ) r) \ Metric.ball ((τ : ℝ) : ℂ) ε with hAdef
  have hAmem : ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ ≤ τ → ε ≤ ‖z - ((τ : ℝ) : ℂ)‖ → z ∈ A := by
    intro z h1 h2 h3
    exact ⟨⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact h2,
      by rw [Metric.mem_ball, dist_zero_right]; exact not_lt.mpr h1⟩,
      by rw [Metric.mem_ball, dist_eq_norm]; exact not_lt.mpr h3⟩
  have hAcpt : IsCompact A :=
    ((isCompact_closedBall _ _).diff Metric.isOpen_ball).diff Metric.isOpen_ball
  have hAne : A.Nonempty := by
    refine ⟨((r : ℝ) : ℂ), hAmem _ ?_ ?_ ?_⟩
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos]
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos]; exact hrτ.le
    · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
      linarith
  have hAF : ∀ z ∈ A, F z ≠ 0 := by
    rintro z ⟨⟨h1, h2⟩, h3⟩
    have hr' : r ≤ ‖z‖ := by
      rw [Metric.mem_ball, dist_zero_right, not_lt] at h2; exact h2
    have hτ' : ‖z‖ ≤ τ := by rw [Metric.mem_closedBall, dist_zero_right] at h1; exact h1
    have hε' : ε ≤ ‖z - ((τ : ℝ) : ℂ)‖ := by
      rw [Metric.mem_ball, dist_eq_norm, not_lt] at h3; exact h3
    rcases eq_or_lt_of_le hτ' with heq | hlt
    · intro h0
      have := eq_of_level_on_sphere h.toIsLPData hτpos heq
        ((levelFn_lpReal_eq_zero_iff h.toIsLPData _ _).mp h0)
      rw [this, sub_self, norm_zero] at hε'
      linarith
    · exact hann z hr' hlt
  obtain ⟨z₀, hz₀A, hz₀min⟩ := hAcpt.exists_isMinOn hAne
    hFdiff.continuous.norm.continuousOn
  set δ := ‖F z₀‖ with hδdef
  have hδpos : 0 < δ := norm_pos_iff.mpr (hAF z₀ hz₀A)
  have hδle : ∀ z ∈ A, δ ≤ ‖F z‖ := fun z hz => isMinOn_iff.mp hz₀min z hz
  -- ### the modulus floor on the critical circle
  have hScpt : IsCompact (Metric.sphere ((τ : ℝ) : ℂ) ε) := isCompact_sphere _ _
  have hSne : (Metric.sphere ((τ : ℝ) : ℂ) ε).Nonempty := by
    refine ⟨((τ : ℝ) : ℂ) + ((ε : ℝ) : ℂ), ?_⟩
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hεpos]
  obtain ⟨w₀, hw₀S, hw₀min⟩ := hScpt.exists_isMinOn hSne
    hFdiff.continuous.norm.continuousOn
  have hw₀ne : F w₀ ≠ 0 := by
    refine hFball w₀ (Metric.sphere_subset_closedBall hw₀S) ?_
    intro hh
    rw [hh, Metric.mem_sphere, dist_self] at hw₀S
    exact absurd hw₀S.symm (ne_of_gt hεpos)
  set δ₂ := ‖F w₀‖ with hδ₂def
  have hδ₂pos : 0 < δ₂ := norm_pos_iff.mpr hw₀ne
  have hδ₂le : ∀ z ∈ Metric.sphere ((τ : ℝ) : ℂ) ε, δ₂ ≤ ‖F z‖ :=
    fun z hz => isMinOn_iff.mp hw₀min z hz
  set δ₀ := min δ δ₂ with hδ₀def
  have hδ₀pos : 0 < δ₀ := lt_min hδpos hδ₂pos
  -- ### the deformation parameter
  have hτmε : x j < τ - ε := by linarith
  have hc₂ : |lpReal γ x (τ - ε)| < |lpReal γ x τ| :=
    abs_lpReal_lt_left h hg ⟨hτmε.le, by linarith⟩ ⟨hg.mem.1.le, le_rfl⟩ (by linarith)
  have hc₃ : |lpReal γ x (τ + ε)| < |lpReal γ x τ| :=
    abs_lpReal_lt_right h hg ⟨le_rfl, hg.mem.2.le⟩ ⟨by linarith, hεgap.le⟩ (by linarith)
  set c := max 0 (max (1 - δ₀ / ‖L‖)
    (max (|lpReal γ x (τ - ε)| / |lpReal γ x τ|) (|lpReal γ x (τ + ε)| / |lpReal γ x τ|)))
    with hcdef
  have hc1 : c < 1 := by
    rw [hcdef]
    refine max_lt one_pos (max_lt ?_ (max_lt ?_ ?_))
    · have : 0 < δ₀ / ‖L‖ := div_pos hδ₀pos hLpos
      linarith
    · exact (div_lt_one hτabs).mpr hc₂
    · exact (div_lt_one hτabs).mpr hc₃
  have hc0 : 0 ≤ c := le_max_left _ _
  set s := (c + 1) / 2 with hsdef
  have hs0 : 0 < s := by rw [hsdef]; linarith
  have hs1 : s < 1 := by rw [hsdef]; linarith
  have hcs : c < s := by rw [hsdef]; linarith
  have hsδ : (1 - s) * ‖L‖ < δ₀ := by
    have h1 : 1 - δ₀ / ‖L‖ < s :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hcs
    have h2 : (1 - s) * ‖L‖ < (δ₀ / ‖L‖) * ‖L‖ := by nlinarith
    rwa [div_mul_cancel₀ _ (ne_of_gt hLpos)] at h2
  have hsminus : |lpReal γ x (τ - ε)| < s * |lpReal γ x τ| := by
    have h1 : |lpReal γ x (τ - ε)| / |lpReal γ x τ| < s :=
      lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_max_right _ _)) hcs
    rw [div_lt_iff₀ hτabs] at h1
    linarith [mul_comm s |lpReal γ x τ|]
  have hsplus : |lpReal γ x (τ + ε)| < s * |lpReal γ x τ| := by
    have h1 : |lpReal γ x (τ + ε)| / |lpReal γ x τ| < s :=
      lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
        (le_max_right _ _)) hcs
    rw [div_lt_iff₀ hτabs] at h1
    linarith [mul_comm s |lpReal γ x τ|]
  -- ### the deformed level
  set Fs : ℂ → ℂ := fun z => lpSymbol γ x z + -((s : ℂ) * L) with hFsdef
  have hFsF : ∀ z, Fs z = F z + (1 - (s : ℂ)) * L := by
    intro z
    simp only [hFsdef, hFdef, levelFn, hLdef]
    ring
  have hFsroot : ∀ w : ℂ, Fs w = 0 → ‖F w‖ = (1 - s) * ‖L‖ := by
    intro w hw
    have hFw : F w = -((1 - (s : ℂ)) * L) := by
      have := hFsF w
      rw [hw] at this
      linear_combination -this
    rw [hFw, norm_neg, norm_mul,
      show (1 - (s : ℂ)) = (((1 - s : ℝ)) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by linarith : (0 : ℝ) < 1 - s)]
  -- ### Rouché at radius `τ`
  have hFanal : ∀ S : Set ℂ, AnalyticOnNhd ℂ F S := fun S z _ => hFdiff.analyticAt z
  have hlta : ∀ z ∈ Metric.sphere (0 : ℂ) τ, ‖-((s : ℂ) * L)‖ < ‖lpSymbol γ x z‖ := by
    intro z hz
    rw [mem_sphere_iff_norm, sub_zero] at hz
    have h1 : |lpReal γ x τ| ≤ ‖lpSymbol γ x z‖ := abs_lpReal_le_norm h.toIsLPData hτpos hz
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0, hLnorm]
    nlinarith [hτabs]
  obtain ⟨N, a, a', G, G', hfa, hfbraw⟩ := rouche_of_analytic hτpos
    (analyticOnNhd_lpSymbol h.toIsLPData _)
    (fun z _ => analyticAt_const (x := z) (v := -((s : ℂ) * L))) hlta
  have hFsτ : FactoredOn Fs 0 τ N a' G' := hfbraw.congr (fun z => rfl)
  have hN : N = j + 1 := zero_count_eq h hg.mem hfa
  -- ### Rouché at radius `r`
  have hltb : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖(1 - (s : ℂ)) * L‖ < ‖F z‖ := by
    intro z hz
    rw [mem_sphere_iff_norm, sub_zero] at hz
    have hzA : z ∈ A := hAmem z hz.ge (by rw [hz]; exact hrτ.le) (by
      have h2 : ‖((τ : ℝ) : ℂ)‖ - ‖z‖ ≤ ‖((τ : ℝ) : ℂ) - z‖ := norm_sub_norm_le _ _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτpos, hz] at h2
      rw [norm_sub_rev]
      linarith)
    have h1 := hδle z hzA
    rw [norm_mul, show (1 - (s : ℂ)) = (((1 - s : ℝ)) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : (0 : ℝ) < 1 - s)]
    have h2 : δ₀ ≤ δ := min_le_left _ _
    linarith [hsδ]
  obtain ⟨m, b, b', H, H', hga, hgbraw⟩ := rouche_of_analytic hrpos (hFanal _)
    (fun z _ => analyticAt_const (x := z) (v := (1 - (s : ℂ)) * L)) hltb
  have hFsr : FactoredOn Fs 0 r m b' H' := hgbraw.congr (fun z => hFsF z)
  -- ### Rouché on the critical disk
  have hltc : ∀ z ∈ Metric.sphere ((τ : ℝ) : ℂ) ε, ‖(1 - (s : ℂ)) * L‖ < ‖F z‖ := by
    intro z hz
    have h1 := hδ₂le z hz
    rw [norm_mul, show (1 - (s : ℂ)) = (((1 - s : ℝ)) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : (0 : ℝ) < 1 - s)]
    have h2 : δ₀ ≤ δ₂ := min_le_right _ _
    linarith [hsδ]
  obtain ⟨n₂, c₀, c₁, K₀, K₁, hha, hhbraw⟩ := rouche_of_analytic hεpos (hFanal _)
    (fun z _ => analyticAt_const (x := z) (v := (1 - (s : ℂ)) * L)) hltc
  have hn₂ : 2 = n₂ := rouche hεpos (hFanal _)
    (fun z _ => analyticAt_const (x := z) (v := (1 - (s : ℂ)) * L)) hltc hfac2 hhbraw
  subst hn₂
  have hFsε : FactoredOn Fs ((τ : ℝ) : ℂ) ε 2 c₁ K₁ := hhbraw.congr (fun z => hFsF z)
  -- ### the two straddling roots
  obtain ⟨⟨tLo, htLomem, htLoval⟩, tHi, htHimem, htHival⟩ := exists_straddling_roots h hg hs0 hs1
  have hlevel : ∀ t : ℝ, lpReal γ x t = s * lpReal γ x τ → Fs ((t : ℝ) : ℂ) = 0 := by
    intro t ht
    change lpSymbol γ x ((t : ℝ) : ℂ) + -((s : ℂ) * L) = 0
    rw [← ofReal_lpReal h.toIsLPData t, ht, hLdef]
    push_cast
    ring
  have habs : ∀ t : ℝ, lpReal γ x t = s * lpReal γ x τ → |lpReal γ x t| = s * |lpReal γ x τ| := by
    intro t ht
    rw [ht, abs_mul, abs_of_pos hs0]
  have htLogt : τ - ε < tLo := by
    by_contra hcon
    push Not at hcon
    have hle : |lpReal γ x tLo| ≤ |lpReal γ x (τ - ε)| := by
      rcases eq_or_lt_of_le hcon with heq | hlt
      · rw [heq]
      · exact le_of_lt (abs_lpReal_lt_left h hg ⟨htLomem.1.le, htLomem.2.le⟩
          ⟨hτmε.le, by linarith⟩ hlt)
    rw [habs tLo htLoval] at hle
    linarith
  have htHilt : tHi < τ + ε := by
    by_contra hcon
    push Not at hcon
    have hle : |lpReal γ x tHi| ≤ |lpReal γ x (τ + ε)| := by
      rcases eq_or_lt_of_le hcon with heq | hlt
      · rw [heq]
      · exact le_of_lt (abs_lpReal_lt_right h hg ⟨by linarith, hεgap.le⟩
          ⟨htHimem.1.le, htHimem.2.le⟩ hlt)
    rw [habs tHi htHival] at hle
    linarith
  have htLopos : 0 < tLo := lt_trans (h.pos j) htLomem.1
  have htHipos : 0 < tHi := lt_trans hτpos htHimem.1
  have htLoball : ((tLo : ℝ) : ℂ) ∈ Metric.closedBall ((τ : ℝ) : ℂ) ε := by
    rw [Metric.mem_closedBall, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_neg (by linarith [htLomem.2])]
    linarith
  have htHiball : ((tHi : ℝ) : ℂ) ∈ Metric.closedBall ((τ : ℝ) : ℂ) ε := by
    rw [Metric.mem_closedBall, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by linarith [htHimem.1])]
    linarith
  have htne : ((tLo : ℝ) : ℂ) ≠ ((tHi : ℝ) : ℂ) := by
    rw [Ne, Complex.ofReal_inj]
    exact ne_of_lt (lt_trans htLomem.2 htHimem.1)
  obtain ⟨kLo, hkLolt, hkLo⟩ := (hFsε.eq_zero_iff htLoball).mp (hlevel tLo htLoval)
  obtain ⟨kHi, hkHilt, hkHi⟩ := (hFsε.eq_zero_iff htHiball).mp (hlevel tHi htHival)
  have hkne : kLo ≠ kHi := fun hh => htne (by rw [← hkLo, ← hkHi, hh])
  -- ### exactly one deformed root in the annulus
  have hout : ∀ i < N, ¬ (‖a' i - 0‖ < r) → a' i = ((tLo : ℝ) : ℂ) := by
    intro i hi hlt
    rw [sub_zero] at hlt
    have hge : r ≤ ‖a' i‖ := not_lt.mp hlt
    have hltτ : ‖a' i‖ < τ := by
      simpa [dist_zero_right] using Metric.mem_ball.mp (hFsτ.mem_ball i hi)
    have h0 : Fs (a' i) = 0 := hFsτ.root_eq_zero hi
    have hinball : a' i ∈ Metric.closedBall ((τ : ℝ) : ℂ) ε := by
      by_contra hcon
      rw [Metric.mem_closedBall, Complex.dist_eq, not_le] at hcon
      have hzA : a' i ∈ A := hAmem _ hge hltτ.le hcon.le
      have h1 := hδle _ hzA
      rw [hFsroot _ h0] at h1
      have h2 : δ₀ ≤ δ := min_le_left _ _
      linarith [hsδ]
    obtain ⟨k, hk2, hkv⟩ := (hFsε.eq_zero_iff hinball).mp h0
    have hkalt : k = kLo ∨ k = kHi := by omega
    rcases hkalt with rfl | rfl
    · rw [← hkv, hkLo]
    · exfalso
      rw [← hkv, hkHi, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htHipos] at hltτ
      linarith [htHimem.1]
  have htLomem0 : ((tLo : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) τ := by
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos htLopos]
    exact htLomem.2.le
  have hfilter2 : ((Finset.range 2).filter fun k => c₁ k = ((tLo : ℝ) : ℂ)) = {kLo} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hk2, hkv⟩
      rcases (by omega : k = kLo ∨ k = kHi) with rfl | rfl
      · rfl
      · exact absurd (hkHi.symm.trans hkv) htne.symm
    · rintro rfl
      exact ⟨hkLolt, hkLo⟩
  have hcountone : ((Finset.range N).filter fun i => ¬ (‖a' i - 0‖ < r)).card = 1 := by
    have heqset : ((Finset.range N).filter fun i => ¬ (‖a' i - 0‖ < r))
        = ((Finset.range N).filter fun i => a' i = ((tLo : ℝ) : ℂ)) := by
      refine Finset.filter_congr fun i hi => ?_
      refine ⟨hout i (Finset.mem_range.mp hi), fun hh => ?_⟩
      rw [hh, sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htLopos]
      exact not_lt.mpr (by linarith)
    rw [heqset, hFsτ.count_eq hFsε htLomem0 htLoball, hfilter2, Finset.card_singleton]
  -- ### assemble
  have hnesphere : ∀ i < N, ‖a' i - 0‖ ≠ r := by
    intro i hi heq
    rw [sub_zero] at heq
    have h1 : ¬ (‖a' i‖ < r) := by rw [heq]; exact lt_irrefl r
    have h2 := hout i hi (by rw [sub_zero]; exact h1)
    rw [h2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htLopos] at heq
    linarith
  have hres := hFsτ.restrict hrτ.le hnesphere
  have hmeq : ((Finset.range N).filter fun i => ‖a' i - 0‖ < r).card = m :=
    hres.card_eq hrpos hFsr
  have hsplit : ((Finset.range N).filter fun i => ‖a' i - 0‖ < r).card
      + ((Finset.range N).filter fun i => ¬ (‖a' i - 0‖ < r)).card = N := by
    have hc := Finset.card_filter_add_card_filter_not (s := Finset.range N)
      (fun i => ‖a' i - 0‖ < r)
    rwa [Finset.card_range] at hc
  rw [hmeq, hcountone, hN] at hsplit
  have hmj : m = j := by omega
  rw [hmj] at hga
  exact ⟨r, b, H, hrpos, hrτ, hga, hann⟩

/-- **Paper §4 `thm:modulus-ranks`.**  At the critical level exactly `j` solutions have modulus
below `τ_j` — the paper's `j - 1` — and the solution *at* `τ_j` is double, so it occupies the
next two modulus ranks.  Which side of an exterior boundary each of those two ranks falls on is
then arithmetic in `j`. -/
theorem modulus_ranks (h : IsLPOrdered γ x) {j : ℕ} {τ : ℝ} (hg : GapCritical γ x j τ) :
    ZeroCountOn (levelFn γ x (lpReal γ x τ)) τ j ∧
      ∃ ε > 0, ∃ K : ℂ → ℂ, FactoredOn (levelFn γ x (lpReal γ x τ)) ((τ : ℝ) : ℂ) ε 2
        (fun _ => ((τ : ℝ) : ℂ)) K :=
  ⟨zeroCountOn_level_critical h hg, exists_double_root_at_critical h hg⟩

/-! ### The first level is isolated, and no later one is -/

/-- **Paper §4 `cor:first-level-isolation`, first half.**  At the *first* critical point there
is an `R > τ_0` with `z = τ_0` the only solution of `f(z) = f(τ_0)` in `|z| ≤ R`.  (The paper's
`τ_1`; indices here run from `0`.) -/
theorem exists_isolating_radius (h : IsLPOrdered γ x) {τ : ℝ} (hg : GapCritical γ x 0 τ) :
    ∃ R > τ, ∀ z : ℂ, ‖z‖ ≤ R → levelFn γ x (lpReal γ x τ) z = 0 → z = ((τ : ℝ) : ℂ) := by
  classical
  set F := levelFn γ x (lpReal γ x τ) with hFdef
  have hτpos : 0 < τ := lt_trans (h.pos 0) hg.mem.1
  have hFdiff : Differentiable ℂ F := differentiable_levelFn h.toIsLPData _
  have hFx0 : F ((x 0 : ℝ) : ℂ) ≠ 0 := by
    rw [hFdef, levelFn, (lpSymbol_eq_zero_iff h.toIsLPData _).mpr ⟨0, rfl⟩, zero_add,
      neg_ne_zero, Ne, Complex.ofReal_eq_zero]
    exact lpReal_ne_zero h.toIsLPData (h.not_mem_of_mem_gap hg.mem)
  have hfin : {z ∈ Metric.closedBall (0 : ℂ) (τ + 1) | F z = 0}.Finite :=
    finite_zeros_of_entire hFdiff hFx0
  set S : Finset ℝ := insert (τ + 1)
    ((hfin.toFinset.filter fun z => τ < ‖z‖).image fun z => ‖z‖) with hSdef
  have hSne : S.Nonempty := ⟨τ + 1, Finset.mem_insert_self _ _⟩
  set M := S.min' hSne with hMdef
  have hMgt : τ < M := by
    refine (Finset.lt_min'_iff S hSne).mpr fun w hw => ?_
    rcases Finset.mem_insert.mp hw with rfl | hw
    · linarith
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      exact (Finset.mem_filter.mp hz).2
  have hMle : M ≤ τ + 1 := S.min'_le _ (Finset.mem_insert_self _ _)
  refine ⟨(τ + M) / 2, by linarith, fun z hz h0 => ?_⟩
  have hzle : ‖z‖ ≤ τ := by
    by_contra hcon
    push Not at hcon
    have hzmem : z ∈ {z ∈ Metric.closedBall (0 : ℂ) (τ + 1) | F z = 0} :=
      ⟨by rw [Metric.mem_closedBall, dist_zero_right]; linarith, h0⟩
    have : M ≤ ‖z‖ := S.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
      (Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hzmem, hcon⟩)))
    linarith
  rcases eq_or_lt_of_le hzle with heq | hlt
  · exact eq_of_level_on_sphere h.toIsLPData hτpos heq
      ((levelFn_lpReal_eq_zero_iff h.toIsLPData _ _).mp h0)
  · exfalso
    obtain ⟨r, b, H, hrpos, hrτ, hfac, hann⟩ := zeroCountOn_level_critical h hg
    rcases lt_or_ge ‖z‖ r with hlt' | hge
    · obtain ⟨i, hi, -⟩ := (hfac.eq_zero_iff
        (by rw [Metric.mem_closedBall, dist_zero_right]; exact hlt'.le)).mp h0
      omega
    · exact hann z hge hlt h0

/-- **Paper §4 `cor:first-level-isolation`, second half.**  Past the first gap no such radius
exists: the critical level already has a solution strictly inside the critical circle. -/
theorem not_exists_isolating_radius (h : IsLPOrdered γ x) {j : ℕ} (hj : 0 < j) {τ : ℝ}
    (hg : GapCritical γ x j τ) {R : ℝ} (hR : τ < R) :
    ∃ z : ℂ, ‖z‖ ≤ R ∧ levelFn γ x (lpReal γ x τ) z = 0 ∧ z ≠ ((τ : ℝ) : ℂ) := by
  obtain ⟨r, b, H, hrpos, hrτ, hfac, -⟩ := zeroCountOn_level_critical h hg
  have hjpos : 0 < j := hj
  have hb0 : ‖b 0‖ < r := by
    simpa [dist_zero_right] using Metric.mem_ball.mp (hfac.mem_ball 0 hjpos)
  refine ⟨b 0, by linarith, hfac.root_eq_zero hjpos, ?_⟩
  intro hh
  rw [hh, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (lt_trans (h.pos j) hg.mem.1)] at hb0
  linarith

/-! ### Axiom footprint -/

/-- info: 'ExtSinc.zero_count_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zero_count_eq

/-- info: 'ExtSinc.zeroCountOn_lpSymbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zeroCountOn_lpSymbol

/-- info: 'ExtSinc.zeroCountOn_level_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zeroCountOn_level_lt

/-- info: 'ExtSinc.zeroCountOn_level_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zeroCountOn_level_gt

/--
info: 'ExtSinc.exists_double_root_at_critical' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms exists_double_root_at_critical

/--
info: 'ExtSinc.zeroCountOn_level_critical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms zeroCountOn_level_critical

/-- info: 'ExtSinc.modulus_ranks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms modulus_ranks

/--
info: 'ExtSinc.exists_isolating_radius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exists_isolating_radius

/--
info: 'ExtSinc.not_exists_isolating_radius' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms not_exists_isolating_radius

end ExtSinc
