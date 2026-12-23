/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import NewtonBoundary.SwitchingSet
import Shields.Analysis.Complex.Hurwitz
import Shields.Analysis.Complex.ZeroCountDisc

/-!
# The minimal zeros of the pencil move continuously with the parameter

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, §4 «M\"obius collapse and the
point-to-band opening» (`sec:mobius-opening`), the input `lem:mobius-quadratic-packet` calls
continuity of the ordered zero moduli of `H_p` in `p`.  `SwitchingSet` states it as the
hypothesis `hopen` of `switchingSet_eq_Icc`; this module **discharges that hypothesis**.

The whole of it rests on two facts about the pencil that are cheaper than a general
multiset-continuity theorem, and together do the same work here:

* **The pencil is affine in its parameter.**  `pencilFun_sub` is
  `H_p - H_q = (p - q)(A - C)`, so `tendstoUniformlyOn_pencilFun` needs only a bound on
  `A - C` over a compact set — no limit of functions, no normal family.
* **A nonreal zero of `H_p` is simple**, because `im_eq_zero_of_multiple_root` makes a multiple
  one real.  So at a `MinTie` parameter the two tying zeros are simple, and Hurwitz's theorem
  in the form `Shields.eventually_existsUnique_zero_of_simple_zero` tracks exactly one zero of
  `H_p` into each of two small disks, while `Shields.eventually_zero_free_of_tendstoUniformlyOn`
  keeps every other zero out of the disk of radius `R` those two sit in.

What makes the *tie* survive is not continuity but **reality of the coefficients**: for real `p`
the pencil commutes with conjugation (`pencilFun_conj`), so the tracked zero in the second disk
is the conjugate of the one in the first, and the two moduli are equal on the nose rather than
approximately.  The two hypotheses `hAconj`, `hCconj` are what that costs, and they hold for
`eq:fAC` — `Shields.numerA` and `Shields.denomC` have real parameters.

* `pencilFun_sub`, `tendstoUniformlyOn_pencilFun` — the pencil's motion in `p`.
* `pencilFun_conj` — conjugation symmetry at a real parameter.
* `deriv_pencilFun_ne_zero_of_im_ne_zero` — a nonreal zero is simple.
* `exists_radius_isolating_minTie` — a radius `R > ‖τ₁‖` inside which `τ₁` and `τ₂` are the only
  zeros of `H_{p₀}`.
* `isOpen_minTie` — **`hopen`**, the conjugate-pair set is open.

Sorry-free.
-/

namespace NewtonBoundary

namespace SwitchingSet

open Set Filter Topology

variable {A C : ℂ → ℂ}

/-! ### The pencil's motion in its parameter -/

/-- **The pencil is affine in its parameter.**  `H_p - H_q = (p - q)(A - C)`. -/
theorem pencilFun_sub (A C : ℂ → ℂ) (p q t : ℂ) :
    pencilFun A C p t - pencilFun A C q t = (p - q) * (A t - C t) := by
  simp only [pencilFun]
  ring

/-- **The pencil converges uniformly on compacts as its parameter moves.**  Affineness in `p`
makes this a bound on `A - C` and nothing more. -/
theorem tendstoUniformlyOn_pencilFun (hA : Differentiable ℂ A) (hC : Differentiable ℂ C)
    {K : Set ℂ} (hK : IsCompact K) (p₀ : ℝ) :
    TendstoUniformlyOn (fun p : ℝ => pencilFun A C (p : ℂ)) (pencilFun A C (p₀ : ℂ))
      (𝓝 p₀) K := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    ((hA.sub hC).continuous.continuousOn (s := K))
  have hM0 : (0 : ℝ) < |M| + 1 := by positivity
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hball : ∀ᶠ p in 𝓝 p₀, |p - p₀| < ε / (|M| + 1) := by
    filter_upwards [Metric.ball_mem_nhds p₀ (div_pos hε hM0)] with p hp
    rwa [Metric.mem_ball, Real.dist_eq] at hp
  filter_upwards [hball] with p hp t ht
  have hval : dist (pencilFun A C (p₀ : ℂ) t) (pencilFun A C (p : ℂ) t)
      = |p - p₀| * ‖A t - C t‖ := by
    rw [dist_eq_norm, ← neg_sub (pencilFun A C (p : ℂ) t), norm_neg,
      pencilFun_sub A C (p : ℂ) (p₀ : ℂ) t, norm_mul]
    congr 1
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hval]
  have hbd : ‖A t - C t‖ ≤ |M| + 1 := by
    have h := hM t ht
    simp only [Pi.sub_apply] at h
    linarith [le_abs_self M]
  have h1 : |p - p₀| * ‖A t - C t‖ ≤ |p - p₀| * (|M| + 1) :=
    mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
  have h2 : |p - p₀| * (|M| + 1) < ε / (|M| + 1) * (|M| + 1) :=
    mul_lt_mul_of_pos_right hp hM0
  rw [div_mul_cancel₀ ε hM0.ne'] at h2
  linarith

/-- **Conjugation symmetry at a real parameter.**  When `A` and `C` have real Taylor
coefficients, so does `H_p` for real `p`, and its zeros come in conjugate pairs. -/
theorem pencilFun_conj (hAconj : ∀ z : ℂ, A ((starRingEnd ℂ) z) = (starRingEnd ℂ) (A z))
    (hCconj : ∀ z : ℂ, C ((starRingEnd ℂ) z) = (starRingEnd ℂ) (C z)) (p : ℝ) (t : ℂ) :
    pencilFun A C (p : ℂ) ((starRingEnd ℂ) t) = (starRingEnd ℂ) (pencilFun A C (p : ℂ) t) := by
  simp only [pencilFun, hAconj, hCconj, map_add, map_mul, map_sub, map_one,
    Complex.conj_ofReal]

/-- A **nonreal** zero of `H_p` is simple: a multiple one is real. -/
theorem deriv_pencilFun_ne_zero_of_im_ne_zero (hA : Differentiable ℂ A)
    (hC : Differentiable ℂ C) (hA0 : A 0 = 1) (hC0 : C 0 = 1)
    (hcop : ∀ z : ℂ, C z = 0 → A z ≠ 0)
    (hpick : ∀ t : ℂ, t ≠ 0 → C t ≠ 0 → A t ≠ 0 →
      deriv A t * C t - A t * deriv C t = 0 → t.im = 0)
    {p : ℂ} (hp : p ≠ 0) (hp1 : p ≠ 1) {τ : ℂ} (hτ : pencilFun A C p τ = 0)
    (him : τ.im ≠ 0) : deriv (pencilFun A C p) τ ≠ 0 := fun hd =>
  him (im_eq_zero_of_multiple_root hA hC hA0 hC0 hcop hpick hp hp1 hτ hd)

/-! ### An isolating radius -/

/-- **A radius inside which the two tying zeros are the only ones.**  The zeros of `H_{p₀}` in a
compact disk are finitely many, and every one other than `τ₁`, `τ₂` has modulus above `‖τ₁‖`, so
some radius above `‖τ₁‖` separates them. -/
theorem exists_radius_isolating_minTie {p₀ : ℝ} (hA : Differentiable ℂ A)
    (hC : Differentiable ℂ C) (hA0 : A 0 = 1) (hC0 : C 0 = 1) {τ₁ τ₂ : ℂ}
    (hmin : ∀ σ : ℂ, pencilFun A C (p₀ : ℂ) σ = 0 → σ ≠ τ₁ → σ ≠ τ₂ → ‖τ₁‖ < ‖σ‖) :
    ∃ R : ℝ, ‖τ₁‖ < R ∧
      ∀ z : ℂ, ‖z‖ ≤ R → pencilFun A C (p₀ : ℂ) z = 0 → z = τ₁ ∨ z = τ₂ := by
  classical
  set H := pencilFun A C (p₀ : ℂ) with hH
  set r := ‖τ₁‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hH0 : H 0 = 1 := pencilFun_zero hA0 hC0 _
  have hHd : Differentiable ℂ H := differentiable_pencilFun hA hC _
  set Z : Set ℂ :=
    {z | z ∈ Metric.closedBall (0 : ℂ) (r + 1) ∧ H z = 0 ∧ z ≠ τ₁ ∧ z ≠ τ₂} with hZ
  have hZfin : Z.Finite := by
    refine Set.Finite.subset
      (Shields.finite_zeros_of_entire (c := (0 : ℂ)) (R := r + 1) hHd
        (w₀ := 0) (by rw [hH0]; exact one_ne_zero)) ?_
    exact fun z hz => ⟨hz.1, hz.2.1⟩
  have hmemZ : ∀ z : ℂ, ‖z‖ ≤ r + 1 → H z = 0 → z ≠ τ₁ → z ≠ τ₂ → z ∈ Z := by
    intro z hz hz0 h1 h2
    exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hz, hz0, h1, h2⟩
  rcases Z.eq_empty_or_nonempty with hempty | hne
  · refine ⟨r + 1 / 2, by linarith, fun z hz hz0 => ?_⟩
    by_contra hcon
    have h1 : z ≠ τ₁ := fun h => hcon (Or.inl h)
    have h2 : z ≠ τ₂ := fun h => hcon (Or.inr h)
    have : z ∈ Z := hmemZ z (by linarith) hz0 h1 h2
    rw [hempty] at this
    exact this
  · obtain ⟨z₀, hz₀, hzmin⟩ := Set.exists_min_image Z (fun z => ‖z‖) hZfin hne
    have hz₀ball : ‖z₀‖ ≤ r + 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hz₀.1
    have hrlt : r < ‖z₀‖ := hmin z₀ hz₀.2.1 hz₀.2.2.1 hz₀.2.2.2
    refine ⟨(r + ‖z₀‖) / 2, by linarith, fun z hz hz0 => ?_⟩
    by_contra hcon
    have h1 : z ≠ τ₁ := fun h => hcon (Or.inl h)
    have h2 : z ≠ τ₂ := fun h => hcon (Or.inr h)
    have hzr : ‖z‖ ≤ r + 1 := by
      refine le_trans hz ?_
      linarith
    have hle : ‖z₀‖ ≤ ‖z‖ := hzmin z (hmemZ z hzr hz0 h1 h2)
    linarith

/-! ### The conjugate-pair set is open -/

/-- **`hopen`: the conjugate-pair set is open.**

At a `MinTie` parameter `p₀` the two tying zeros are a nonreal conjugate pair
(`conj_pair_of_norm_eq`), hence simple (`deriv_pencilFun_ne_zero_of_im_ne_zero`), so Hurwitz
tracks exactly one zero of `H_p` into a small disk about each while no zero enters the
surrounding annulus.  Conjugation symmetry at real `p` then makes the two tracked zeros
conjugates of each other, so their moduli are equal and `p` is again a `MinTie` parameter.

`hsub` is the hypothesis `switchingSet_eq_Icc` already carries; it is what puts `p₀` away from
`0` and `1`, where the two rigidity statements do not apply. -/
theorem isOpen_minTie (hA : Differentiable ℂ A) (hC : Differentiable ℂ C)
    (hA0 : A 0 = 1) (hC0 : C 0 = 1) (hcop : ∀ z : ℂ, C z = 0 → A z ≠ 0)
    (hpick : ∀ t : ℂ, t ≠ 0 → C t ≠ 0 → A t ≠ 0 →
      deriv A t * C t - A t * deriv C t = 0 → t.im = 0)
    (hcirc : ∀ w t : ℂ, ‖w‖ = ‖t‖ → C w ≠ 0 → C t ≠ 0 → A w ≠ 0 →
      ‖A w * C t‖ = ‖A t * C w‖ → w = t ∨ w = (starRingEnd ℂ) t)
    (hAconj : ∀ z : ℂ, A ((starRingEnd ℂ) z) = (starRingEnd ℂ) (A z))
    (hCconj : ∀ z : ℂ, C ((starRingEnd ℂ) z) = (starRingEnd ℂ) (C z))
    (hsub : {p : ℝ | MinTie A C p} ⊆ Ioo 0 1) :
    IsOpen {p : ℝ | MinTie A C p} := by
  classical
  rw [isOpen_iff_mem_nhds]
  intro p₀ hp₀
  obtain ⟨hp₀0, hp₀1⟩ := hsub hp₀
  obtain ⟨τ₁, τ₂, h₁, h₂, hne, hnormeq, hmin⟩ := hp₀
  have hpC : ((p₀ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp₀0.ne'
  have hp1C : ((p₀ : ℝ) : ℂ) ≠ 1 := fun hc =>
    absurd (by exact_mod_cast hc : p₀ = (1 : ℝ)) hp₀1.ne
  obtain ⟨hconj, him₁, him₂⟩ := conj_pair_of_norm_eq hcop hcirc hpC hp1C h₁ h₂ hne hnormeq
  have hτ₂conj : τ₂ = (starRingEnd ℂ) τ₁ := by
    have h := congrArg (starRingEnd ℂ) hconj
    rw [Complex.conj_conj] at h
    exact h.symm
  -- simplicity of the two tying zeros
  have hd₁ : deriv (pencilFun A C ((p₀ : ℝ) : ℂ)) τ₁ ≠ 0 :=
    deriv_pencilFun_ne_zero_of_im_ne_zero hA hC hA0 hC0 hcop hpick hpC hp1C h₁ him₁
  have hd₂ : deriv (pencilFun A C ((p₀ : ℝ) : ℂ)) τ₂ ≠ 0 :=
    deriv_pencilFun_ne_zero_of_im_ne_zero hA hC hA0 hC0 hcop hpick hpC hp1C h₂ him₂
  -- the isolating radius and the two disk radii
  obtain ⟨R, hR, hRiso⟩ := exists_radius_isolating_minTie hA hC hA0 hC0 hmin
  set r := ‖τ₁‖ with hr
  have hdist : 0 < ‖τ₁ - τ₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  set ε := min (‖τ₁ - τ₂‖ / 3) ((R - r) / 2) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
  have hεd : 3 * ε ≤ ‖τ₁ - τ₂‖ := by
    have := min_le_left (‖τ₁ - τ₂‖ / 3) ((R - r) / 2)
    rw [← hε] at this
    linarith
  have hεR : r + ε < R := by
    have := min_le_right (‖τ₁ - τ₂‖ / 3) ((R - r) / 2)
    rw [← hε] at this
    linarith
  have hnorm₂ : ‖τ₂‖ = r := hnormeq.symm
  -- the two disks are disjoint and sit inside the isolating disk
  have hballsub : ∀ (c : ℂ), ‖c‖ = r → ∀ z ∈ Metric.closedBall c ε, ‖z‖ ≤ R := by
    intro c hc z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hbase := norm_le_norm_add_norm_sub' z c
    rw [hc] at hbase
    linarith
  have hτ₂out : τ₂ ∉ Metric.closedBall τ₁ ε := by
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    intro hc
    linarith
  have hτ₁out : τ₁ ∉ Metric.closedBall τ₂ ε := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    intro hc
    linarith
  -- the limit has no other zero on either disk
  have hne₁ : ∀ z ∈ Metric.closedBall τ₁ ε, z ≠ τ₁ →
      pencilFun A C ((p₀ : ℝ) : ℂ) z ≠ 0 := by
    intro z hz hzτ hz0
    rcases hRiso z (hballsub τ₁ hr.symm z hz) hz0 with rfl | rfl
    · exact hzτ rfl
    · exact hτ₂out hz
  have hne₂ : ∀ z ∈ Metric.closedBall τ₂ ε, z ≠ τ₂ →
      pencilFun A C ((p₀ : ℝ) : ℂ) z ≠ 0 := by
    intro z hz hzτ hz0
    rcases hRiso z (hballsub τ₂ hnorm₂ z hz) hz0 with rfl | rfl
    · exact hτ₁out hz
    · exact hzτ rfl
  -- the compact complement of the two disks inside the isolating disk
  set K : Set ℂ := Metric.closedBall (0 : ℂ) R \ (Metric.ball τ₁ ε ∪ Metric.ball τ₂ ε) with hK
  have hKcpt : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) R).diff (Metric.isOpen_ball.union Metric.isOpen_ball)
  have hKne : ∀ z ∈ K, pencilFun A C ((p₀ : ℝ) : ℂ) z ≠ 0 := by
    intro z hz hz0
    have hzR : ‖z‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hz.1
    rcases hRiso z hzR hz0 with rfl | rfl
    · exact hz.2 (Or.inl (Metric.mem_ball_self hε0))
    · exact hz.2 (Or.inr (Metric.mem_ball_self hε0))
  -- analyticity, everywhere
  have hana : ∀ q : ℂ, AnalyticOnNhd ℂ (pencilFun A C q) (Metric.closedBall τ₁ ε) :=
    fun q z _ => ((differentiable_pencilFun hA hC q).differentiableOn.analyticOnNhd
      isOpen_univ) z (mem_univ z)
  have hana₂ : ∀ q : ℂ, AnalyticOnNhd ℂ (pencilFun A C q) (Metric.closedBall τ₂ ε) :=
    fun q z _ => ((differentiable_pencilFun hA hC q).differentiableOn.analyticOnNhd
      isOpen_univ) z (mem_univ z)
  -- the three eventualities
  have e₁ := Shields.eventually_zero_free_of_tendstoUniformlyOn hKcpt
    ((differentiable_pencilFun hA hC ((p₀ : ℝ) : ℂ)).continuous.continuousOn (s := K)) hKne
    (tendstoUniformlyOn_pencilFun hA hC hKcpt p₀)
  have e₂ := Shields.eventually_existsUnique_zero_of_simple_zero hε0
    (hana ((p₀ : ℝ) : ℂ)) (fun p : ℝ => hana ((p : ℝ) : ℂ)) h₁ hd₁ hne₁
    (tendstoUniformlyOn_pencilFun hA hC (isCompact_sphere τ₁ ε) p₀)
  have e₃ := Shields.eventually_existsUnique_zero_of_simple_zero hε0
    (hana₂ ((p₀ : ℝ) : ℂ)) (fun p : ℝ => hana₂ ((p : ℝ) : ℂ)) h₂ hd₂ hne₂
    (tendstoUniformlyOn_pencilFun hA hC (isCompact_sphere τ₂ ε) p₀)
  filter_upwards [e₁, e₂, e₃] with p hp₁ hp₂ hp₃
  obtain ⟨σ₁, ⟨hσ₁mem, hσ₁0⟩, hσ₁u⟩ := hp₂
  obtain ⟨σ₂, ⟨hσ₂mem, hσ₂0⟩, hσ₂u⟩ := hp₃
  -- the two tracked zeros are conjugates of each other, so they tie
  have hconjmem : (starRingEnd ℂ) σ₁ ∈ Metric.closedBall τ₂ ε := by
    rw [Metric.mem_closedBall, hτ₂conj, Complex.dist_conj_conj]
    exact Metric.mem_closedBall.mp hσ₁mem
  have hconj0 : pencilFun A C ((p : ℝ) : ℂ) ((starRingEnd ℂ) σ₁) = 0 := by
    rw [pencilFun_conj hAconj hCconj p σ₁, hσ₁0, map_zero]
  have hσ₂eq : (starRingEnd ℂ) σ₁ = σ₂ := hσ₂u _ ⟨hconjmem, hconj0⟩
  have hnormσ : ‖σ₁‖ = ‖σ₂‖ := by
    rw [← hσ₂eq, RCLike.norm_conj]
  -- they are distinct, the disks being disjoint
  have hσne : σ₁ ≠ σ₂ := by
    intro hc
    have h1 : ‖σ₁ - τ₁‖ ≤ ε := by
      rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp hσ₁mem
    have h2 : ‖σ₁ - τ₂‖ ≤ ε := by
      rw [← dist_eq_norm, hc]; exact Metric.mem_closedBall.mp hσ₂mem
    have : ‖τ₁ - τ₂‖ ≤ ε + ε := by
      calc ‖τ₁ - τ₂‖ = ‖(τ₁ - σ₁) + (σ₁ - τ₂)‖ := by ring_nf
        _ ≤ ‖τ₁ - σ₁‖ + ‖σ₁ - τ₂‖ := norm_add_le _ _
        _ ≤ ε + ε := by
            refine add_le_add ?_ h2
            rw [← norm_neg, neg_sub]; exact h1
    linarith
  -- the tracked pair is minimal
  have hσ₁R : ‖σ₁‖ < R := by
    have h1 : ‖σ₁ - τ₁‖ ≤ ε := by
      rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp hσ₁mem
    have hbase := norm_le_norm_add_norm_sub' σ₁ τ₁
    rw [← hr] at hbase
    linarith
  refine ⟨σ₁, σ₂, hσ₁0, hσ₂0, hσne, hnormσ, ?_⟩
  intro σ hσ0 hs₁ hs₂
  by_contra hcon
  have hσR : ‖σ‖ ≤ R := by
    rw [not_lt] at hcon
    exact le_trans hcon hσ₁R.le
  have hmemball : σ ∈ Metric.closedBall (0 : ℂ) R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hσR
  by_cases hb₁ : σ ∈ Metric.ball τ₁ ε
  · exact hs₁ (hσ₁u _ ⟨Metric.ball_subset_closedBall hb₁, hσ0⟩)
  by_cases hb₂ : σ ∈ Metric.ball τ₂ ε
  · exact hs₂ (hσ₂u _ ⟨Metric.ball_subset_closedBall hb₂, hσ0⟩)
  · exact hp₁ σ ⟨hmemball, fun h => (h.elim hb₁ hb₂)⟩ hσ0

/-! ### The switching set with `hopen` discharged -/

/-- **`switchingSet_eq_Icc` with the openness hypothesis discharged.**  Everything
`switchingSet_eq_Icc` asks is kept except `hopen`, which `isOpen_minTie` now supplies from the
two rigidity clauses, the reality of the coefficients, and `hsub`. -/
theorem switchingSet_eq_Icc_of_conj (hA : Differentiable ℂ A) (hC : Differentiable ℂ C)
    (hA0 : A 0 = 1) (hC0 : C 0 = 1) (hcop : ∀ z : ℂ, C z = 0 → A z ≠ 0)
    (hpick : ∀ t : ℂ, t ≠ 0 → C t ≠ 0 → A t ≠ 0 →
      deriv A t * C t - A t * deriv C t = 0 → t.im = 0)
    (hcirc : ∀ w t : ℂ, ‖w‖ = ‖t‖ → C w ≠ 0 → C t ≠ 0 → A w ≠ 0 →
      ‖A w * C t‖ = ‖A t * C w‖ → w = t ∨ w = (starRingEnd ℂ) t)
    (hAconj : ∀ z : ℂ, A ((starRingEnd ℂ) z) = (starRingEnd ℂ) (A z))
    (hCconj : ∀ z : ℂ, C ((starRingEnd ℂ) z) = (starRingEnd ℂ) (C z))
    {pm pp ε : ℝ} (hpmpp : pm < pp) (hsub : {p : ℝ | MinTie A C p} ⊆ Set.Ioo 0 1)
    (hne : {p : ℝ | MinTie A C p}.Nonempty) (hε : 0 < ε)
    (hlow : ∀ y ∈ Set.Ioo (0 : ℝ) ε, ¬ MinTie A C y)
    (hhigh : ∀ y ∈ Set.Ioo (1 - ε) (1 : ℝ), ¬ MinTie A C y)
    (hbd : ∀ y ∈ frontier {p : ℝ | MinTie A C p}, y ∈ Set.Ioo (0 : ℝ) 1 → MinDouble A C y)
    (hcrit : ∀ y ∈ Set.Ioo (0 : ℝ) 1, MinDouble A C y → y = pm ∨ y = pp)
    (hpm : MinDouble A C pm) (hpp : MinDouble A C pp)
    (hpm01 : pm ∈ Set.Ioo (0 : ℝ) 1) (hpp01 : pp ∈ Set.Ioo (0 : ℝ) 1) :
    {p : ℝ | p ∈ Set.Ioo (0 : ℝ) 1 ∧ (MinTie A C p ∨ MinDouble A C p)} = Set.Icc pm pp :=
  switchingSet_eq_Icc hpmpp
    (isOpen_minTie hA hC hA0 hC0 hcop hpick hcirc hAconj hCconj hsub) hsub hne hε hlow hhigh
    hbd hcrit hpm hpp hpm01 hpp01

/-! ### The reality hypotheses, discharged for the finite-parameter symbol -/

/-- **`A` and `C` of `eq:fAC` commute with conjugation.**  The parameters are real, so the
exponential and every factor do, and this is what makes the two tracked zeros of `H_p` a
conjugate pair rather than merely a nearby one. -/
theorem numerA_denomC_conj {a b : ℕ} {γ : ℝ} {α : Fin a → ℝ} {β : Fin b → ℝ} :
    (∀ z : ℂ, Shields.numerA γ α ((starRingEnd ℂ) z)
        = (starRingEnd ℂ) (Shields.numerA γ α z)) ∧
      ∀ z : ℂ, Shields.denomC β ((starRingEnd ℂ) z) = (starRingEnd ℂ) (Shields.denomC β z) := by
  refine ⟨fun z => ?_, fun z => ?_⟩
  · rw [Shields.numerA, Shields.numerA, map_mul, ← Complex.exp_conj, map_prod]
    congr 1
    · congr 1
      rw [map_mul, map_neg, Complex.conj_ofReal]
    · exact Finset.prod_congr rfl fun i _ => by
        rw [map_sub, map_one, map_mul, Complex.conj_ofReal]
  · rw [Shields.denomC, Shields.denomC, map_prod]
    exact Finset.prod_congr rfl fun j _ => by
      rw [map_add, map_one, map_mul, Complex.conj_ofReal]

end SwitchingSet

end NewtonBoundary
