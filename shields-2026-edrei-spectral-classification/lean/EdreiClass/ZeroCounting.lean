/-
# Zero counting for the sinc edge

Formalizes `shields-2026-edrei-spectral-classification.tex`, §9 «Generic bi-infinite
bands and two sinc edges» (`sec:bands`, `thm:two-sinc`, `eq:sinc-upper`,
`eq:root-upper`).

`SincEdge.lean` derives the existence half of `eq:root-upper` from `eq:sinc-upper`
without any zero counting: the approximants are real-valued, the profile changes
sign across each lattice point, and the intermediate value theorem localizes a
zero.  What that argument cannot supply is the **index matching** — that the zero
found near `j²𝒞` is the `j`-th one and that no other zero intrudes.  This module
supplies it.

What is proved:

* **A Hurwitz-type uniqueness theorem over `ℝ`.**  Uniform convergence alone does
  not localize a *unique* zero: `x + i⁻¹ sin(i²x)` converges uniformly to `x` on
  `[-1,1]` and has arbitrarily many zeros there.  Convergence of the derivatives
  does.  If `F i → f` and `deriv (F i) → f'` uniformly on `[a,b]` with `f'`
  continuous and nowhere zero, then eventually `F i` is injective on `[a,b]`; with
  a sign change of `f` across the interval, eventually `F i` has exactly one zero
  there.
* **No intruding zeros.**  On a compact set where the limit is zero-free, the
  approximants are eventually zero-free.
* **The derivative of the edge profile.**  `edgeProfileDeriv` is an explicit
  formula, proved to be the derivative of `edgeProfile` on `λ > 0`; its zeros are
  those of the cardinal sine's derivative in the square-root variable, and it is
  nonzero at every lattice point `j²𝒞`.  The convergence hypotheses below are
  quantified over intervals `[a,b]` with `a > 0` rather than over all of `ℝ`: at
  `λ = 0` the formula takes the junk value `0`, while the profile's one-sided
  derivative there is `-π²/(6𝒞)`, so uniform convergence across `0` would ask for
  a uniform limit that jumps.
* **Index matching for `eq:root-upper`.**  With `eq:sinc-upper` and the
  convergence of the derivatives as typed hypotheses, the approximants eventually
  have exactly one zero in each window around `j²𝒞`, no zeros elsewhere in the
  observation range, and hence a strictly increasing enumeration of their zeros
  matching the lattice index for index.  Shrinking the window radius puts the
  `j`-th zero within `ε` of `j²𝒞` for every `j ≤ J` at once.
* **The argument principle and a conditional Rouché** over `ℂ`, re-exported from
  `Shields.Analysis.Complex.Rouche`.  These are not consumed by the index matching
  above, which is real-analytic; they are the complex-analytic route for the same
  gap.

`scripts/verify_lean_zero_counting.py` checks the derivative formulas, the
uniqueness windows, and the uniform-convergence counterexample numerically.

Sorry-free.
-/
import Mathlib
import EdreiClass.SincEdge
import Shields.Analysis.Complex.ArgumentPrinciple.Polynomial
import Shields.Analysis.Complex.Hurwitz
import Shields.Analysis.Complex.Rouche

open Filter Topology Set

namespace EdreiClass

export Shields (add_smul_ne_zero_of_norm_lt continuous_int_of_continuous_cast
  int_eq_of_continuousOn_Icc)

/-! ## The argument principle and Rouché

`Shields.Analysis.Complex.Rouche` carries the argument principle for a function
presented in factored form, and the deformation argument that makes the count
invariant.  Those statements are re-exported here, so that this module and its
consumers name them in one namespace.

Two names are local rather than re-exported, because the shared module attaches
them to *different* statements.  `continuous_circleIntegral_param` here asks for
joint continuity on all of `ℝ × ℂ`, where `Shields.continuous_circleIntegral_param`
asks only for continuity along the circle.  And `rouche` here is the conditional
form — the integrality of the count along the family is a hypothesis — where
`Shields.rouche` proves that hypothesis and concludes equality of the two zero
counts. -/

export Shields (argumentPrinciple circleIntegral_logDeriv_eq_zero
  circleIntegral_sum_sub_inv count_eq_of_continuous)

/-- **The count moves continuously.**  A circle integral of a jointly continuous
family is continuous in the parameter.  This is where the zero-freeness of the
family is consumed: the integrand `(f + t g)'/(f + t g)` is jointly continuous
exactly because `add_smul_ne_zero_of_norm_lt` keeps the denominator off zero on
the compact circle. -/
theorem continuous_circleIntegral_param {c : ℂ} {R : ℝ} (F : ℝ → ℂ → ℂ)
    (hF : Continuous (Function.uncurry F)) :
    Continuous fun t : ℝ => ∮ z in C(c, R), F t z :=
  Shields.continuous_circleIntegral_param_uncurry F hF

/-- **Rouché with the count supplied by hand.**  If the counting integral along
`f + t·g` is `2πi` times an integer for every real `t`, the integrals at `t = 0`
and `t = 1` agree: the integral moves continuously in `t` and a continuous integer
cannot move.  What is *not* proved here is that the count is an integer, which is
the hypothesis `hcount`; `RoucheCount.rouche_of_norm_lt` discharges it for the
family this paper needs. -/
theorem rouche {c : ℂ} {R : ℝ} (f g : ℂ → ℂ) (N : ℝ → ℤ)
    (hcont : Continuous (Function.uncurry fun t : ℝ => fun z : ℂ =>
      deriv (fun w => f w + (t : ℂ) * g w) z / (f z + (t : ℂ) * g z)))
    (hcount : ∀ t : ℝ,
      (∮ z in C(c, R), deriv (fun w => f w + (t : ℂ) * g w) z / (f z + (t : ℂ) * g z))
        = (N t : ℂ) * (2 * Real.pi * Complex.I)) :
    (∮ z in C(c, R), deriv f z / f z)
      = (∮ z in C(c, R), deriv (fun w => f w + g w) z / (f z + g z)) :=
  Shields.circleIntegral_logDeriv_eq_of_count f g N hcont hcount

/-! ## Hurwitz-type zero counting over `ℝ`

Uniform convergence alone gives no control on the *number* of zeros: on `[-1,1]`
the functions `x + i⁻¹ sin(i²x)` converge uniformly to `x`, whose only zero is
simple, yet each has of order `i` zeros.  What restores the count is convergence
of the derivatives, and that is what these lemmas consume. -/

/-- A continuous nowhere-zero function on a compact set is bounded away from
zero. -/
theorem exists_pos_forall_le_abs {f : ℝ → ℝ} {K : Set ℝ} (hK : IsCompact K)
    (hfc : ContinuousOn f K) (hfne : ∀ x ∈ K, f x ≠ 0) :
    ∃ m : ℝ, 0 < m ∧ ∀ x ∈ K, m ≤ |f x| := by
  simpa only [Real.norm_eq_abs] using Shields.exists_pos_forall_le_norm hK hfc hfne

/-! **No intruding zeros.**  Where the limit is zero-free on a compact set, the
approximants are eventually zero-free there.  `Shields.Analysis.Complex.Hurwitz`
states it for maps into a normed group over any topological domain; the real
instance is what the index matching below consumes. -/

export Shields (eventually_zero_free_of_tendstoUniformlyOn)

/-- **Eventual strict monotonicity.**  If the derivatives converge uniformly to a
limit bounded below by `m > 0`, the approximants are eventually strictly
increasing. -/
theorem eventually_strictMonoOn_of_tendstoUniformlyOn_deriv
    {ι : Type*} {L : Filter ι} {F : ι → ℝ → ℝ} {f' : ℝ → ℝ} {a b m : ℝ}
    (hm : 0 < m) (hlb : ∀ x ∈ Icc a b, m ≤ f' x)
    (hFc : ∀ i, ContinuousOn (F i) (Icc a b))
    (hunif : TendstoUniformlyOn (fun i => deriv (F i)) f' L (Icc a b)) :
    ∀ᶠ i in L, StrictMonoOn (F i) (Icc a b) := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif m hm] with i hi
  refine strictMonoOn_of_deriv_pos (convex_Icc a b) (hFc i) ?_
  intro x hx
  rw [interior_Icc] at hx
  have hxI : x ∈ Icc a b := Ioo_subset_Icc_self hx
  have h1 : |f' x - deriv (F i) x| < m := by
    have := hi x hxI; rwa [Real.dist_eq] at this
  rw [abs_lt] at h1
  linarith [hlb x hxI]

/-- **Eventual strict antitonicity**, the mirror of
`eventually_strictMonoOn_of_tendstoUniformlyOn_deriv`. -/
theorem eventually_strictAntiOn_of_tendstoUniformlyOn_deriv
    {ι : Type*} {L : Filter ι} {F : ι → ℝ → ℝ} {f' : ℝ → ℝ} {a b m : ℝ}
    (hm : 0 < m) (hub : ∀ x ∈ Icc a b, f' x ≤ -m)
    (hFc : ∀ i, ContinuousOn (F i) (Icc a b))
    (hunif : TendstoUniformlyOn (fun i => deriv (F i)) f' L (Icc a b)) :
    ∀ᶠ i in L, StrictAntiOn (F i) (Icc a b) := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif m hm] with i hi
  refine strictAntiOn_of_deriv_neg (convex_Icc a b) (hFc i) ?_
  intro x hx
  rw [interior_Icc] at hx
  have hxI : x ∈ Icc a b := Ioo_subset_Icc_self hx
  have h1 : |f' x - deriv (F i) x| < m := by
    have := hi x hxI; rwa [Real.dist_eq] at this
  rw [abs_lt] at h1
  linarith [hub x hxI]

/-- A continuous nowhere-zero function on `[a,b]` keeps one sign: the
intermediate value theorem forbids the crossing. -/
theorem sign_constant_of_continuousOn_ne_zero {f' : ℝ → ℝ} {a b : ℝ}
    (hf'c : ContinuousOn f' (Icc a b)) (hf'ne : ∀ x ∈ Icc a b, f' x ≠ 0) :
    (∀ x ∈ Icc a b, 0 < f' x) ∨ (∀ x ∈ Icc a b, f' x < 0) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨x, hx, hxle⟩, ⟨y, hy, hyle⟩⟩ := hcon
  have hxneg : f' x < 0 := hxle.lt_of_ne (hf'ne x hx)
  have hypos : 0 < f' y := hyle.lt_of_ne (Ne.symm (hf'ne y hy))
  have hsub : uIcc x y ⊆ Icc a b := (Set.ordConnected_Icc).uIcc_subset hx hy
  have hmem : (0 : ℝ) ∈ uIcc (f' x) (f' y) := by
    rw [Set.mem_uIcc]; exact Or.inl ⟨hxneg.le, hypos.le⟩
  obtain ⟨z, hz, hz0⟩ := intermediate_value_uIcc (hf'c.mono hsub) hmem
  exact hf'ne z (hsub hz) hz0

/-- **Eventual injectivity.**  If the derivatives converge uniformly on `[a,b]` to
a continuous nowhere-zero limit, the approximants are eventually injective there.

This is the substitute for Hurwitz's theorem that the real-rooted setting of
`thm:two-sinc` admits: no contour integral, no zero counting, only the mean value
theorem. -/
theorem eventually_injOn_of_tendstoUniformlyOn_deriv
    {ι : Type*} {L : Filter ι} {F : ι → ℝ → ℝ} {f' : ℝ → ℝ} {a b : ℝ}
    (hf'c : ContinuousOn f' (Icc a b)) (hf'ne : ∀ x ∈ Icc a b, f' x ≠ 0)
    (hFc : ∀ i, ContinuousOn (F i) (Icc a b))
    (hunif : TendstoUniformlyOn (fun i => deriv (F i)) f' L (Icc a b)) :
    ∀ᶠ i in L, InjOn (F i) (Icc a b) := by
  obtain ⟨m, hm, hlb⟩ := exists_pos_forall_le_abs isCompact_Icc hf'c hf'ne
  rcases sign_constant_of_continuousOn_ne_zero hf'c hf'ne with hpos | hneg
  · have hlb' : ∀ x ∈ Icc a b, m ≤ f' x := by
      intro x hx
      have := hlb x hx
      rwa [abs_of_pos (hpos x hx)] at this
    filter_upwards [eventually_strictMonoOn_of_tendstoUniformlyOn_deriv hm hlb' hFc hunif]
      with i hi using hi.injOn
  · have hub' : ∀ x ∈ Icc a b, f' x ≤ -m := by
      intro x hx
      have := hlb x hx
      rw [abs_of_neg (hneg x hx)] at this
      linarith
    filter_upwards [eventually_strictAntiOn_of_tendstoUniformlyOn_deriv hm hub' hFc hunif]
      with i hi using hi.injOn

/-- **Exactly one zero.**  A sign change of the limit across `[a,b]`, plus
convergence of the derivatives to a continuous nowhere-zero limit, forces the
approximants eventually to have exactly one zero in `[a,b]`, and it lies in the
open interval.

Existence is `eventually_exists_zero_of_tendstoUniformlyOn` of `SincEdge.lean`;
uniqueness is `eventually_injOn_of_tendstoUniformlyOn_deriv`. -/
theorem eventually_unique_zero_of_sign_change
    {ι : Type*} {L : Filter ι} {F : ι → ℝ → ℝ} {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hFc : ∀ i, ContinuousOn (F i) (Icc a b))
    (hunif : TendstoUniformlyOn F f L (Icc a b)) (hsign : f a * f b < 0)
    (hf'c : ContinuousOn f' (Icc a b)) (hf'ne : ∀ x ∈ Icc a b, f' x ≠ 0)
    (hunif' : TendstoUniformlyOn (fun i => deriv (F i)) f' L (Icc a b)) :
    ∀ᶠ i in L, ∃ x ∈ Ioo a b, F i x = 0 ∧ ∀ y ∈ Icc a b, F i y = 0 → y = x := by
  filter_upwards [eventually_exists_zero_of_tendstoUniformlyOn hab hFc hunif hsign,
    eventually_injOn_of_tendstoUniformlyOn_deriv hf'c hf'ne hFc hunif'] with i hex hinj
  obtain ⟨x, hx, hx0⟩ := hex
  exact ⟨x, hx, hx0, fun y hy hy0 => hinj hy (Ioo_subset_Icc_self hx) (by rw [hy0, hx0])⟩

/-- The `∃!` reading of `eventually_unique_zero_of_sign_change`. -/
theorem eventually_existsUnique_zero_of_sign_change
    {ι : Type*} {L : Filter ι} {F : ι → ℝ → ℝ} {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hFc : ∀ i, ContinuousOn (F i) (Icc a b))
    (hunif : TendstoUniformlyOn F f L (Icc a b)) (hsign : f a * f b < 0)
    (hf'c : ContinuousOn f' (Icc a b)) (hf'ne : ∀ x ∈ Icc a b, f' x ≠ 0)
    (hunif' : TendstoUniformlyOn (fun i => deriv (F i)) f' L (Icc a b)) :
    ∀ᶠ i in L, ∃! x : ℝ, x ∈ Icc a b ∧ F i x = 0 := by
  filter_upwards [eventually_unique_zero_of_sign_change hab hFc hunif hsign hf'c hf'ne hunif']
    with i ⟨x, hx, hx0, huniq⟩
  exact ⟨x, ⟨Ioo_subset_Icc_self hx, hx0⟩, fun y hy => huniq y hy.1 hy.2⟩

/-! ## The derivative of the edge profile

The uniqueness lemmas above consume a derivative bounded away from zero.  For the
edge profile that is a computation: in the square-root variable the profile is the
cardinal sine along `s ↦ π s`, whose derivative at `s = j` is `(-1)^j / j`. -/

/-- The edge profile in the square-root variable, `edgeProfile 𝒞 (s²𝒞) = sincLine s`. -/
noncomputable def sincLine (s : ℝ) : ℝ := Real.sinc (Real.pi * s)

/-- The derivative of `sincLine` away from the origin. -/
noncomputable def sincLineDeriv (s : ℝ) : ℝ :=
  (Real.pi * s * Real.cos (Real.pi * s) - Real.sin (Real.pi * s)) / (Real.pi * s ^ 2)

theorem sincLine_apply {C : ℝ} (hC : 0 < C) (s : ℝ) :
    sincLine s = edgeProfile C (s ^ 2 * C) := (edgeProfile_sq_mul hC s).symm

/-- `sincLineDeriv` is the derivative of `sincLine` at every nonzero point.  The
value at `0` is irrelevant: the lattice points sit at `s = j ≥ 1`. -/
theorem hasDerivAt_sincLine {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt sincLine (sincLineDeriv s) s := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have hπs : Real.pi * s ≠ 0 := mul_ne_zero hπ hs
  have hlin : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi s := by
    simpa using (hasDerivAt_id s).const_mul Real.pi
  have hdiv := (hlin.sin).div hlin hπs
  have hev : sincLine =ᶠ[𝓝 s] fun t : ℝ => Real.sin (Real.pi * t) / (Real.pi * t) := by
    filter_upwards [eventually_ne_nhds hs] with t ht
    exact Real.sinc_of_ne_zero (mul_ne_zero hπ ht)
  have hval : (Real.cos (Real.pi * s) * Real.pi * (Real.pi * s)
      - Real.sin (Real.pi * s) * Real.pi) / (Real.pi * s) ^ 2 = sincLineDeriv s := by
    unfold sincLineDeriv; field_simp
  rw [← hval]
  exact hdiv.congr_of_eventuallyEq hev

theorem continuousAt_sincLineDeriv {s : ℝ} (hs : s ≠ 0) : ContinuousAt sincLineDeriv s := by
  have hnum : Continuous fun t : ℝ =>
      Real.pi * t * Real.cos (Real.pi * t) - Real.sin (Real.pi * t) := by fun_prop
  have hden : Continuous fun t : ℝ => Real.pi * t ^ 2 := by fun_prop
  exact hnum.continuousAt.div hden.continuousAt
    (mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 hs))

/-- At a lattice point the derivative is `cos(πj)/j`, so `±1/j`. -/
theorem sincLineDeriv_natCast {j : ℕ} (hj : 1 ≤ j) :
    sincLineDeriv (j : ℝ) = Real.cos (Real.pi * j) / (j : ℝ) := by
  have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hsin : Real.sin (Real.pi * (j : ℝ)) = 0 := by
    rw [mul_comm]; exact Real.sin_nat_mul_pi j
  unfold sincLineDeriv
  rw [hsin, sub_zero]
  field_simp [Real.pi_ne_zero, hj0.ne']

/-- **The lattice zeros of the edge profile are simple.**  This is what makes the
real-analytic uniqueness argument available at all. -/
theorem sincLineDeriv_natCast_ne_zero {j : ℕ} (hj : 1 ≤ j) : sincLineDeriv (j : ℝ) ≠ 0 := by
  have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hsin : Real.sin (Real.pi * (j : ℝ)) = 0 := by
    rw [mul_comm]; exact Real.sin_nat_mul_pi j
  have hcos : Real.cos (Real.pi * (j : ℝ)) ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq (Real.pi * (j : ℝ)); rw [hsin] at this; linarith
  have hcne : Real.cos (Real.pi * (j : ℝ)) ≠ 0 := by
    intro h; rw [h] at hcos; norm_num at hcos
  rw [sincLineDeriv_natCast hj]
  exact div_ne_zero hcne hj0.ne'

/-- **A common window half-width serves the first `J` lattice points.**  Each is a
simple zero, so `sincLineDeriv` is nonzero on a neighborhood of it; finitely many
neighborhoods have a common radius. -/
theorem exists_delta_sincLineDeriv_ne_zero (J : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ ∀ j : ℕ, 1 ≤ j → j ≤ J →
      ∀ s ∈ Icc ((j : ℝ) - δ) ((j : ℝ) + δ), sincLineDeriv s ≠ 0 := by
  induction J with
  | zero => exact ⟨1 / 4, by norm_num, by norm_num, fun j h1 h2 => absurd h2 (by omega)⟩
  | succ J ih =>
    obtain ⟨δ₀, hδ₀, hδ₀2, hIH⟩ := ih
    have hJ1 : (1 : ℕ) ≤ J + 1 := by omega
    have hne0 : ((J + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hev : ∀ᶠ s in 𝓝 (((J + 1 : ℕ) : ℝ)), sincLineDeriv s ≠ 0 :=
      (continuousAt_sincLineDeriv hne0).eventually_ne (sincLineDeriv_natCast_ne_zero hJ1)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨min δ₀ (min (ε / 2) (1 / 4)), lt_min hδ₀ (lt_min (by linarith) (by norm_num)),
      lt_of_le_of_lt (min_le_left _ _) hδ₀2, ?_⟩
    set δ := min δ₀ (min (ε / 2) (1 / 4)) with hδdef
    have hle₀ : δ ≤ δ₀ := min_le_left _ _
    have hleε : δ ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
    intro j hj1 hj2 s hs
    rcases Nat.lt_or_ge j (J + 1) with hlt | hge
    · refine hIH j hj1 (by omega) s ⟨?_, ?_⟩
      · linarith [hs.1]
      · linarith [hs.2]
    · have hjeq : j = J + 1 := by omega
      subst hjeq
      refine hball ?_
      rw [Real.dist_eq, abs_lt]
      constructor <;> [linarith [hs.1]; linarith [hs.2]]

/-- The derivative of `edgeProfile 𝒞` on `λ > 0`, by the chain rule through
`λ ↦ √(λ/𝒞)`. -/
noncomputable def edgeProfileDeriv (C lam : ℝ) : ℝ :=
  sincLineDeriv (Real.sqrt (lam / C)) / (2 * C * Real.sqrt (lam / C))

theorem hasDerivAt_edgeProfile {C lam : ℝ} (hC : 0 < C) (hlam : 0 < lam) :
    HasDerivAt (edgeProfile C) (edgeProfileDeriv C lam) lam := by
  have hq : 0 < lam / C := div_pos hlam hC
  have hsq : 0 < Real.sqrt (lam / C) := Real.sqrt_pos.mpr hq
  have h1 : HasDerivAt (fun l : ℝ => l / C) (1 / C) lam := by
    simpa using (hasDerivAt_id lam).div_const C
  have hu : HasDerivAt (fun l : ℝ => Real.sqrt (l / C))
      (1 / (2 * Real.sqrt (lam / C)) * (1 / C)) lam := (Real.hasDerivAt_sqrt hq.ne').comp lam h1
  have hcomp : HasDerivAt (sincLine ∘ fun l : ℝ => Real.sqrt (l / C))
      (sincLineDeriv (Real.sqrt (lam / C)) * (1 / (2 * Real.sqrt (lam / C)) * (1 / C))) lam :=
    (hasDerivAt_sincLine hsq.ne').comp lam hu
  have hfun : (sincLine ∘ fun l : ℝ => Real.sqrt (l / C)) = edgeProfile C := rfl
  rw [hfun] at hcomp
  have hval : sincLineDeriv (Real.sqrt (lam / C)) * (1 / (2 * Real.sqrt (lam / C)) * (1 / C))
      = edgeProfileDeriv C lam := by
    unfold edgeProfileDeriv; field_simp [hsq.ne', hC.ne']
  rwa [hval] at hcomp

theorem continuousAt_edgeProfileDeriv {C lam : ℝ} (hC : 0 < C) (hlam : 0 < lam) :
    ContinuousAt (edgeProfileDeriv C) lam := by
  have hq : 0 < lam / C := div_pos hlam hC
  have hsq : 0 < Real.sqrt (lam / C) := Real.sqrt_pos.mpr hq
  have hroot : ContinuousAt (fun l : ℝ => Real.sqrt (l / C)) lam := by fun_prop
  have hnum : ContinuousAt (fun l : ℝ => sincLineDeriv (Real.sqrt (l / C))) lam :=
    (continuousAt_sincLineDeriv hsq.ne').comp (f := fun l : ℝ => Real.sqrt (l / C)) hroot
  have hden : ContinuousAt (fun l : ℝ => 2 * C * Real.sqrt (l / C)) lam :=
    continuousAt_const.mul hroot
  have hne : (2 * C * Real.sqrt (lam / C)) ≠ 0 := by positivity
  exact hnum.div hden hne

theorem continuousOn_edgeProfileDeriv {C a b : ℝ} (hC : 0 < C) (ha : 0 < a) :
    ContinuousOn (edgeProfileDeriv C) (Icc a b) := fun _ hlam =>
  (continuousAt_edgeProfileDeriv hC (lt_of_lt_of_le ha hlam.1)).continuousWithinAt

/-- A `λ`-window `[u²𝒞, v²𝒞]` is the image of the `s`-window `[u,v]`. -/
theorem sqrt_div_mem_of_mem_window {C : ℝ} (hC : 0 < C) {u v lam : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hlam : lam ∈ Icc (u ^ 2 * C) (v ^ 2 * C)) : Real.sqrt (lam / C) ∈ Icc u v := by
  obtain ⟨h1, h2⟩ := hlam
  refine ⟨?_, ?_⟩
  · have hle : u ^ 2 ≤ lam / C := by rw [le_div_iff₀ hC]; exact h1
    calc u = Real.sqrt (u ^ 2) := (Real.sqrt_sq hu).symm
      _ ≤ Real.sqrt (lam / C) := Real.sqrt_le_sqrt hle
  · have hle : lam / C ≤ v ^ 2 := by rw [div_le_iff₀ hC]; exact h2
    calc Real.sqrt (lam / C) ≤ Real.sqrt (v ^ 2) := Real.sqrt_le_sqrt hle
      _ = v := Real.sqrt_sq (hu.trans huv)

theorem edgeProfileDeriv_ne_zero_of_window {C : ℝ} (hC : 0 < C) {u v lam : ℝ} (hu : 0 < u)
    (huv : u ≤ v) (hlam : lam ∈ Icc (u ^ 2 * C) (v ^ 2 * C))
    (hd : ∀ s ∈ Icc u v, sincLineDeriv s ≠ 0) : edgeProfileDeriv C lam ≠ 0 := by
  have hmem := sqrt_div_mem_of_mem_window hC hu.le huv hlam
  have hspos : 0 < Real.sqrt (lam / C) := lt_of_lt_of_le hu hmem.1
  exact div_ne_zero (hd _ hmem) (by positivity)

/-! ## Index matching for `eq:root-upper`

`eq:sinc-upper` is carried as a typed hypothesis, as in `SincEdge.lean`, together
with the convergence of the derivatives that the uniqueness argument needs.  What
is proved is that the approximants eventually have exactly one zero in each
lattice window and none between the windows. -/

/-- **Exactly one root in the `j`-th window.**  The sign change is
`sinc_pi_mul_sign_change`; the uniqueness is the simplicity of the lattice zero,
transported through `λ = s²𝒞`. -/
theorem eventually_unique_root_window
    {ι : Type*} {L : Filter ι} {F : ι → ℝ → ℝ} {C : ℝ} (hC : 0 < C)
    {j : ℕ} (hj : 1 ≤ j) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hd : ∀ s ∈ Icc ((j : ℝ) - δ) ((j : ℝ) + δ), sincLineDeriv s ≠ 0)
    (hFc : ∀ i, Continuous (F i))
    (hunif : ∀ a b : ℝ, 0 < a → TendstoUniformlyOn F (edgeProfile C) L (Icc a b))
    (hunif' : ∀ a b : ℝ, 0 < a →
      TendstoUniformlyOn (fun i => deriv (F i)) (edgeProfileDeriv C) L (Icc a b)) :
    ∀ᶠ i in L, ∃ lam ∈ Ioo (((j : ℝ) - δ) ^ 2 * C) (((j : ℝ) + δ) ^ 2 * C),
      F i lam = 0 ∧
        ∀ y ∈ Icc (((j : ℝ) - δ) ^ 2 * C) (((j : ℝ) + δ) ^ 2 * C), F i y = 0 → y = lam := by
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hu : 0 < (j : ℝ) - δ := by linarith
  have huv : (j : ℝ) - δ ≤ (j : ℝ) + δ := by linarith
  have hab : ((j : ℝ) - δ) ^ 2 * C ≤ ((j : ℝ) + δ) ^ 2 * C :=
    mul_le_mul_of_nonneg_right (by nlinarith) hC.le
  have hsign :
      edgeProfile C (((j : ℝ) - δ) ^ 2 * C) * edgeProfile C (((j : ℝ) + δ) ^ 2 * C) < 0 := by
    rw [edgeProfile_sq_mul hC ((j : ℝ) - δ), edgeProfile_sq_mul hC ((j : ℝ) + δ)]
    exact sinc_pi_mul_sign_change hj hδ hδ1
  have hapos : 0 < ((j : ℝ) - δ) ^ 2 * C := mul_pos (pow_pos hu 2) hC
  refine eventually_unique_zero_of_sign_change hab (fun i => (hFc i).continuousOn)
    (hunif _ _ hapos) hsign
    (continuousOn_edgeProfileDeriv hC hapos) ?_ (hunif' _ _ hapos)
  intro lam hlam
  exact edgeProfileDeriv_ne_zero_of_window hC hu huv hlam hd

/-- `edgeProfile 𝒞` is continuous: `Real.sinc` is, and so is `λ ↦ π√(λ/𝒞)`. -/
theorem continuous_edgeProfile (C : ℝ) : Continuous (edgeProfile C) := by
  have h : Continuous fun lam : ℝ => Real.pi * Real.sqrt (lam / C) := by fun_prop
  exact Real.continuous_sinc.comp h

/-- Off the lattice windows the limit profile does not vanish.  The zeros of
`edgeProfile 𝒞` on `λ > 0` are exactly the `j²𝒞` with `j ≥ 1` (`edge_zero_iff`),
and `δ < 1/2` places every such point strictly inside its own window. -/
theorem edgeProfile_ne_zero_off_windows {C : ℝ} (hC : 0 < C) {J : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hδ2 : δ < 1 / 2) {lam : ℝ} (hlam : lam ∈ Icc ((1 - δ) ^ 2 * C) (((J : ℝ) + δ) ^ 2 * C))
    (hout : ∀ j : ℕ, 1 ≤ j → j ≤ J → lam ∉ Ioo (((j : ℝ) - δ) ^ 2 * C) (((j : ℝ) + δ) ^ 2 * C)) :
    edgeProfile C lam ≠ 0 := by
  have hsqpos : (0 : ℝ) < (1 - δ) ^ 2 := pow_pos (by linarith) 2
  have hpos : 0 < lam := lt_of_lt_of_le (mul_pos hsqpos hC) hlam.1
  intro hzero
  obtain ⟨k, hk1, hkeq⟩ := (edge_zero_iff C hC lam hpos).1 hzero
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hJδ : (0 : ℝ) ≤ (J : ℝ) + δ := by positivity
  have hsq : ((k : ℝ)) ^ 2 * C ≤ ((J : ℝ) + δ) ^ 2 * C := by rw [← hkeq]; exact hlam.2
  have hsq' : ((k : ℝ)) ^ 2 ≤ ((J : ℝ) + δ) ^ 2 := le_of_mul_le_mul_right hsq hC
  have hkle : (k : ℝ) ≤ (J : ℝ) + δ := by
    have h1 := Real.sqrt_le_sqrt hsq'
    rwa [Real.sqrt_sq (Nat.cast_nonneg k), Real.sqrt_sq hJδ] at h1
  have hkJ : k ≤ J := by
    have hlt : (k : ℝ) < ((J : ℝ) + 1) := by linarith
    have : k < J + 1 := by exact_mod_cast hlt
    exact Nat.lt_succ_iff.1 this
  refine hout k hk1 hkJ ⟨?_, ?_⟩
  · rw [hkeq]
    refine mul_lt_mul_of_pos_right ?_ hC
    nlinarith [mul_pos hδ (show (0 : ℝ) < 2 * (k : ℝ) - δ by linarith)]
  · rw [hkeq]
    refine mul_lt_mul_of_pos_right ?_ hC
    nlinarith [mul_pos hδ (show (0 : ℝ) < 2 * (k : ℝ) + δ by linarith)]

/-- **No intruding zeros.**  On the compact complement of the lattice windows the
limit profile is bounded away from zero, so the approximants eventually vanish
nowhere there. -/
theorem eventually_no_intruder
    {ι : Type*} {L : Filter ι} {F : ι → ℝ → ℝ} {C : ℝ} (hC : 0 < C) (J : ℕ)
    {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2)
    (hunif : ∀ a b : ℝ, 0 < a → TendstoUniformlyOn F (edgeProfile C) L (Icc a b)) :
    ∀ᶠ i in L, ∀ lam ∈ Icc ((1 - δ) ^ 2 * C) (((J : ℝ) + δ) ^ 2 * C),
      (∀ j : ℕ, 1 ≤ j → j ≤ J → lam ∉ Ioo (((j : ℝ) - δ) ^ 2 * C) (((j : ℝ) + δ) ^ 2 * C)) →
        F i lam ≠ 0 := by
  classical
  set U : Set ℝ := ⋃ j ∈ Set.Icc 1 J, Ioo (((j : ℝ) - δ) ^ 2 * C) (((j : ℝ) + δ) ^ 2 * C)
    with hUdef
  set K : Set ℝ := Icc ((1 - δ) ^ 2 * C) (((J : ℝ) + δ) ^ 2 * C) \ U with hKdef
  have hUopen : IsOpen U := isOpen_biUnion fun _ _ => isOpen_Ioo
  have hKcl : IsClosed K := isClosed_Icc.sdiff hUopen
  have hKcomp : IsCompact K := isCompact_Icc.of_isClosed_subset hKcl Set.sdiff_subset
  have hnotU : ∀ lam : ℝ,
      (∀ j : ℕ, 1 ≤ j → j ≤ J → lam ∉ Ioo (((j : ℝ) - δ) ^ 2 * C) (((j : ℝ) + δ) ^ 2 * C)) →
        lam ∉ U := by
    intro lam h hmem
    rw [hUdef, Set.mem_iUnion₂] at hmem
    obtain ⟨j, hj, hjmem⟩ := hmem
    exact h j hj.1 hj.2 hjmem
  have hUsub : ∀ lam ∈ K, ∀ j : ℕ, 1 ≤ j → j ≤ J →
      lam ∉ Ioo (((j : ℝ) - δ) ^ 2 * C) (((j : ℝ) + δ) ^ 2 * C) := by
    intro lam hlam j hj1 hj2 hmem
    exact hlam.2 (Set.mem_biUnion (Set.mem_Icc.mpr ⟨hj1, hj2⟩) hmem)
  have hne : ∀ lam ∈ K, edgeProfile C lam ≠ 0 := fun lam hlam =>
    edgeProfile_ne_zero_off_windows hC hδ hδ2 hlam.1 (hUsub lam hlam)
  have hzf := eventually_zero_free_of_tendstoUniformlyOn hKcomp
    ((continuous_edgeProfile C).continuousOn) hne
    ((hunif ((1 - δ) ^ 2 * C) (((J : ℝ) + δ) ^ 2 * C)
      (mul_pos (pow_pos (by linarith) 2) hC)).mono Set.sdiff_subset)
  filter_upwards [hzf] with i hi lam hlam hout
  exact hi lam ⟨hlam, hnotU lam hout⟩

/-- **Index matching for `eq:root-upper`.**  With the microscopic limit
`eq:sinc-upper` carried as a hypothesis — uniform convergence of the rescaled
family and of its derivatives on compacts of `λ > 0` — the approximants
eventually carry, in the range `λ ≤ (J+δ)²𝒞`, exactly one zero in each lattice
window and no zero outside the windows.  The zeros therefore enumerate as a
strictly increasing `r 1 < r 2 < … < r J` with `r j` in the `j`-th window, which
is the identification of the `j`-th zero that `eq:root-upper` asserts. -/
theorem eventually_root_enumeration_of_delta
    {ι : Type*} {L : Filter ι} {F : ι → ℝ → ℝ} {C : ℝ} (hC : 0 < C) (J : ℕ)
    {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2)
    (hd : ∀ j : ℕ, 1 ≤ j → j ≤ J →
      ∀ s ∈ Icc ((j : ℝ) - δ) ((j : ℝ) + δ), sincLineDeriv s ≠ 0)
    (hFc : ∀ i, Continuous (F i))
    (hunif : ∀ a b : ℝ, 0 < a → TendstoUniformlyOn F (edgeProfile C) L (Icc a b))
    (hunif' : ∀ a b : ℝ, 0 < a →
      TendstoUniformlyOn (fun i => deriv (F i)) (edgeProfileDeriv C) L (Icc a b)) :
    ∀ᶠ i in L, ∃ r : ℕ → ℝ,
      (∀ j : ℕ, 1 ≤ j → j ≤ J →
        r j ∈ Ioo (((j : ℝ) - δ) ^ 2 * C) (((j : ℝ) + δ) ^ 2 * C) ∧ F i (r j) = 0) ∧
      (∀ j k : ℕ, 1 ≤ j → j < k → k ≤ J → r j < r k) ∧
      (∀ lam ∈ Icc ((1 - δ) ^ 2 * C) (((J : ℝ) + δ) ^ 2 * C), F i lam = 0 →
        ∃ j : ℕ, 1 ≤ j ∧ j ≤ J ∧ lam = r j) := by
  classical
  have hδ1 : δ < 1 := by linarith
  have hwin : ∀ᶠ i in L, ∀ j ∈ Finset.Icc 1 J,
      ∃ lam ∈ Ioo (((j : ℝ) - δ) ^ 2 * C) (((j : ℝ) + δ) ^ 2 * C), F i lam = 0 ∧
        ∀ y ∈ Icc (((j : ℝ) - δ) ^ 2 * C) (((j : ℝ) + δ) ^ 2 * C), F i y = 0 → y = lam := by
    rw [eventually_all_finset]
    intro j hj
    rw [Finset.mem_Icc] at hj
    exact eventually_unique_root_window hC hj.1 hδ hδ1 (hd j hj.1 hj.2) hFc hunif hunif'
  filter_upwards [hwin, eventually_no_intruder hC J hδ hδ2 hunif] with i hi hint
  choose! r hr using hi
  refine ⟨r, ?_, ?_, ?_⟩
  · intro j hj1 hj2
    obtain ⟨hmem, hzero, -⟩ := hr j (Finset.mem_Icc.mpr ⟨hj1, hj2⟩)
    exact ⟨hmem, hzero⟩
  · intro j k hj1 hjk hkJ
    have hj2 : j ≤ J := le_of_lt (lt_of_lt_of_le hjk hkJ)
    obtain ⟨hmemj, -, -⟩ := hr j (Finset.mem_Icc.mpr ⟨hj1, hj2⟩)
    obtain ⟨hmemk, -, -⟩ := hr k (Finset.mem_Icc.mpr ⟨le_trans hj1 hjk.le, hkJ⟩)
    have hjkR : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hjk
    have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hstep : ((j : ℝ) + δ) ^ 2 * C ≤ ((k : ℝ) - δ) ^ 2 * C := by
      refine mul_le_mul_of_nonneg_right ?_ hC.le
      have h1 : (j : ℝ) + δ ≤ (k : ℝ) - δ := by linarith
      have h2 : (0 : ℝ) ≤ (j : ℝ) + δ := by positivity
      nlinarith [h1, h2]
    exact lt_of_lt_of_le hmemj.2 (le_trans hstep hmemk.1.le)
  · intro lam hlam hzero
    by_cases hcase : ∃ j : ℕ, 1 ≤ j ∧ j ≤ J ∧
        lam ∈ Ioo (((j : ℝ) - δ) ^ 2 * C) (((j : ℝ) + δ) ^ 2 * C)
    · obtain ⟨j, hj1, hj2, hjmem⟩ := hcase
      obtain ⟨-, -, huniq⟩ := hr j (Finset.mem_Icc.mpr ⟨hj1, hj2⟩)
      exact ⟨j, hj1, hj2, huniq lam (Ioo_subset_Icc_self hjmem) hzero⟩
    · push Not at hcase
      exact absurd hzero (hint lam hlam fun j hj1 hj2 => hcase j hj1 hj2)

/-- The window radius can be taken as small as one likes: a subwindow of a
derivative-free window is derivative-free. -/
theorem exists_delta_le_sincLineDeriv_ne_zero (J : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ δ ≤ η ∧ ∀ j : ℕ, 1 ≤ j → j ≤ J →
      ∀ s ∈ Icc ((j : ℝ) - δ) ((j : ℝ) + δ), sincLineDeriv s ≠ 0 := by
  obtain ⟨δ, hδ, hδ2, hd⟩ := exists_delta_sincLineDeriv_ne_zero J
  refine ⟨min δ η, lt_min hδ hη, lt_of_le_of_lt (min_le_left _ _) hδ2, min_le_right _ _, ?_⟩
  intro j hj1 hj2 s hs
  refine hd j hj1 hj2 s ⟨?_, ?_⟩
  · have := min_le_left δ η
    have := hs.1
    linarith
  · have := min_le_left δ η
    have := hs.2
    linarith

/-- **Index matching for `eq:root-upper`.**  With `eq:sinc-upper` and the
convergence of the derivatives as typed hypotheses, the approximants eventually
carry exactly one zero in each lattice window and none between the windows, so
their zeros in the observation range enumerate as a strictly increasing
`r 1 < ⋯ < r J` with `r j` in the window around `j²𝒞`. -/
theorem eventually_root_enumeration
    {ι : Type*} {L : Filter ι} {F : ι → ℝ → ℝ} {C : ℝ} (hC : 0 < C) (J : ℕ)
    (hFc : ∀ i, Continuous (F i))
    (hunif : ∀ a b : ℝ, 0 < a → TendstoUniformlyOn F (edgeProfile C) L (Icc a b))
    (hunif' : ∀ a b : ℝ, 0 < a →
      TendstoUniformlyOn (fun i => deriv (F i)) (edgeProfileDeriv C) L (Icc a b)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ ∀ᶠ i in L, ∃ r : ℕ → ℝ,
      (∀ j : ℕ, 1 ≤ j → j ≤ J →
        r j ∈ Ioo (((j : ℝ) - δ) ^ 2 * C) (((j : ℝ) + δ) ^ 2 * C) ∧ F i (r j) = 0) ∧
      (∀ j k : ℕ, 1 ≤ j → j < k → k ≤ J → r j < r k) ∧
      (∀ lam ∈ Icc ((1 - δ) ^ 2 * C) (((J : ℝ) + δ) ^ 2 * C), F i lam = 0 →
        ∃ j : ℕ, 1 ≤ j ∧ j ≤ J ∧ lam = r j) := by
  obtain ⟨δ, hδ, hδ2, hd⟩ := exists_delta_sincLineDeriv_ne_zero J
  exact ⟨δ, hδ, hδ2,
    eventually_root_enumeration_of_delta hC J hδ hδ2 hd hFc hunif hunif'⟩

/-- **`eq:root-upper`, index by index.**  Sharpening the window radius, the `j`-th
zero of the approximant is eventually within `ε` of `j²𝒞`, for every `j ≤ J` at
once, and the approximant has no other zero in the observation range.  This is the
statement `SincEdge.eventually_exists_root_near_lattice` cannot reach: there the
zero near `j²𝒞` is only *some* zero. -/
theorem eventually_root_near_lattice_indexed
    {ι : Type*} {L : Filter ι} {F : ι → ℝ → ℝ} {C : ℝ} (hC : 0 < C) (J : ℕ) {ε : ℝ}
    (hε : 0 < ε)
    (hFc : ∀ i, Continuous (F i))
    (hunif : ∀ a b : ℝ, 0 < a → TendstoUniformlyOn F (edgeProfile C) L (Icc a b))
    (hunif' : ∀ a b : ℝ, 0 < a →
      TendstoUniformlyOn (fun i => deriv (F i)) (edgeProfileDeriv C) L (Icc a b)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ ∀ᶠ i in L, ∃ r : ℕ → ℝ,
      (∀ j : ℕ, 1 ≤ j → j ≤ J → F i (r j) = 0 ∧ |r j - (j : ℝ) ^ 2 * C| < ε) ∧
      (∀ j k : ℕ, 1 ≤ j → j < k → k ≤ J → r j < r k) ∧
      (∀ lam ∈ Icc ((1 - δ) ^ 2 * C) (((J : ℝ) + δ) ^ 2 * C), F i lam = 0 →
        ∃ j : ℕ, 1 ≤ j ∧ j ≤ J ∧ lam = r j) := by
  have hden : (0 : ℝ) < C * (2 * (J : ℝ) + 2) := by positivity
  obtain ⟨δ, hδ, hδ2, hδη, hd⟩ :=
    exists_delta_le_sincLineDeriv_ne_zero J (div_pos hε hden)
  have hδε : δ * (C * (2 * (J : ℝ) + 2)) ≤ ε := by
    rw [le_div_iff₀ hden] at hδη
    exact hδη
  refine ⟨δ, hδ, hδ2, ?_⟩
  filter_upwards [eventually_root_enumeration_of_delta hC J hδ hδ2 hd hFc hunif hunif']
    with i hi
  obtain ⟨r, hmem, hmono, hall⟩ := hi
  refine ⟨r, ?_, hmono, hall⟩
  intro j hj1 hj2
  obtain ⟨hw, hz⟩ := hmem j hj1 hj2
  refine ⟨hz, ?_⟩
  have hjR : (j : ℝ) ≤ (J : ℝ) := by exact_mod_cast hj2
  have h2 : (0 : ℝ) ≤ 2 - δ := by linarith
  have h1 : 2 * (j : ℝ) * δ + δ ^ 2 ≤ δ * (2 * (J : ℝ) + 2) := by
    nlinarith [hδ.le, hjR, h2]
  have hstep : (2 * (j : ℝ) * δ + δ ^ 2) * C ≤ δ * (C * (2 * (J : ℝ) + 2)) := by
    calc (2 * (j : ℝ) * δ + δ ^ 2) * C ≤ (δ * (2 * (J : ℝ) + 2)) * C :=
          mul_le_mul_of_nonneg_right h1 hC.le
      _ = δ * (C * (2 * (J : ℝ) + 2)) := by ring
  rw [abs_sub_lt_iff]
  constructor
  · nlinarith [hw.2, hstep, hδε]
  · nlinarith [hw.1, hstep, hδε, sq_nonneg δ, mul_pos (mul_pos hδ hδ) hC]

end EdreiClass
