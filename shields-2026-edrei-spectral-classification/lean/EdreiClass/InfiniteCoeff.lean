/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiClass.InfiniteSymbol
import Shields.Analysis.Calculus.TaylorCoeff
import EdreiClass.NoEscapeCoeff

/-!
# Taylor coefficients of the infinite-parameter numerator

`NoEscapeCoeff.no_escape_of_gamma_zero` consumes the Taylor coefficients of `A` and `C` as
hypotheses — `iteratedDeriv m A 0 = m! ((-1)^m eₘ)` with `eₘ > 0` from some index on.  For the
finite-parameter symbol those are Vieta's formulas.  For the infinite-parameter symbol of
`InfiniteSymbol` they are the limit of the partial products' coefficients, and that is what
this module supplies.

Identifying the limit with an infinite elementary symmetric function is **not** needed, and is
not done: the consumer uses only that the coefficient is a real number with the stated
derivative identity and that it is eventually positive.  So the coefficients are handled through
the partial products, whose coefficients obey a two-term recursion.

* `partialPoly` — `∏_{i<N} (1 + αᵢ X)`, with `partialPoly_coeff_succ` the recursion
  `c_{m+1}(N+1) = α_N · c_m(N) + c_{m+1}(N)`.
* `partialPoly_coeff_nonneg`, `partialPoly_coeff_ge` — every coefficient is nonnegative, and
  the `m`-th is at least `∏_{i<m} αᵢ` once `m ≤ N`.  **The second induction is on `N`, not on
  `m`**: stepping in `m` would need `α_N ≥ α_m`, which is false for a decreasing family, while
  stepping in `N` closes the top case `m = N+1` on the leading coefficient, where the recursion
  gives equality.

Sorry-free.
-/

open Filter Metric Set Topology

namespace EdreiClass

variable {α : ℕ → ℝ}

/-! ### The partial products as polynomials -/

/-- `∏_{i<N} (1 + αᵢ X)`. -/
noncomputable def partialPoly (α : ℕ → ℝ) (N : ℕ) : Polynomial ℝ :=
  ∏ i ∈ Finset.range N, (Polynomial.C (α i) * Polynomial.X + 1)

@[simp] theorem partialPoly_zero (α : ℕ → ℝ) : partialPoly α 0 = 1 := by
  simp [partialPoly]

theorem partialPoly_succ (α : ℕ → ℝ) (N : ℕ) :
    partialPoly α (N + 1) = partialPoly α N * (Polynomial.C (α N) * Polynomial.X + 1) := by
  rw [partialPoly, partialPoly, Finset.prod_range_succ]

@[simp] theorem partialPoly_coeff_zero (α : ℕ → ℝ) (N : ℕ) : (partialPoly α N).coeff 0 = 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [partialPoly_succ, mul_add, mul_one, Polynomial.coeff_add, ← mul_assoc, ih]
    simp

/-- The coefficient recursion `c_{m+1}(N+1) = α_N · c_m(N) + c_{m+1}(N)`. -/
theorem partialPoly_coeff_succ (α : ℕ → ℝ) (N m : ℕ) :
    (partialPoly α (N + 1)).coeff (m + 1)
      = α N * (partialPoly α N).coeff m + (partialPoly α N).coeff (m + 1) := by
  rw [partialPoly_succ, mul_add, mul_one, Polynomial.coeff_add, ← mul_assoc,
    Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
  ring

/-- Every coefficient of a partial product is nonnegative. -/
theorem partialPoly_coeff_nonneg (hα : ∀ i, 0 ≤ α i) (N : ℕ) :
    ∀ m, 0 ≤ (partialPoly α N).coeff m := by
  induction N with
  | zero =>
    intro m
    rcases m with _ | m <;> simp [Polynomial.coeff_one]
  | succ N ih =>
    intro m
    rcases m with _ | m
    · simp
    · rw [partialPoly_coeff_succ]
      have h1 := ih m
      have h2 := ih (m + 1)
      have h3 := hα N
      positivity

/-- The `m`-th coefficient is at least the product of the first `m` parameters once `m ≤ N`.
This is the bound that survives the limit and gives strict positivity there. -/
theorem partialPoly_coeff_ge (hα : ∀ i, 0 ≤ α i) :
    ∀ N m, m ≤ N → (∏ i ∈ Finset.range m, α i) ≤ (partialPoly α N).coeff m := by
  intro N
  induction N with
  | zero =>
    intro m hm
    obtain rfl : m = 0 := Nat.le_zero.mp hm
    simp
  | succ N ih =>
    intro m hm
    rcases m with _ | k
    · simp
    · have hk : k ≤ N := by omega
      rw [partialPoly_coeff_succ]
      have hbase : (∏ i ∈ Finset.range k, α i) ≤ (partialPoly α N).coeff k := ih k hk
      have hnn : 0 ≤ (partialPoly α N).coeff (k + 1) := partialPoly_coeff_nonneg hα N (k + 1)
      by_cases hcase : k + 1 ≤ N
      · -- the coefficient is already present at stage `N`
        have h2 : (∏ i ∈ Finset.range (k + 1), α i) ≤ (partialPoly α N).coeff (k + 1) :=
          ih (k + 1) hcase
        have h3 : 0 ≤ α N * (partialPoly α N).coeff k := by
          have := partialPoly_coeff_nonneg hα N k
          have := hα N
          positivity
        linarith
      · -- the top case `k = N`, where the recursion gives the leading coefficient
        have hkN : k = N := by omega
        subst hkN
        calc (∏ i ∈ Finset.range (k + 1), α i)
            = (∏ i ∈ Finset.range k, α i) * α k := Finset.prod_range_succ _ _
          _ ≤ (partialPoly α k).coeff k * α k := mul_le_mul_of_nonneg_right hbase (hα k)
          _ = α k * (partialPoly α k).coeff k := by ring
          _ ≤ α k * (partialPoly α k).coeff k + (partialPoly α k).coeff (k + 1) := by linarith

/-! ### Carrying locally uniform convergence to the derivatives

The only analytic input.  `TendstoLocallyUniformlyOn.deriv` steps once; iterating it needs the
iterated derivatives of the approximants to be holomorphic, which over `ℂ` is inherited. -/

/-- Locally uniform convergence is preserved by reindexing along a tendsto map. -/
theorem tendstoLocallyUniformlyOn_comp_tendsto {ι κ : Type*} {F : ι → ℂ → ℂ} {f : ℂ → ℂ}
    {s : Set ℂ} {l : Filter ι} {l' : Filter κ} {φ : κ → ι}
    (h : TendstoLocallyUniformlyOn F f l s) (hφ : Tendsto φ l' l) :
    TendstoLocallyUniformlyOn (fun k => F (φ k)) f l' s := by
  intro u hu x hx
  obtain ⟨t, ht, hev⟩ := h u hu x hx
  exact ⟨t, ht, hφ.eventually hev⟩

/-- **Locally uniform convergence carries to every iterated derivative.** -/
theorem tendstoLocallyUniformlyOn_iteratedDeriv {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hFd : ∀ n, Differentiable ℂ (F n))
    (h : TendstoLocallyUniformlyOn F f atTop U) :
    ∀ m, TendstoLocallyUniformlyOn (fun n => iteratedDeriv m (F n)) (iteratedDeriv m f) atTop U
  | 0 => by simpa [iteratedDeriv_zero] using h
  | m + 1 => by
    have hm := tendstoLocallyUniformlyOn_iteratedDeriv hU hFd h m
    have hd := hm.deriv
      (.of_forall fun n => (Shields.differentiable_iteratedDeriv (hFd n) m).differentiableOn) hU
    simpa only [iteratedDeriv_succ, Function.comp_def] using hd

/-! ### The partial products as complex polynomial functions -/

/-- The partial product with complex coefficients. -/
noncomputable def partialPolyC (α : ℕ → ℝ) (N : ℕ) : Polynomial ℂ :=
  (partialPoly α N).map (algebraMap ℝ ℂ)

theorem partialPolyC_coeff (α : ℕ → ℝ) (N m : ℕ) :
    (partialPolyC α N).coeff m = ((partialPoly α N).coeff m : ℂ) := by
  rw [partialPolyC, Polynomial.coeff_map]
  rfl

theorem partialPolyC_eval (α : ℕ → ℝ) (N : ℕ) (z : ℂ) :
    (partialPolyC α N).eval z = ∏ i ∈ Finset.range N, (1 + (α i : ℂ) * z) := by
  rw [partialPolyC, partialPoly, Polynomial.map_prod, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [Polynomial.map_add, Polynomial.map_mul]
  ring

theorem differentiable_partialPolyC (α : ℕ → ℝ) (N : ℕ) :
    Differentiable ℂ fun z => (partialPolyC α N).eval z := by
  fun_prop

/-! ### The limit of the coefficients -/

/-- The partial products converge to `A₊` locally uniformly on every ball. -/
theorem tendstoLocallyUniformlyOn_partialPolyC (hα : ∀ i, 0 < α i) (hsum : Summable α) (R : ℝ) :
    TendstoLocallyUniformlyOn (fun N => fun z => (partialPolyC α N).eval z) (numerInf α)
      atTop (ball (0 : ℂ) R) := by
  have h := hasProdLocallyUniformlyOn_canonical
    (a := numerRoot α) (summable_norm_numerRoot_inv hα hsum) R
  rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at h
  have h' := tendstoLocallyUniformlyOn_comp_tendsto h tendsto_finset_range
  refine (h'.congr fun N z _ => ?_).congr_right fun z _ => ?_
  · rw [partialPolyC_eval]
    exact Finset.prod_congr rfl fun i _ => by
      rw [one_add_eq hα z i, one_sub_div_eq]
  · rw [numerInf_eq hα z, canonicalProduct]
    exact tprod_congr fun i => (one_sub_div_eq (numerRoot α) z i).symm

/-- The Taylor coefficients of `A₊` are the limits of the partial products' coefficients. -/
theorem tendsto_partialPoly_coeff (hα : ∀ i, 0 < α i) (hsum : Summable α) (m : ℕ) :
    Tendsto (fun N => (((partialPoly α N).coeff m : ℝ) : ℂ)) atTop
      (𝓝 (iteratedDeriv m (numerInf α) 0 / (Nat.factorial m : ℂ))) := by
  have hball : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
  have hconv := tendstoLocallyUniformlyOn_iteratedDeriv (U := ball (0 : ℂ) 1) isOpen_ball
    (fun N => differentiable_partialPolyC α N)
    (tendstoLocallyUniformlyOn_partialPolyC hα hsum 1) m
  have hpt := hconv.tendsto_at hball
  have hfac : (Nat.factorial m : ℂ) ≠ 0 := by
    exact_mod_cast Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hval : ∀ N, iteratedDeriv m (fun z => (partialPolyC α N).eval z) 0
      = (Nat.factorial m : ℂ) * (((partialPoly α N).coeff m : ℝ) : ℂ) := by
    intro N
    rw [NoEscapeCoeff.iteratedDeriv_eval_zero, partialPolyC_coeff]
  have : Tendsto (fun N => (Nat.factorial m : ℂ) * (((partialPoly α N).coeff m : ℝ) : ℂ))
      atTop (𝓝 (iteratedDeriv m (numerInf α) 0)) := by
    simpa only [hval] using hpt
  have hdiv := this.div_const (Nat.factorial m : ℂ)
  refine hdiv.congr fun N => ?_
  field_simp

/-! ### Reflection

`no_escape_of_gamma_zero` takes `A` with *alternating* coefficients, `(-1)^m eₘ` — that is,
`A(z) = ∏(1 - αᵢz)`, which is `A₊` reflected.  Reflecting multiplies the `m`-th Taylor
coefficient by `(-1)^m`. -/

theorem iteratedDeriv_neg_fun (g : ℂ → ℂ) :
    ∀ m, iteratedDeriv m (fun z => -(g z)) = fun z => -(iteratedDeriv m g z)
  | 0 => by simp [iteratedDeriv_zero]
  | m + 1 => by
    have hd : deriv (fun z => -(g z)) = fun z => -(deriv g z) := by
      funext z
      simp
    rw [iteratedDeriv_succ', hd, iteratedDeriv_neg_fun (deriv g) m, ← iteratedDeriv_succ']

/-- **Reflection multiplies the `m`-th Taylor coefficient by `(-1)^m`.**  This is Mathlib's
`iteratedDeriv_comp_neg` at the origin, where `-0 = 0` collapses the two sides to the same
point; no differentiability is needed. -/
theorem iteratedDeriv_comp_neg_zero (f : ℂ → ℂ) (m : ℕ) :
    iteratedDeriv m (fun z => f (-z)) 0 = (-1 : ℂ) ^ m * iteratedDeriv m f 0 := by
  simpa using _root_.iteratedDeriv_comp_neg m f 0

/-! ### The bridge -/

/-- **The coefficient bridge.**  `A₊` has real Taylor coefficients, every one of them positive,
with the derivative identity `no_escape_of_gamma_zero` consumes — and its reflection
`z ↦ A₊(-z) = ∏(1 - αᵢz)` has the alternating form that theorem's `A` is stated in. -/
theorem exists_taylorCoeff (hα : ∀ i, 0 < α i) (hsum : Summable α) :
    ∃ ea : ℕ → ℝ,
      (∀ m, iteratedDeriv m (numerInf α) 0 = (Nat.factorial m : ℂ) * (ea m : ℂ)) ∧
      (∀ m, iteratedDeriv m (fun z => numerInf α (-z)) 0
        = (Nat.factorial m : ℂ) * ((-1) ^ m * (ea m : ℂ))) ∧
      (∀ m, 0 < ea m) := by
  classical
  set L : ℕ → ℂ := fun m => iteratedDeriv m (numerInf α) 0 / (Nat.factorial m : ℂ) with hL
  have hfac : ∀ m : ℕ, (Nat.factorial m : ℂ) ≠ 0 := fun m => by
    exact_mod_cast Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  -- the limit is real, and bounded below by the product of the first `m` parameters
  have hkey : ∀ m, (L m).im = 0 ∧ (∏ i ∈ Finset.range m, α i) ≤ (L m).re := by
    intro m
    have hlim := tendsto_partialPoly_coeff hα hsum m
    constructor
    · have h1 : Tendsto (fun N => (((partialPoly α N).coeff m : ℝ) : ℂ).im) atTop (𝓝 (L m).im) :=
        (Complex.continuous_im.tendsto (L m)).comp hlim
      simp only [Complex.ofReal_im] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
    · have hre : Tendsto (fun N => (partialPoly α N).coeff m) atTop (𝓝 (L m).re) := by
        have h2 := (Complex.continuous_re.tendsto (L m)).comp hlim
        simpa [Function.comp_def] using h2
      refine ge_of_tendsto hre (Filter.eventually_atTop.mpr ⟨m, fun N hN => ?_⟩)
      exact partialPoly_coeff_ge (fun i => (hα i).le) N m hN
  have hreal : ∀ m, ((L m).re : ℂ) = L m := fun m =>
    Complex.ext (by simp) (by simp [(hkey m).1])
  have hcancel : ∀ m : ℕ, (Nat.factorial m : ℂ) * L m = iteratedDeriv m (numerInf α) 0 := by
    intro m
    rw [hL, ← mul_div_assoc, mul_comm, mul_div_assoc, div_self (hfac m), mul_one]
  refine ⟨fun m => (L m).re, fun m => ?_, fun m => ?_, fun m => ?_⟩
  · rw [hreal m, hcancel m]
  · rw [iteratedDeriv_comp_neg_zero _ m, hreal m,
      show (Nat.factorial m : ℂ) * ((-1) ^ m * L m) = (-1) ^ m * ((Nat.factorial m : ℂ) * L m)
        by ring, hcancel m]
  · exact lt_of_lt_of_le (Finset.prod_pos fun i _ => hα i) (hkey m).2

/-! ### `lem:no-escape` at `γ = 0`, on the infinite-parameter symbol

Everything `NoEscapeCoeff.no_escape_of_gamma_zero` asks for is now available for the objects of
`InfiniteSymbol`, so the lemma applies to them rather than to a hypothetical family. -/

/-- The reflected numerator is entire. -/
theorem differentiable_numerInf_neg (hα : ∀ i, 0 < α i) (hsum : Summable α) :
    Differentiable ℂ fun z => numerInf α (-z) :=
  (differentiable_numerInf hα hsum).comp differentiable_neg

/-- The reflected numerator has minimal exponential type. -/
theorem exists_bound_numerInf_neg (hα : ∀ i, 0 < α i) (hsum : Summable α) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ z, ‖numerInf α (-z)‖ ≤ M * Real.exp (ε * ‖z‖) := by
  obtain ⟨M, hM, hbd⟩ := exists_bound_numerInf_minimalType hα hsum hε
  exact ⟨M, hM, fun z => by simpa using hbd (-z)⟩

/-- **`lem:no-escape` at `γ = 0`, both parameter families infinite.**  For the infinite-parameter
Schoenberg--Edrei data, `A + qC` with `A(z) = ∏(1 - αᵢz)` and `C(z) = ∏(1 + βⱼz)` has infinitely
many zeros.

This is the conclusion the paper draws, now on the objects it is about: `NoEscapeCoeff` proved it
from coefficient hypotheses, and every one of those is discharged here — entirety and minimal
type from `InfiniteSymbol`, the Taylor coefficients and their positivity from
`exists_taylorCoeff`. -/
theorem infinite_setOf_root_gamma_zero (hα : ∀ i, 0 < α i) (hsumα : Summable α)
    {β : ℕ → ℝ} (hβ : ∀ j, 0 < β j) (hsumβ : Summable β) (q : ℂ) :
    {z : ℂ | numerInf α (-z) + q * numerInf β z = 0}.Infinite := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  classical
  obtain ⟨ea, hea1, hea2, hea3⟩ := exists_taylorCoeff hα hsumα
  obtain ⟨eb, heb1, _, heb3⟩ := exists_taylorCoeff hβ hsumβ
  refine NoEscapeCoeff.no_escape_of_gamma_zero (A := fun z => numerInf α (-z))
    (C := numerInf β) (ea := ea) (eb := eb) (q := q) (M := 0) (s := hfin.toFinset)
    (differentiable_numerInf_neg hα hsumα) (differentiable_numerInf hβ hsumβ)
    hea2 heb1 (fun m _ => hea3 m) (fun m _ => (heb3 m).le)
    (fun z hz => hfin.mem_toFinset.mpr hz) ?_
  intro ε hε
  obtain ⟨M₁, hM₁, hb₁⟩ := exists_bound_numerInf_neg hα hsumα hε
  obtain ⟨M₂, hM₂, hb₂⟩ := exists_bound_numerInf_minimalType hβ hsumβ hε
  refine ⟨M₁ + ‖q‖ * M₂, by positivity, fun z => ?_⟩
  have hexp : (0 : ℝ) < Real.exp (ε * ‖z‖) := Real.exp_pos _
  calc ‖numerInf α (-z) + q * numerInf β z‖
      ≤ ‖numerInf α (-z)‖ + ‖q * numerInf β z‖ := norm_add_le _ _
    _ = ‖numerInf α (-z)‖ + ‖q‖ * ‖numerInf β z‖ := by rw [norm_mul]
    _ ≤ M₁ * Real.exp (ε * ‖z‖) + ‖q‖ * (M₂ * Real.exp (ε * ‖z‖)) := by
        gcongr
        · exact hb₁ z
        · exact hb₂ z
    _ = (M₁ + ‖q‖ * M₂) * Real.exp (ε * ‖z‖) := by ring

/-! ### Non-vacuity

The coefficient bridge is not vacuous: the geometric family of `InfiniteSymbol` satisfies both
hypotheses, so `exists_taylorCoeff` and `infinite_setOf_root_gamma_zero` apply to a genuine
infinite-parameter symbol rather than to an empty class. -/

theorem exists_taylorCoeff_geom :
    ∃ ea : ℕ → ℝ,
      (∀ m, iteratedDeriv m (numerInf fun i : ℕ => ((2 : ℝ)⁻¹) ^ i) 0
        = (Nat.factorial m : ℂ) * (ea m : ℂ)) ∧ ∀ m, 0 < ea m := by
  obtain ⟨ea, h1, _, h3⟩ := exists_taylorCoeff pos_geom_half summable_geom_half
  exact ⟨ea, h1, h3⟩

/-- The conclusion holds for a genuine infinite-parameter symbol. -/
theorem infinite_setOf_root_gamma_zero_geom (q : ℂ) :
    {z : ℂ | numerInf (fun i : ℕ => ((2 : ℝ)⁻¹) ^ i) (-z)
      + q * numerInf (fun j : ℕ => ((2 : ℝ)⁻¹) ^ j) z = 0}.Infinite :=
  infinite_setOf_root_gamma_zero pos_geom_half summable_geom_half pos_geom_half
    summable_geom_half q

/-! ### Axiom footprint -/

/-- info: 'EdreiClass.partialPoly_coeff_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms partialPoly_coeff_ge

/-- info: 'EdreiClass.tendstoLocallyUniformlyOn_iteratedDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendstoLocallyUniformlyOn_iteratedDeriv

/-- info: 'EdreiClass.tendsto_partialPoly_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_partialPoly_coeff

/-- info: 'EdreiClass.iteratedDeriv_comp_neg_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms iteratedDeriv_comp_neg_zero

/-- info: 'EdreiClass.exists_taylorCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_taylorCoeff

/-- info: 'EdreiClass.infinite_setOf_root_gamma_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms infinite_setOf_root_gamma_zero

/-- info: 'EdreiClass.infinite_setOf_root_gamma_zero_geom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms infinite_setOf_root_gamma_zero_geom

end EdreiClass
