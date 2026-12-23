/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.LevelCountExact

/-!
# Every level is attained infinitely often

Formalizes `../shields-2026-exterior-sinc-hierarchies.tex`, §4 `lem:infinite-levels`: for every
`a ∈ ℂ` the equation `f(z) = a` has infinitely many solutions.

The paper cites Hadamard factorization for the step `f - a = P·e^{Az+B}`.  The pinned Mathlib
carries no Hadamard theorem, and none is needed: what the argument consumes is only that a
*nonvanishing* entire function of order at most one is `c·e^{Az}`, and that follows from three
things Mathlib does carry.

* A **global primitive** (`Differentiable.isExactOn_univ`) turns `g'/g` into an entire `h` with
  `g = e^h`.  No branch cut and no logarithm of a function is involved: `g·e^{-h}` has zero
  derivative, and its value at the origin is `1`.
* **Borel--Carathéodory** (`Complex.borelCaratheodory`) converts the growth bound
  `‖g‖ ≤ D e^{C‖z‖}`, which caps `Re h = log‖g‖`, into a bound on `‖h‖` itself.
* A **Cauchy estimate** on a disk whose radius is proportional to `‖z‖` turns that into a bound
  on `h' = g'/g` that does not grow with the radius, so **Liouville** makes `h'` constant.

The rest is the paper's argument, with its asymptotics made finite.  At each zero `x_ν` of `f`,
`|f(x_ν) - a| = |a|` exactly, so `|P(x_ν)|·|c|·e^{(Re A)x_ν}` is pinned to a constant along a
sequence going to infinity.  Comparing that constant against `e^u ≥ 1 + u` (when `Re A > 0`),
against `e^u ≥ (u/(n+1))^{n+1}` (when `Re A < 0`), and against `|P(t)| ≥ (t - ρ)^n` (when
`Re A = 0` and `P` is nonconstant) bounds `x_ν`, which contradicts `x_ν → ∞`.  No limit is
taken: each case produces an explicit ceiling on `x_ν`.

What is left, `f = a + c·e^{Az}` with `Re A = 0`, has `|f(t) - a|` constant on the real axis,
where `f` is real.  A set of reals at a fixed distance from `a` has at most two elements, and
`f` takes `1` at `0`, `0` at `x_1`, and `1/2` in between.

## Main results

* `exists_poly_mul_of_finite_zeros` — an entire function with finitely many zeros is a
  polynomial times a nonvanishing entire function.
* `exists_global_log` — a nonvanishing entire function is `e^h` with `h` entire.
* `exists_const_mul_exp_of_exp_bound` — order at most one and nonvanishing gives `c·e^{Az}`.
  This is the Hadamard consequence the paper uses, obtained without Hadamard.
* `norm_lpSymbol_le` — the symbol has order at most one, with an explicit constant.
* `infinite_level` — **`lem:infinite-levels`**.

Sorry-free.
-/

open Complex Filter Metric Set Topology

namespace ExtSinc

/-! ### An entire function with finitely many zeros factors

`ArgumentPrinciple.exists_pow_factor` divides one zero out with its full
multiplicity and leaves the domain intact, so over `univ` it iterates. -/

private theorem exists_poly_mul_aux : ∀ (m : ℕ) (F : ℂ → ℂ), Differentiable ℂ F →
    (∃ w₀, F w₀ ≠ 0) → {z | F z = 0}.Finite → {z | F z = 0}.ncard ≤ m →
    ∃ (n : ℕ) (w : ℕ → ℂ) (g : ℂ → ℂ), Differentiable ℂ g ∧ (∀ z, g z ≠ 0) ∧
      ∀ z, F z = (∏ i ∈ Finset.range n, (z - w i)) * g z := by
  intro m
  induction m with
  | zero =>
    intro F hF _ hfin hcard
    have hempty : {z | F z = 0} = ∅ := (Set.ncard_eq_zero hfin).mp (Nat.le_zero.mp hcard)
    refine ⟨0, fun _ => 0, F, hF, fun z hz => ?_, by simp⟩
    have hmem : z ∈ {z | F z = 0} := hz
    rw [hempty] at hmem
    exact hmem
  | succ m ih =>
    intro F hF hne hfin hcard
    rcases Set.eq_empty_or_nonempty {z | F z = 0} with hempty | ⟨w, hw⟩
    · refine ⟨0, fun _ => 0, F, hF, fun z hz => ?_, by simp⟩
      have hmem : z ∈ {z | F z = 0} := hz
      rw [hempty] at hmem
      exact hmem
    · obtain ⟨w₀, hw₀⟩ := hne
      have hA : AnalyticOnNhd ℂ F Set.univ := fun z _ => hF.analyticAt z
      have hnz : ¬ ∀ᶠ z in nhds w, F z = 0 := fun hz =>
        hw₀ (hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
          (mem_univ w) hz (mem_univ w₀))
      obtain ⟨k, H, hH, hHw, hFH⟩ := exists_pow_factor hA (mem_univ w) hnz
      have hHdiff : Differentiable ℂ H := fun z => (hH z (mem_univ z)).differentiableAt
      have hsub : {z | H z = 0} ⊂ {z | F z = 0} := by
        constructor
        · intro z hz
          simp only [mem_ofPred_eq] at hz ⊢
          rw [hFH z, hz, mul_zero]
        · intro hcon
          exact hHw (hcon hw)
      have hlt : {z | H z = 0}.ncard ≤ m := by
        have := Set.ncard_lt_ncard hsub hfin
        omega
      obtain ⟨n, b, g, hg, hgne, hgeq⟩ := ih H hHdiff ⟨w, hHw⟩ (hfin.subset hsub.1) hlt
      refine ⟨n + k, fun i => if i < n then b i else w, g, hg, hgne, fun z => ?_⟩
      rw [hFH z, hgeq z, prod_range_add_pow n k b w z]
      ring

/-- **An entire function with finitely many zeros is a polynomial times a nonvanishing entire
function.** -/
theorem exists_poly_mul_of_finite_zeros (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hfin : {z | F z = 0}.Finite) (hne : ∃ w₀, F w₀ ≠ 0) :
    ∃ (n : ℕ) (w : ℕ → ℂ) (g : ℂ → ℂ), Differentiable ℂ g ∧ (∀ z, g z ≠ 0) ∧
      ∀ z, F z = (∏ i ∈ Finset.range n, (z - w i)) * g z :=
  exists_poly_mul_aux _ F hF hne hfin le_rfl

/-! ### A nonvanishing entire function is an exponential -/

/-- **A nonvanishing entire function is `e^h` for an entire `h`.**  No branch of the logarithm
is chosen: `g'/g` is entire, so it has a global primitive, and `g·e^{-h}` has zero derivative. -/
theorem exists_global_log {g : ℂ → ℂ} (hg : Differentiable ℂ g) (hg0 : ∀ z, g z ≠ 0) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ (∀ z, HasDerivAt h (deriv g z / g z) z) ∧
      ∀ z, g z = Complex.exp (h z) := by
  have hLdiff : Differentiable ℂ (fun z => deriv g z / g z) := (hg.deriv).div hg hg0
  obtain ⟨h, h0, hd⟩ := hLdiff.isExactOn_univ.with_val_at 0 (Complex.log (g 0))
  have hhd : ∀ z, HasDerivAt h (deriv g z / g z) z := fun z => hd z (mem_univ z)
  have hhdiff : Differentiable ℂ h := fun z => (hhd z).differentiableAt
  refine ⟨h, hhdiff, hhd, ?_⟩
  have hdiff : Differentiable ℂ fun w => g w * Complex.exp (-h w) := hg.mul (hhdiff.neg.cexp)
  have hzero : ∀ z, deriv (fun w => g w * Complex.exp (-h w)) z = 0 := by
    intro z
    have hgz := hg0 z
    have h1 : HasDerivAt (fun w => Complex.exp (-h w))
        (Complex.exp (-h z) * -(deriv g z / g z)) z := ((hhd z).neg).cexp
    have h2 := (hg z).hasDerivAt.fun_mul h1
    have hkey : g z * (deriv g z / g z) = deriv g z := by field_simp
    rw [h2.deriv]
    linear_combination (-Complex.exp (-h z)) * hkey
  intro z
  have hc := is_const_of_deriv_eq_zero hdiff hzero z 0
  simp only [h0, Complex.exp_neg, Complex.exp_log (hg0 0)] at hc
  have hne : Complex.exp (h z) ≠ 0 := Complex.exp_ne_zero _
  have hg00 : g 0 ≠ 0 := hg0 0
  field_simp at hc
  exact hc

/-- **Order at most one plus nonvanishing gives `c·e^{Az}`.**  This is the consequence of
Hadamard factorization the paper's argument consumes, obtained instead from
Borel--Carathéodory and Liouville. -/
theorem exists_const_mul_exp_of_exp_bound {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hg0 : ∀ z, g z ≠ 0) {C D : ℝ} (hC : 0 < C) (hD : 0 < D)
    (hbd : ∀ z, ‖g z‖ ≤ D * Real.exp (C * ‖z‖)) :
    ∃ A : ℂ, ∀ z, g z = g 0 * Complex.exp (A * z) := by
  obtain ⟨h, hhdiff, hhd, hgexp⟩ := exists_global_log hg hg0
  set K := ‖h 0‖ with hKdef
  have hK0 : 0 ≤ K := norm_nonneg _
  have hre : ∀ z, (h z).re = Real.log ‖g z‖ := fun z => by
    rw [hgexp z, Complex.norm_exp, Real.log_exp]
  set B := 8 * C + 2 * |Real.log D| + 2 + 3 * K with hBdef
  have hLbd : ∀ z₀ : ℂ, ‖deriv h z₀‖ ≤ B := by
    intro z₀
    set R := 4 * ‖z₀‖ + 4 with hRdef
    have hz₀R : ‖z₀‖ ≤ R / 4 := by rw [hRdef]; linarith [norm_nonneg z₀]
    have hR4 : (4 : ℝ) ≤ R := by rw [hRdef]; linarith [norm_nonneg z₀]
    have hRpos : 0 < R := by linarith
    set M := |Real.log D| + C * R + 1 with hMdef
    have hMpos : 0 < M := by
      have h1 : 0 ≤ |Real.log D| := abs_nonneg _
      nlinarith
    have hmaps : Set.MapsTo h (ball (0 : ℂ) R) {w : ℂ | w.re ≤ M} := by
      intro w hw
      rw [mem_ball_zero_iff] at hw
      simp only [mem_ofPred_eq, hre w]
      have h1 : Real.log ‖g w‖ ≤ Real.log (D * Real.exp (C * ‖w‖)) :=
        Real.log_le_log (norm_pos_iff.mpr (hg0 w)) (hbd w)
      rw [Real.log_mul (ne_of_gt hD) (Real.exp_ne_zero _), Real.log_exp] at h1
      have h2 : Real.log D ≤ |Real.log D| := le_abs_self _
      nlinarith [norm_nonneg w]
    have hhalf : ∀ w : ℂ, ‖w‖ ≤ R / 2 → ‖h w‖ ≤ 2 * M + 3 * K := by
      intro w hw
      have hwb : w ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff]; linarith
      have hbc := Complex.borelCaratheodory hMpos hhdiff.differentiableOn hmaps hRpos hwb
      have hden : 0 < R - ‖w‖ := by linarith
      have hA1 : 2 * M * ‖w‖ / (R - ‖w‖) ≤ 2 * M := by
        rw [div_le_iff₀ hden]
        nlinarith [norm_nonneg w, hMpos.le]
      have hA2 : ‖h 0‖ * (R + ‖w‖) / (R - ‖w‖) ≤ 3 * K := by
        rw [div_le_iff₀ hden, hKdef]
        nlinarith [norm_nonneg w, norm_nonneg (h 0)]
      linarith
    have hsphere : ∀ w ∈ sphere z₀ (R / 4), ‖h w‖ ≤ 2 * M + 3 * K := by
      intro w hw
      refine hhalf w ?_
      have hdist : ‖w - z₀‖ = R / 4 := by
        rw [← Complex.dist_eq]
        exact Metric.mem_sphere.mp hw
      have hle : ‖w‖ ≤ ‖w - z₀‖ + ‖z₀‖ := by simpa using norm_add_le (w - z₀) z₀
      rw [hdist] at hle
      linarith
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (by linarith : (0 : ℝ) < R / 4) (hhdiff.diffContOnCl) hsphere
    have hstep : (2 * M + 3 * K) / (R / 4) = 8 * C + (8 * |Real.log D| + 8 + 12 * K) / R := by
      rw [hMdef]
      field_simp
      ring
    rw [hstep] at hcauchy
    have hlast : (8 * |Real.log D| + 8 + 12 * K) / R ≤ 2 * |Real.log D| + 2 + 3 * K := by
      rw [div_le_iff₀ hRpos]
      nlinarith [abs_nonneg (Real.log D)]
    linarith
  have hbdd : Bornology.IsBounded (Set.range (deriv h)) := by
    rw [isBounded_iff_forall_norm_le]
    exact ⟨B, by rintro _ ⟨z, rfl⟩; exact hLbd z⟩
  obtain ⟨A, hA⟩ := hhdiff.deriv.exists_const_forall_eq_of_bounded hbdd
  refine ⟨A, fun z => ?_⟩
  have hlin : ∀ z : ℂ, h z = h 0 + A * z := by
    have hdiff : Differentiable ℂ fun w : ℂ => h w - A * w :=
      hhdiff.sub (differentiable_id.const_mul A)
    have hzero : ∀ z : ℂ, deriv (fun w : ℂ => h w - A * w) z = 0 := by
      intro z
      have hval : deriv g z / g z = A := by rw [← (hhd z).deriv]; exact hA z
      have h2 : HasDerivAt h A z := by rw [← hval]; exact hhd z
      have h1 : HasDerivAt (fun w : ℂ => A * w) A z := by
        simpa using (hasDerivAt_id' (x := z)).const_mul A
      rw [(h2.fun_sub h1).deriv, sub_self]
    intro z
    have hc := is_const_of_deriv_eq_zero hdiff hzero z 0
    simp only [mul_zero, sub_zero] at hc
    linear_combination hc
  rw [hgexp z, hlin z, Complex.exp_add, ← hgexp 0]

/-! ### The growth of the symbol -/

variable {γ : ℝ} {x : ℕ → ℝ}

/-- **The symbol has order at most one**, with an explicit constant. -/
theorem norm_lpSymbol_le (h : IsLPData γ x) (z : ℂ) :
    ‖lpSymbol γ x z‖ ≤ Real.exp ((γ + ∑' n, ‖((x n : ℝ) : ℂ)‖⁻¹) * ‖z‖) := by
  have hexp : ‖Complex.exp (-(γ : ℂ) * z)‖ ≤ Real.exp (γ * ‖z‖) := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have h1 : (-(γ : ℂ) * z).re = -(γ * z.re) := by simp
    have h2 : -z.re ≤ ‖z‖ := le_trans (neg_le_abs z.re) (Complex.abs_re_le_norm z)
    rw [h1]
    nlinarith [h.gamma_nonneg]
  have hprod := Shields.norm_canonicalProduct_le h.ne_zero h.summable_inv_norm z
  rw [lpSymbol, norm_mul]
  calc ‖Complex.exp (-(γ : ℂ) * z)‖ * ‖Shields.canonicalProduct (fun n => ((x n : ℝ) : ℂ)) z‖
      ≤ Real.exp (γ * ‖z‖) * Real.exp (‖z‖ * ∑' n, ‖((x n : ℝ) : ℂ)‖⁻¹) :=
        mul_le_mul hexp hprod (norm_nonneg _) (Real.exp_nonneg _)
    _ = Real.exp ((γ + ∑' n, ‖((x n : ℝ) : ℂ)‖⁻¹) * ‖z‖) := by
        rw [← Real.exp_add]; congr 1; ring

theorem lpSymbol_zero : lpSymbol γ x 0 = 1 := by
  rw [lpSymbol, Shields.canonicalProduct]
  simp

theorem lpReal_zero : lpReal γ x 0 = 1 := by
  rw [lpReal, show ((0 : ℝ) : ℂ) = 0 from Complex.ofReal_zero, lpSymbol_zero, Complex.one_re]

/-! ### `e^u` beats every polynomial, with an explicit witness -/

/-- `(u/(m+1))^{m+1} ≤ e^u` for `u ≥ 0`: apply `1 + v ≤ e^v` at `v = u/(m+1)` and raise to the
`(m+1)`-st power.  This is the only fact about exponential growth the level count needs, and it
replaces a limit with an inequality. -/
theorem pow_div_le_exp {u : ℝ} (hu : 0 ≤ u) (m : ℕ) :
    (u / (m + 1)) ^ (m + 1) ≤ Real.exp u := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h0 : (0 : ℝ) ≤ u / (m + 1) := by positivity
  have h1 : u / (m + 1) ≤ Real.exp (u / (m + 1)) := by
    have := Real.add_one_le_exp (u / (m + 1))
    linarith
  calc (u / (m + 1)) ^ (m + 1) ≤ (Real.exp (u / (m + 1))) ^ (m + 1) :=
        pow_le_pow_left₀ h0 h1 _
    _ = Real.exp u := by
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp
        push_cast
        ring

/-! ### Every level is attained infinitely often -/

/-- **Paper §4 `lem:infinite-levels`.**  For every `a`, the equation `f(z) = a` has infinitely
many solutions. -/
theorem infinite_level (h : IsLPOrdered γ x) (a : ℂ) :
    {z : ℂ | lpSymbol γ x z = a}.Infinite := by
  classical
  rcases eq_or_ne a 0 with rfl | ha
  · refine Set.Infinite.mono (s := Set.range fun n => ((x n : ℝ) : ℂ)) ?_ ?_
    · rintro _ ⟨n, rfl⟩
      exact (lpSymbol_eq_zero_iff h.toIsLPData _).mpr ⟨n, rfl⟩
    · exact Set.infinite_range_of_injective
        (fun p q hpq => h.injective (by exact_mod_cast hpq))
  · by_contra hcon
    rw [Set.not_infinite] at hcon
    have hane : 0 < ‖a‖ := norm_pos_iff.mpr ha
    set F : ℂ → ℂ := fun z => lpSymbol γ x z - a with hFdef
    have hFzero : {z | F z = 0} = {z : ℂ | lpSymbol γ x z = a} := by
      ext z; simp [hFdef, sub_eq_zero]
    have hFfin : {z | F z = 0}.Finite := by rw [hFzero]; exact hcon
    have hFdiff : Differentiable ℂ F := (differentiable_lpSymbol h.toIsLPData).sub_const a
    have hFx : ∀ k : ℕ, F ((x k : ℝ) : ℂ) = -a := fun k => by
      simp only [hFdef]
      rw [(lpSymbol_eq_zero_iff h.toIsLPData _).mpr ⟨k, rfl⟩, zero_sub]
    obtain ⟨n, w, g, hgd, hgne, hgeq⟩ :=
      exists_poly_mul_of_finite_zeros F hFdiff hFfin ⟨_, by rw [hFx 0]; simpa using ha⟩
    -- ### the polynomial factor
    set ρ := ∑ i ∈ Finset.range n, ‖w i‖ with hρdef
    have hρ0 : 0 ≤ ρ := Finset.sum_nonneg fun i _ => norm_nonneg _
    have hwρ : ∀ i ∈ Finset.range n, ‖w i‖ ≤ ρ := fun i hi =>
      Finset.single_le_sum (f := fun i => ‖w i‖) (fun j _ => norm_nonneg _) hi
    have hQle : ∀ z : ℂ, ‖∏ i ∈ Finset.range n, (z - w i)‖ ≤ (‖z‖ + ρ) ^ n := by
      intro z
      rw [norm_prod]
      calc ∏ i ∈ Finset.range n, ‖z - w i‖ ≤ ∏ _i ∈ Finset.range n, (‖z‖ + ρ) := by
            refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i hi => ?_
            calc ‖z - w i‖ ≤ ‖z‖ + ‖w i‖ := norm_sub_le _ _
              _ ≤ ‖z‖ + ρ := by linarith [hwρ i hi]
        _ = (‖z‖ + ρ) ^ n := by rw [Finset.prod_const, Finset.card_range]
    have hQge : ∀ z : ℂ, ρ ≤ ‖z‖ → (‖z‖ - ρ) ^ n ≤ ‖∏ i ∈ Finset.range n, (z - w i)‖ := by
      intro z hz
      rw [norm_prod]
      calc (‖z‖ - ρ) ^ n = ∏ _i ∈ Finset.range n, (‖z‖ - ρ) := by
            rw [Finset.prod_const, Finset.card_range]
        _ ≤ ∏ i ∈ Finset.range n, ‖z - w i‖ := by
            refine Finset.prod_le_prod₀ (fun i _ => by linarith) fun i hi => ?_
            have h1 : ‖z‖ - ‖w i‖ ≤ ‖z - w i‖ := norm_sub_norm_le _ _
            linarith [hwρ i hi]
    -- ### the growth of the nonvanishing factor
    set C₀ := γ + ∑' k, ‖((x k : ℝ) : ℂ)‖⁻¹ with hC₀def
    have hC₀0 : 0 ≤ C₀ := by
      refine add_nonneg h.gamma_nonneg (tsum_nonneg fun k => ?_)
      positivity
    set C := C₀ + 1 with hCdef
    have hCpos : 0 < C := by linarith
    have hQone : ∀ z : ℂ, ρ + 1 ≤ ‖z‖ → (1 : ℝ) ≤ ‖∏ i ∈ Finset.range n, (z - w i)‖ := by
      intro z hz
      refine le_trans ?_ (hQge z (by linarith))
      exact one_le_pow₀ (by linarith)
    obtain ⟨D₁, hD₁⟩ := (isCompact_closedBall (0 : ℂ) (ρ + 1)).exists_bound_of_continuousOn
      hgd.continuous.continuousOn
    set D := max D₁ (1 + ‖a‖) + 1 with hDdef
    have hDpos : 0 < D := by
      have h1 : (0 : ℝ) ≤ max D₁ (1 + ‖a‖) :=
        le_trans (by positivity) (le_max_right D₁ (1 + ‖a‖))
      linarith
    have hbd : ∀ z, ‖g z‖ ≤ D * Real.exp (C * ‖z‖) := by
      intro z
      have hexp1 : (1 : ℝ) ≤ Real.exp (C * ‖z‖) := Real.one_le_exp (by positivity)
      rcases le_or_gt ‖z‖ (ρ + 1) with hle | hgt
      · have h1 : ‖g z‖ ≤ D₁ := hD₁ z (by rw [Metric.mem_closedBall, dist_zero_right]; exact hle)
        have h2 : D₁ ≤ D := by rw [hDdef]; linarith [le_max_left D₁ (1 + ‖a‖)]
        nlinarith
      · have hq := hQone z hgt.le
        have h1 : ‖g z‖ ≤ ‖F z‖ := by
          rw [hgeq z, norm_mul]
          nlinarith [norm_nonneg (g z)]
        have h2 : ‖F z‖ ≤ Real.exp (C₀ * ‖z‖) + ‖a‖ := by
          simp only [hFdef]
          exact le_trans (norm_sub_le _ _) (by linarith [norm_lpSymbol_le h.toIsLPData z])
        have h3 : Real.exp (C₀ * ‖z‖) ≤ Real.exp (C * ‖z‖) :=
          Real.exp_le_exp.mpr (by nlinarith [norm_nonneg z])
        have h4 : 1 + ‖a‖ ≤ D := by rw [hDdef]; linarith [le_max_right D₁ (1 + ‖a‖)]
        nlinarith [norm_nonneg a]
    obtain ⟨A, hA⟩ := exists_const_mul_exp_of_exp_bound hgd hgne hCpos hDpos hbd
    -- ### the identity pinned at the zeros
    set c₀ := ‖g 0‖ with hc₀def
    have hc₀pos : 0 < c₀ := norm_pos_iff.mpr (hgne 0)
    have hxpos : ∀ k, 0 < x k := h.pos
    have hnormx : ∀ k : ℕ, ‖((x k : ℝ) : ℂ)‖ = x k := fun k => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hxpos k)]
    have hpin : ∀ k : ℕ, ‖∏ i ∈ Finset.range n, (((x k : ℝ) : ℂ) - w i)‖ * c₀
        * Real.exp (A.re * x k) = ‖a‖ := by
      intro k
      have h2 := hgeq ((x k : ℝ) : ℂ)
      rw [hFx k, hA ((x k : ℝ) : ℂ)] at h2
      have h3 : ‖(-a : ℂ)‖ = ‖∏ i ∈ Finset.range n, (((x k : ℝ) : ℂ) - w i)‖
          * (c₀ * ‖Complex.exp (A * ((x k : ℝ) : ℂ))‖) := by
        rw [h2, norm_mul, norm_mul, hc₀def]
      rw [Complex.norm_exp, show (A * ((x k : ℝ) : ℂ)).re = A.re * x k by simp, norm_neg] at h3
      linarith
    have hxtop : Tendsto x atTop atTop := tendsto_atTop_of_isLPData h.toIsLPData
    -- ### `Re A = 0`
    have hAre : A.re = 0 := by
      by_contra hAne
      rcases lt_or_gt_of_ne hAne with hneg | hpos
      · -- the exponential decays faster than any polynomial grows
        set β := -A.re with hβdef
        have hβpos : 0 < β := by rw [hβdef]; linarith
        set S := (β / ((n : ℝ) + 1)) ^ (n + 1) with hSdef
        have hSpos : 0 < S := by rw [hSdef]; positivity
        set T := max (max ρ 1) (c₀ * 2 ^ n / (‖a‖ * S) + 1) with hTdef
        obtain ⟨N, hN⟩ := (hxtop.eventually_ge_atTop T).exists
        set t := x N with htdef
        have htT : T ≤ t := hN
        have htρ : ρ ≤ t := le_trans (le_trans (le_max_left ρ 1) (le_max_left _ _)) htT
        have ht1 : (1 : ℝ) ≤ t := le_trans (le_trans (le_max_right ρ 1) (le_max_left _ _)) htT
        have htpos : 0 < t := by linarith
        have hpn := hpin N
        have hq : ‖∏ i ∈ Finset.range n, (((x N : ℝ) : ℂ) - w i)‖ ≤ (t + ρ) ^ n := by
          have hqq := hQle ((x N : ℝ) : ℂ)
          rwa [hnormx N] at hqq
        have hexpid : Real.exp (A.re * t) * Real.exp (β * t) = 1 := by
          rw [← Real.exp_add, hβdef, show A.re * t + -A.re * t = 0 by ring, Real.exp_zero]
        have hkey : ‖a‖ * Real.exp (β * t) ≤ (t + ρ) ^ n * c₀ := by
          have h1 : ‖a‖ * Real.exp (β * t)
              = ‖∏ i ∈ Finset.range n, (((x N : ℝ) : ℂ) - w i)‖ * c₀ := by
            rw [← hpn, mul_assoc, hexpid, mul_one]
          rw [h1]
          exact mul_le_mul_of_nonneg_right hq hc₀pos.le
        have hexpb : S * t ^ (n + 1) ≤ Real.exp (β * t) := by
          have h1 : (β * t / ((n : ℝ) + 1)) ^ (n + 1) ≤ Real.exp (β * t) :=
            pow_div_le_exp (by positivity) n
          have h2 : (β * t / ((n : ℝ) + 1)) ^ (n + 1) = S * t ^ (n + 1) := by
            rw [hSdef, ← mul_pow]
            congr 1
            field_simp
          linarith [h1, h2]
        have hpoly : (t + ρ) ^ n ≤ 2 ^ n * t ^ n := by
          have h1 : (t + ρ) ^ n ≤ (2 * t) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
          rwa [mul_pow] at h1
        have htn : (0 : ℝ) < t ^ n := by positivity
        have hchain : ‖a‖ * (S * t ^ (n + 1)) ≤ (2 ^ n * t ^ n) * c₀ :=
          calc ‖a‖ * (S * t ^ (n + 1)) ≤ ‖a‖ * Real.exp (β * t) :=
                mul_le_mul_of_nonneg_left hexpb hane.le
            _ ≤ (t + ρ) ^ n * c₀ := hkey
            _ ≤ (2 ^ n * t ^ n) * c₀ := mul_le_mul_of_nonneg_right hpoly hc₀pos.le
        have hbound : ‖a‖ * S * t ≤ c₀ * 2 ^ n := by
          refine le_of_mul_le_mul_right ?_ htn
          calc (‖a‖ * S * t) * t ^ n = ‖a‖ * (S * t ^ (n + 1)) := by ring
            _ ≤ (2 ^ n * t ^ n) * c₀ := hchain
            _ = (c₀ * 2 ^ n) * t ^ n := by ring
        have hT2 : c₀ * 2 ^ n / (‖a‖ * S) + 1 ≤ t := le_trans (le_max_right _ _) htT
        have hprodpos : 0 < ‖a‖ * S := mul_pos hane hSpos
        have hdiv : c₀ * 2 ^ n / (‖a‖ * S) ≤ t - 1 := by linarith
        rw [div_le_iff₀ hprodpos] at hdiv
        nlinarith [hbound, hdiv, hprodpos]
      · -- the exponential grows and the polynomial does not shrink
        set T := max (ρ + 1) (‖a‖ / (c₀ * A.re) + 1) with hTdef
        obtain ⟨N, hN⟩ := (hxtop.eventually_ge_atTop T).exists
        set t := x N with htdef
        have htT : T ≤ t := hN
        have htρ : ρ + 1 ≤ t := le_trans (le_max_left _ _) htT
        have hpn := hpin N
        have hq : (1 : ℝ) ≤ ‖∏ i ∈ Finset.range n, (((x N : ℝ) : ℂ) - w i)‖ := by
          refine hQone ((x N : ℝ) : ℂ) ?_
          rw [hnormx N]
          exact htρ
        have hexpb : 1 + A.re * t ≤ Real.exp (A.re * t) := by
          have := Real.add_one_le_exp (A.re * t)
          linarith
        have hkey : c₀ * (1 + A.re * t) ≤ ‖a‖ :=
          calc c₀ * (1 + A.re * t) ≤ c₀ * Real.exp (A.re * t) :=
                mul_le_mul_of_nonneg_left hexpb hc₀pos.le
            _ ≤ ‖∏ i ∈ Finset.range n, (((x N : ℝ) : ℂ) - w i)‖ * c₀
                  * Real.exp (A.re * t) := by
                have h1 : c₀ ≤ ‖∏ i ∈ Finset.range n, (((x N : ℝ) : ℂ) - w i)‖ * c₀ := by
                  nlinarith [hc₀pos.le]
                exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
            _ = ‖a‖ := hpn
        have hT2 : ‖a‖ / (c₀ * A.re) + 1 ≤ t := le_trans (le_max_right _ _) htT
        have hprodpos : 0 < c₀ * A.re := mul_pos hc₀pos hpos
        have hdiv : ‖a‖ / (c₀ * A.re) ≤ t - 1 := by linarith
        rw [div_le_iff₀ hprodpos] at hdiv
        nlinarith [hkey, hdiv, hc₀pos, hprodpos]
    -- ### the polynomial is constant
    have hn0 : n = 0 := by
      by_contra hn
      have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      set T := max (ρ + 1) (ρ + ‖a‖ / c₀ + 1) with hTdef
      obtain ⟨N, hN⟩ := (hxtop.eventually_ge_atTop T).exists
      set t := x N with htdef
      have htT : T ≤ t := hN
      have htρ : ρ + 1 ≤ t := le_trans (le_max_left _ _) htT
      have hpn := hpin N
      rw [hAre, zero_mul, Real.exp_zero, mul_one] at hpn
      have hq : (t - ρ) ^ n ≤ ‖∏ i ∈ Finset.range n, (((x N : ℝ) : ℂ) - w i)‖ := by
        have := hQge ((x N : ℝ) : ℂ) (by rw [hnormx N]; linarith)
        rwa [hnormx N] at this
      have hlow : t - ρ ≤ (t - ρ) ^ n := by
        calc t - ρ = (t - ρ) ^ 1 := (pow_one _).symm
          _ ≤ (t - ρ) ^ n := pow_le_pow_right₀ (by linarith) hn1
      have hT2 : ρ + ‖a‖ / c₀ + 1 ≤ t := le_trans (le_max_right _ _) htT
      have hdiv : ‖a‖ / c₀ ≤ t - ρ - 1 := by linarith
      rw [div_le_iff₀ hc₀pos] at hdiv
      nlinarith [hpn, mul_le_mul_of_nonneg_right hq hc₀pos.le,
        mul_le_mul_of_nonneg_right hlow hc₀pos.le, hc₀pos]
    -- ### the reality contradiction
    subst hn0
    have hFeq : ∀ z : ℂ, lpSymbol γ x z - a = g 0 * Complex.exp (A * z) := by
      intro z
      have := hgeq z
      rw [hA z] at this
      simpa [hFdef] using this
    have hnormsq : ∀ v : ℝ, (v - a.re) ^ 2 + a.im ^ 2 = c₀ ^ 2 →
        (v - a.re) ^ 2 + a.im ^ 2 = c₀ ^ 2 := fun _ hv => hv
    have hlevel : ∀ t : ℝ, (lpReal γ x t - a.re) ^ 2 + a.im ^ 2 = c₀ ^ 2 := by
      intro t
      have h1 := hFeq ((t : ℝ) : ℂ)
      rw [← ofReal_lpReal h.toIsLPData t] at h1
      have h2 : ‖((lpReal γ x t : ℝ) : ℂ) - a‖ = c₀ := by
        rw [h1, norm_mul, Complex.norm_exp,
          show (A * ((t : ℝ) : ℂ)).re = A.re * t by simp, hAre, zero_mul, Real.exp_zero,
          mul_one, hc₀def]
      have h3 : ‖((lpReal γ x t : ℝ) : ℂ) - a‖ ^ 2 = c₀ ^ 2 := by rw [h2]
      rw [Complex.sq_norm, Complex.normSq_apply] at h3
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im] at h3
      nlinarith [h3]
    -- three real values of `f`, all at distance `c₀` from `a`
    have hv1 : lpReal γ x 0 = 1 := lpReal_zero
    have hv0 : lpReal γ x (x 0) = 0 := (lpReal_eq_zero_iff h.toIsLPData _).mpr ⟨0, rfl⟩
    obtain ⟨t, -, hvhalf⟩ : ∃ t ∈ Icc (0 : ℝ) (x 0), lpReal γ x t = 1 / 2 := by
      have hcont : ContinuousOn (lpReal γ x) (Icc (0 : ℝ) (x 0)) :=
        (continuous_lpReal h.toIsLPData).continuousOn
      have hmem : (1 / 2 : ℝ) ∈ Icc (lpReal γ x (x 0)) (lpReal γ x 0) := by
        rw [hv0, hv1]; constructor <;> norm_num
      exact intermediate_value_Icc' (h.pos 0).le hcont hmem
    have e1 := hlevel 0
    have e2 := hlevel (x 0)
    have e3 := hlevel t
    rw [hv1] at e1
    rw [hv0] at e2
    rw [hvhalf] at e3
    nlinarith [e1, e2, e3]

/-! ### Axiom footprint -/

/--
info: 'ExtSinc.exists_poly_mul_of_finite_zeros' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms exists_poly_mul_of_finite_zeros

/-- info: 'ExtSinc.exists_global_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_global_log

/--
info: 'ExtSinc.exists_const_mul_exp_of_exp_bound' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms exists_const_mul_exp_of_exp_bound

/-- info: 'ExtSinc.norm_lpSymbol_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_lpSymbol_le

/-- info: 'ExtSinc.infinite_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms infinite_level

end ExtSinc
