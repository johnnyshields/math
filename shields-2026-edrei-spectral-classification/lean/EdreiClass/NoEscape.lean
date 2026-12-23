/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import EdreiClass.LevelSet
import EdreiClass.RadialRank

/-!
# Hadamard factorization at exponential type, and the finite-zero half of `lem:no-escape`

Formalizes `shields-2026-edrei-spectral-classification.tex`, §7 «Meromorphic exterior
asymptotics» (`subsec:asymptotic-nonomission`, `lem:no-escape`, `eq:fAC`, `eq:level`).

`EdreiClass.Switching` proves the coefficient obstruction of `lem:no-escape` and stops
there, recording the two steps before it — the reduction of a finite zero count to
`A + qC = Pe^{ct}`, and the indicator comparison that removes the exponential factor — as out
of reach.  **Both are reachable.**  The order-one Hadamard factorization the lemma needs is
assembled here from Mathlib primitives, and the indicator comparison is replaced by an
estimate on the two real rays that needs no indicator theory at all.

## Hadamard factorization

Mathlib carries no order, type or indicator theory of entire functions, but it carries every
ingredient of the order-one case:

* `exists_entire_log` — a zero-free entire `G` is `e^{g}`.  `G'/G` is entire and
  `Differentiable.isExactOn_univ` (Morera on `ℂ`) gives it a primitive; `Ge^{-g}` then has
  vanishing derivative.
* `exists_affine_of_expType` — if moreover `‖G‖ ≤ Me^{A‖z‖}` then `G = e^{cz+c₀}`.
  `Complex.borelCaratheodory` turns the one-sided bound `Re g ≤ log M + A‖z‖` into a two-sided
  bound on `‖g‖`, Cauchy's estimate makes `‖g'‖ ≤ 8A + O(1/R)` at every center, and Liouville
  finishes.
* `exists_pow_mul` and `exists_poly_mul` — an entire function with finitely many zeros is a
  polynomial times a zero-free entire function.  `analyticOrderAt` supplies the local
  factorization at one zero and the quotient glues to a global one; the zero set shrinks by a
  point at each peel.
* `exists_poly_exp` — the two combined: **entire, of exponential type, with finitely many
  zeros implies `Pe^{cz+c₀}`.**  The lower bound on `‖P‖` outside a disk that carries the
  growth estimate from `F` to `F/P` is `exists_norm_eval_ge`.

## `lem:no-escape`

* `no_escape_of_gamma_pos` and `infinite_setOf_levelRoot` — **the finite-zero half of
  `lem:no-escape` for `γ > 0`, unconditionally.**  The paper compares indicators; the same
  contradiction follows from the two real rays.  On the positive ray `|A(r)| ≤ ∏(1+α_ir)/e^{γr}`
  tends to `0` while `|C(r)| ≥ 1`, so `|A+qC|(r) ≥ ‖q‖/2`; on the negative ray
  `|A(-r)| ≥ e^{γr}` while `|C(-r)| ≤ ∏(1+β_jr)` is polynomial, so `|A+qC|(-r) ≥ e^{γr}/2`.
  Multiplying the two values cancels the exponential factor of `Pe^{cz+c₀}` outright —
  `P(r)P(-r)e^{2c₀}` — so a polynomial would have to dominate `e^{γr}`.  The four ray bounds
  are `norm_numerA_pos_le`, `exp_le_norm_numerA_neg`, `one_le_norm_denomC_pos`,
  `norm_denomC_neg_le`, and the exponential type of `eq:fAC` is `norm_numerA_le_exp` and
  `norm_denomC_le_exp`.
* `exists_poly_of_minimalType` — the `γ = 0` branch, where the paper's indicator vanishes
  identically: an entire function of *minimal* exponential type with finitely many zeros is a
  polynomial.  Along the ray `z_r = r‖c‖/c` the factor `e^{cz+c₀}` contributes `e^{r‖c‖}`,
  which minimal type forbids unless `c = 0`.

What is *not* closed for `γ = 0`: the passage from "`A + qC` is a polynomial function" to
"its Taylor coefficients are `(-1)^m e_m(α) + q e_m(β)`", which is the identification of the
coefficients of that polynomial with the power-series coefficients of `eq:fAC`.  That bridge is
`NoEscapeCoeff.coeff_eq_esymm`, and with it `NoEscapeCoeff.no_escape_of_gamma_zero` closes the
branch.

**The `γ = 0` branch cannot be stated on the `Fin a` / `Fin b` model, and not for a technical
reason.**  `eq:fAC` enters here through `Rigidity.numerA` and `Rigidity.denomC`, whose families
are finite; at `γ = 0` such a symbol is *rational*, `A + qC` is literally a polynomial, and it
has finitely many zeros — so `lem:no-escape`'s conclusion is false there, exactly as its
nonrationality hypothesis says it must be.  `γ > 0` is what makes the finite-family symbol
nonrational, which is why the `γ > 0` case instantiates and the `γ = 0` case does not.  The
latter is therefore stated for abstract entire `A`, `C` with prescribed Taylor coefficients, and
the positivity `0 < e_m(α)` for all large `m` **is** nonrationality written coefficientwise
(`NoEscapeCoeff.esymmFin_eq_zero_of_lt`: a finite family has `e_m = 0` beyond its size), not a
convenience.  What is not built is the canonical product over an infinite summable family being
entire of minimal type with those coefficients — infinite-product convergence over `ℂ`.

Sorry-free.
-/

open Set Filter Topology

namespace EdreiClass

namespace NoEscape

/-! ## An entire function with no zeros is an exponential -/

/-- **A zero-free entire function is `exp ∘ g` for an entire `g`.**  The logarithmic
derivative `G'/G` is entire, so it has a primitive `g` on `ℂ`; normalizing `g(0) = log G(0)`
makes `G e^{-g}` a function with vanishing derivative and value `1` at the origin. -/
theorem exists_entire_log {G : ℂ → ℂ} (hG : Differentiable ℂ G) (hne : ∀ z, G z ≠ 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, G z = Complex.exp (g z) := by
  have hlog : Differentiable ℂ (fun z => deriv G z / G z) := hG.deriv.div hG hne
  obtain ⟨g, hg0, hgd⟩ :=
    (hlog.isExactOn_univ).with_val_at 0 (Complex.log (G 0))
  have hgd' : ∀ z, HasDerivAt g (deriv G z / G z) z := fun z => hgd z (mem_univ z)
  have hgdiff : Differentiable ℂ g := fun z => (hgd' z).differentiableAt
  refine ⟨g, hgdiff, ?_⟩
  -- `φ = G e^{-g}` has vanishing derivative.
  set φ : ℂ → ℂ := fun z => G z * Complex.exp (-g z) with hφ
  have hφd : ∀ z, HasDerivAt φ 0 z := by
    intro z
    have hGz : G z ≠ 0 := hne z
    have h1 : HasDerivAt (fun x => Complex.exp (-g x))
        (Complex.exp (-g z) * -(deriv G z / G z)) z := ((hgd' z).neg).cexp
    have hmul := (hG z).hasDerivAt.mul h1
    refine hmul.congr_deriv ?_
    have hrw : G z * (Complex.exp (-g z) * -(deriv G z / G z))
        = -(deriv G z * Complex.exp (-g z)) := by
      field_simp
    rw [hrw]; ring
  have hφdiff : Differentiable ℂ φ := fun z => (hφd z).differentiableAt
  have hconst : ∀ z, φ z = φ 0 :=
    fun z => is_const_of_deriv_eq_zero hφdiff (fun x => (hφd x).deriv) z 0
  have hφ0 : φ 0 = 1 := by
    have hinv : Complex.exp (-g 0) = (G 0)⁻¹ := by
      rw [hg0, Complex.exp_neg, Complex.exp_log (hne 0)]
    simp only [hφ, hinv]
    exact mul_inv_cancel₀ (hne 0)
  intro z
  have h : G z * Complex.exp (-g z) = 1 := (hconst z).trans hφ0
  rw [Complex.exp_neg] at h
  have hexp : Complex.exp (g z) ≠ 0 := Complex.exp_ne_zero _
  field_simp at h
  exact h

/-! ## Hadamard factorization at exponential type -/

/-- **A zero-free entire function of exponential type is `e^{cz+c₀}`.**  Writing `G = e^{g}`
by `exists_entire_log`, the growth bound reads `Re g ≤ log M + A‖z‖`; Borel--Carathéodory
turns that one-sided bound into `‖g‖ ≤ 2(L+AR) + 3‖g(0)‖` on `‖z‖ ≤ R/2`, and Cauchy's
estimate on a disk of radius `R/4` bounds `‖g'‖` by `8A + O(1/R)` uniformly in the center.
Letting `R → ∞` makes `g'` bounded, so Liouville makes it constant. -/
theorem exists_affine_of_expType {G : ℂ → ℂ} (hG : Differentiable ℂ G) (hne : ∀ z, G z ≠ 0)
    {M A : ℝ} (hM : 0 < M) (hA : 0 ≤ A) (hbd : ∀ z, ‖G z‖ ≤ M * Real.exp (A * ‖z‖)) :
    ∃ c c₀ : ℂ, ∀ z, G z = Complex.exp (c * z + c₀) := by
  obtain ⟨g, hgdiff, hgG⟩ := exists_entire_log hG hne
  have hre : ∀ z, (g z).re ≤ Real.log M + A * ‖z‖ := by
    intro z
    have h1 : Real.exp ((g z).re) = ‖G z‖ := by rw [hgG z, Complex.norm_exp]
    have h2 : ‖G z‖ ≤ Real.exp (Real.log M + A * ‖z‖) := by
      rw [Real.exp_add, Real.exp_log hM]; exact hbd z
    exact Real.exp_le_exp.mp (h1 ▸ h2)
  set L : ℝ := |Real.log M| + 1 with hL
  have hLpos : 0 < L := by positivity
  -- Borel--Carathéodory on `‖z‖ ≤ R/2`.
  have hball : ∀ R : ℝ, 0 < R → ∀ z : ℂ, ‖z‖ ≤ R / 2 →
      ‖g z‖ ≤ 2 * (L + A * R) + 3 * ‖g 0‖ := by
    intro R hR z hz
    have hzR : z ∈ Metric.ball (0 : ℂ) R := by
      simp only [Metric.mem_ball, dist_zero_right]; linarith
    have hpos : 0 < L + A * R := by positivity
    have hmaps : MapsTo g (Metric.ball (0 : ℂ) R) {w : ℂ | w.re ≤ L + A * R} := by
      intro x hx
      have hxR : ‖x‖ ≤ R := le_of_lt (by simpa [dist_zero_right] using hx)
      have : Real.log M + A * ‖x‖ ≤ L + A * R := by
        have : A * ‖x‖ ≤ A * R := by nlinarith
        have hlog : Real.log M ≤ |Real.log M| := le_abs_self _
        simp only [hL]; linarith
      exact le_trans (hre x) this
    have hbc := Complex.borelCaratheodory hpos hgdiff.differentiableOn hmaps hR hzR
    have hden : R / 2 ≤ R - ‖z‖ := by linarith
    have hden0 : 0 < R - ‖z‖ := by linarith [norm_nonneg z]
    have h1 : 2 * (L + A * R) * ‖z‖ / (R - ‖z‖) ≤ 2 * (L + A * R) := by
      rw [div_le_iff₀ hden0]
      nlinarith [norm_nonneg z]
    have h2 : ‖g 0‖ * (R + ‖z‖) / (R - ‖z‖) ≤ 3 * ‖g 0‖ := by
      rw [div_le_iff₀ hden0]
      nlinarith [norm_nonneg (g 0), norm_nonneg z]
    linarith
  -- Cauchy's estimate, uniformly in the center.
  have hderiv : ∀ z : ℂ, ‖deriv g z‖ ≤ 8 * A := by
    intro z
    set K : ℝ := 8 * L + 12 * ‖g 0‖ with hK
    have key : ∀ R : ℝ, max 1 (4 * ‖z‖) ≤ R → ‖deriv g z‖ ≤ 8 * A + K / R := by
      intro R hRz
      have hR1 : (1 : ℝ) ≤ R := le_trans (le_max_left _ _) hRz
      have hR : 0 < R := lt_of_lt_of_le one_pos hR1
      have hz4 : 4 * ‖z‖ ≤ R := le_trans (le_max_right _ _) hRz
      have hρ : 0 < R / 4 := by linarith
      have hsphere : ∀ w ∈ Metric.sphere z (R / 4), ‖g w‖ ≤ 2 * (L + A * R) + 3 * ‖g 0‖ := by
        intro w hw
        have hwz : ‖w - z‖ = R / 4 := by simpa [dist_eq_norm] using hw
        have : ‖w‖ ≤ R / 2 := by
          have hb : ‖w‖ ≤ ‖z‖ + ‖w - z‖ := by simpa using norm_add_le z (w - z)
          rw [hwz] at hb
          linarith
        exact hball R hR w this
      have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ
        hgdiff.diffContOnCl hsphere
      have : (2 * (L + A * R) + 3 * ‖g 0‖) / (R / 4) = 8 * A + K / R := by
        field_simp [hK]; ring
      rwa [this] at hcauchy
    refine ge_of_tendsto (f := fun R : ℝ => 8 * A + K / R) (x := atTop) ?_ ?_
    · have hdiv : Tendsto (fun R : ℝ => K / R) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa using tendsto_const_nhds.add hdiv
    · filter_upwards [eventually_ge_atTop (max 1 (4 * ‖z‖))] with R hR using key R hR
  -- Liouville.
  obtain ⟨c, hc⟩ := hgdiff.deriv.exists_const_forall_eq_of_bounded
    (isBounded_iff_forall_norm_le.mpr ⟨8 * A, by rintro x ⟨z, rfl⟩; exact hderiv z⟩)
  refine ⟨c, g 0, fun z => ?_⟩
  have hψ : ∀ x : ℂ, HasDerivAt (fun y => g y - c * y) 0 x := by
    intro x
    have := (hgdiff x).hasDerivAt.sub ((hasDerivAt_id x).const_mul c)
    refine this.congr_deriv ?_
    rw [hc x]; ring
  have hconst : g z - c * z = g 0 - c * 0 :=
    is_const_of_deriv_eq_zero (fun x => (hψ x).differentiableAt) (fun x => (hψ x).deriv) z 0
  simp only [mul_zero, sub_zero] at hconst
  have hz : g z = c * z + g 0 := by linear_combination hconst
  rw [hgG z, hz]

/-! ## Splitting off finitely many zeros -/

/-- **One zero, peeled off globally.**  The local factorization `F = (·-w)^m g` supplied by
`analyticOrderAt` is upgraded to a global one: away from `w` the quotient `F/(·-w)^m` is
entire, and at `w` it agrees with `g` on a neighborhood, so the two glue. -/
theorem exists_pow_mul {F : ℂ → ℂ} (hF : Differentiable ℂ F) (hnz : ∃ z, F z ≠ 0) (w : ℂ) :
    ∃ (m : ℕ) (G : ℂ → ℂ), Differentiable ℂ G ∧ G w ≠ 0 ∧ ∀ z, F z = (z - w) ^ m * G z := by
  classical
  have hFa : AnalyticAt ℂ F w :=
    hF.differentiableOn.analyticAt (isOpen_univ.mem_nhds (mem_univ w))
  have hnetop : analyticOrderAt F w ≠ ⊤ := by
    intro htop
    obtain ⟨z₀, hz₀⟩ := hnz
    have hAOn : AnalyticOnNhd ℂ F univ := hF.differentiableOn.analyticOnNhd isOpen_univ
    exact hz₀ (hAOn.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (mem_univ w) (analyticOrderAt_eq_top.mp htop) (mem_univ z₀))
  obtain ⟨g, hga, hgw, hfg⟩ := hFa.analyticOrderAt_ne_top.1 hnetop
  set m : ℕ := analyticOrderNatAt F w with hm
  set Gd : ℂ → ℂ := fun z => if z = w then g w else F z / (z - w) ^ m with hGd
  have hGdw : Gd w = g w := by simp [hGd]
  have hfac : ∀ z, F z = (z - w) ^ m * Gd z := by
    intro z
    by_cases hzw : z = w
    · subst hzw
      have := hfg.self_of_nhds
      simpa [hGd, smul_eq_mul] using this
    · have hne : (z - w) ^ m ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hzw)
      rw [hGd]
      simp only [ite_eq_right hzw]
      field_simp
  have hGdiff : Differentiable ℂ Gd := by
    intro z
    by_cases hzw : z = w
    · have heq : Gd =ᶠ[𝓝 z] g := by
        rw [hzw]
        filter_upwards [hfg] with y hy
        by_cases hyw : y = w
        · simp [hGd, hyw]
        · have hne : (y - w) ^ m ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hyw)
          rw [hGd]
          simp only [ite_eq_right hyw]
          rw [hy, smul_eq_mul]
          field_simp
      rw [hzw]
      exact hga.differentiableAt.congr_of_eventuallyEq (hzw ▸ heq)
    · have heq : Gd =ᶠ[𝓝 z] fun y => F y / (y - w) ^ m := by
        filter_upwards [isOpen_ne.mem_nhds hzw] with y hy
        simp [hGd, hy]
      refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
      exact (hF z).div (((differentiableAt_id).sub_const w).pow m)
        (pow_ne_zero _ (sub_ne_zero.mpr hzw))
  exact ⟨m, Gd, hGdiff, hGdw ▸ hgw, hfac⟩

/-- **All the zeros, peeled off.**  Induction on a finite set containing the zero set: each
step removes one zero through `exists_pow_mul`, the residual factor being nonzero there. -/
private theorem exists_poly_mul_aux : ∀ (n : ℕ) (F : ℂ → ℂ), Differentiable ℂ F →
    ∀ s : Finset ℂ, s.card ≤ n → (∀ z, F z = 0 → z ∈ s) → (∃ z, F z ≠ 0) →
    ∃ (P : Polynomial ℂ) (G : ℂ → ℂ), Differentiable ℂ G ∧ (∀ z, G z ≠ 0) ∧
      ∀ z, F z = P.eval z * G z := by
  intro n
  induction n with
  | zero =>
    intro F hF s hcard hs _
    have hsempty : s = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    exact ⟨1, F, hF, fun z hz => by simpa [hsempty] using hs z hz, by simp⟩
  | succ n ih =>
    intro F hF s hcard hs hnz
    by_cases hall : ∀ z, F z ≠ 0
    · exact ⟨1, F, hF, hall, by simp⟩
    · rw [not_forall] at hall
      obtain ⟨w, hw⟩ := hall
      rw [not_not] at hw
      obtain ⟨m, G, hG, hGw, hFG⟩ := exists_pow_mul hF hnz w
      have hws : w ∈ s := hs w hw
      have hcard' : (s.erase w).card ≤ n := by
        rw [Finset.card_erase_of_mem hws]
        omega
      have hs' : ∀ z, G z = 0 → z ∈ s.erase w := by
        intro z hz
        have hzw : z ≠ w := fun h => hGw (h ▸ hz)
        exact Finset.mem_erase.mpr ⟨hzw, hs z (by rw [hFG z, hz, mul_zero])⟩
      obtain ⟨P, H, hH, hHne, hGH⟩ := ih G hG (s.erase w) hcard' hs' ⟨w, hGw⟩
      refine ⟨(Polynomial.X - Polynomial.C w) ^ m * P, H, hH, hHne, fun z => ?_⟩
      rw [hFG z, hGH z]
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
      ring

/-- **An entire function with finitely many zeros is a polynomial times a zero-free entire
function.** -/
theorem exists_poly_mul {F : ℂ → ℂ} (hF : Differentiable ℂ F) {s : Finset ℂ}
    (hs : ∀ z, F z = 0 → z ∈ s) (hnz : ∃ z, F z ≠ 0) :
    ∃ (P : Polynomial ℂ) (G : ℂ → ℂ), Differentiable ℂ G ∧ (∀ z, G z ≠ 0) ∧
      ∀ z, F z = P.eval z * G z :=
  exists_poly_mul_aux s.card F hF s le_rfl hs hnz

/-- A nonzero polynomial is bounded away from zero outside a disk. -/
theorem exists_norm_eval_ge {P : Polynomial ℂ} (hP : P ≠ 0) :
    ∃ R₀ c₁ : ℝ, 0 < c₁ ∧ ∀ z : ℂ, R₀ ≤ ‖z‖ → c₁ ≤ ‖P.eval z‖ := by
  rcases le_or_gt P.degree 0 with hdeg | hdeg
  · have hPC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_degree_le_zero hdeg
    have hc : P.coeff 0 ≠ 0 := by
      intro h
      exact hP (by rw [hPC, h, map_zero])
    exact ⟨0, ‖P.coeff 0‖, norm_pos_iff.mpr hc, fun z _ => by rw [hPC]; simp⟩
  · have htend : Tendsto (fun z : ℂ => ‖P.eval z‖) (cocompact ℂ) atTop :=
      P.tendsto_norm_atTop hdeg tendsto_norm_cocompact_atTop
    obtain ⟨t, htc, hts⟩ := Filter.mem_cocompact.mp (htend.eventually_ge_atTop 1)
    obtain ⟨r, hr⟩ := htc.isBounded.subset_closedBall (0 : ℂ)
    refine ⟨r + 1, 1, one_pos, fun z hz => ?_⟩
    have hzt : z ∉ t := by
      intro hmem
      have := hr hmem
      simp only [Metric.mem_closedBall, dist_zero_right] at this
      linarith
    exact hts hzt

/-- **Hadamard factorization at exponential type.**  An entire function of exponential type
with finitely many zeros is a polynomial times `e^{cz+c₀}`.  This is the step the paper takes
first in the proof of `lem:no-escape`. -/
theorem exists_poly_exp {F : ℂ → ℂ} (hF : Differentiable ℂ F) {s : Finset ℂ}
    (hs : ∀ z, F z = 0 → z ∈ s) (hnz : ∃ z, F z ≠ 0)
    {M A : ℝ} (hM : 0 < M) (hA : 0 ≤ A) (hbd : ∀ z, ‖F z‖ ≤ M * Real.exp (A * ‖z‖)) :
    ∃ (P : Polynomial ℂ) (c c₀ : ℂ), P ≠ 0 ∧
      ∀ z, F z = P.eval z * Complex.exp (c * z + c₀) := by
  obtain ⟨P, G, hG, hGne, hFG⟩ := exists_poly_mul hF hs hnz
  have hP : P ≠ 0 := by
    rintro rfl
    obtain ⟨z, hz⟩ := hnz
    exact hz (by rw [hFG z]; simp)
  obtain ⟨R₀, c₁, hc₁, hlow⟩ := exists_norm_eval_ge hP
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : ℂ) R₀).exists_bound_of_continuousOn
    hG.continuous.continuousOn
  have hGbd : ∀ z : ℂ, ‖G z‖ ≤ (M / c₁ + |C₀|) * Real.exp (A * ‖z‖) := by
    intro z
    have hexp1 : (1 : ℝ) ≤ Real.exp (A * ‖z‖) :=
      Real.one_le_exp (by positivity)
    have hexp0 : 0 < Real.exp (A * ‖z‖) := Real.exp_pos _
    rcases le_or_gt R₀ ‖z‖ with hz | hz
    · have hPz : c₁ ≤ ‖P.eval z‖ := hlow z hz
      have hnorm : ‖F z‖ = ‖P.eval z‖ * ‖G z‖ := by rw [hFG z, norm_mul]
      have h1 : ‖G z‖ * c₁ ≤ M * Real.exp (A * ‖z‖) := by
        calc ‖G z‖ * c₁ ≤ ‖G z‖ * ‖P.eval z‖ := by
              exact mul_le_mul_of_nonneg_left hPz (norm_nonneg _)
          _ = ‖F z‖ := by rw [hnorm]; ring
          _ ≤ M * Real.exp (A * ‖z‖) := hbd z
      have h2 : ‖G z‖ ≤ M / c₁ * Real.exp (A * ‖z‖) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc₁]
        linarith
      refine h2.trans (mul_le_mul_of_nonneg_right ?_ hexp0.le)
      linarith [abs_nonneg C₀]
    · have hmem : z ∈ Metric.closedBall (0 : ℂ) R₀ := by
        simp only [Metric.mem_closedBall, dist_zero_right]; exact hz.le
      have hC : ‖G z‖ ≤ |C₀| := le_trans (hC₀ z hmem) (le_abs_self C₀)
      have hMc : 0 ≤ M / c₁ := by positivity
      calc ‖G z‖ ≤ |C₀| := hC
        _ ≤ (M / c₁ + |C₀|) * 1 := by rw [mul_one]; linarith
        _ ≤ (M / c₁ + |C₀|) * Real.exp (A * ‖z‖) :=
            mul_le_mul_of_nonneg_left hexp1 (by positivity)
  have hMpos : 0 < M / c₁ + |C₀| := by positivity
  obtain ⟨c, c₀, hc⟩ := exists_affine_of_expType hG hGne hMpos hA hGbd
  exact ⟨P, c, c₀, hP, fun z => by rw [hFG z, hc z]⟩

/-! ## Polynomials against the exponential -/

/-- A real polynomial is negligible against `e^{γr}` on the positive ray. -/
theorem tendsto_eval_div_exp (T : Polynomial ℝ) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun r : ℝ => T.eval r / Real.exp (γ * r)) atTop (𝓝 0) := by
  have hcomp := (T.comp (Polynomial.C γ⁻¹ * Polynomial.X)).tendsto_div_exp_atTop
  have hto : Tendsto (fun r : ℝ => γ * r) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hγ tendsto_id
  refine Filter.Tendsto.congr (fun r => ?_) (hcomp.comp hto)
  have hev : (T.comp (Polynomial.C γ⁻¹ * Polynomial.X)).eval (γ * r) = T.eval r := by
    rw [Polynomial.eval_comp]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [← mul_assoc, inv_mul_cancel₀ hγ.ne', one_mul]
  simp only [Function.comp_apply, hev]

/-- The real polynomial whose coefficients are the norms of those of `S`; it dominates
`‖S‖` on the nonnegative reals. -/
noncomputable def normPoly (S : Polynomial ℂ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (S.natDegree + 1), Polynomial.C ‖S.coeff k‖ * Polynomial.X ^ k

theorem norm_eval_le_normPoly (S : Polynomial ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ‖S.eval (r : ℂ)‖ ≤ (normPoly S).eval r := by
  rw [Polynomial.eval_eq_sum_range, normPoly]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  refine le_trans (norm_sum_le _ _) (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]

/-- A complex polynomial is negligible against `e^{γr}` on the positive ray. -/
theorem tendsto_norm_eval_div_exp (S : Polynomial ℂ) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun r : ℝ => ‖S.eval (r : ℂ)‖ / Real.exp (γ * r)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun r => by positivity) ?_
    (tendsto_eval_div_exp (normPoly S) hγ)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  gcongr
  exact norm_eval_le_normPoly S hr

/-! ## Minimal type: the exponential factor is trivial -/

private theorem eventually_lt_of_tendsto_zero {f : ℝ → ℝ} {l : Filter ℝ}
    (h : Tendsto f l (𝓝 0)) {c : ℝ} (hc : 0 < c) : ∀ᶠ r in l, f r < c :=
  h (Iio_mem_nhds hc)

/-- **An entire function of minimal exponential type with finitely many zeros is a
polynomial.**  This is the `γ = 0` branch of `lem:no-escape`, where the paper's indicator of
`A + qC` vanishes identically: `exists_poly_exp` supplies `Pe^{cz+c₀}`, and along the ray
`z_r = r‖c‖/c` the exponential contributes `e^{r‖c‖}`, which minimal type forbids unless
`c = 0`.  What remains of that branch is the coefficient contradiction, which is
`EdreiClass.no_escape_coefficients`. -/
theorem exists_poly_of_minimalType {F : ℂ → ℂ} (hF : Differentiable ℂ F) {s : Finset ℂ}
    (hs : ∀ z, F z = 0 → z ∈ s)
    (hmin : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ z, ‖F z‖ ≤ M * Real.exp (ε * ‖z‖)) :
    ∃ P : Polynomial ℂ, ∀ z, F z = P.eval z := by
  by_cases hzero : ∀ z, F z = 0
  · exact ⟨0, by simp [hzero]⟩
  rw [not_forall] at hzero
  obtain ⟨z₀, hz₀⟩ := hzero
  obtain ⟨M, hM, hbd⟩ := hmin 1 one_pos
  obtain ⟨P, c, c₀, hP, hfac⟩ := exists_poly_exp hF hs ⟨z₀, hz₀⟩ hM zero_le_one hbd
  have hc : c = 0 := by
    by_contra hcne
    have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hcne
    obtain ⟨M', hM', hbd'⟩ := hmin (‖c‖ / 2) (by linarith)
    obtain ⟨R₀, c₁, hc₁, hlow⟩ := exists_norm_eval_ge hP
    set u : ℂ := (‖c‖ : ℂ) / c with hu
    have hcu : c * u = (‖c‖ : ℂ) := by rw [hu]; field_simp
    have hnu : ‖u‖ = 1 := by
      rw [hu, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcn, div_self hcn.ne']
    -- along the ray `z_r = r u` the exponential factor is `e^{r‖c‖ + Re c₀}`
    have hray : ∀ r : ℝ, 0 ≤ r →
        ‖P.eval ((r : ℂ) * u)‖ ≤ (M' * Real.exp (-c₀.re)) / Real.exp (‖c‖ / 2 * r) := by
      intro r hr
      have hnorm : ‖(r : ℂ) * u‖ = r := by
        rw [norm_mul, hnu, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
      have hre : (c * ((r : ℂ) * u) + c₀).re = r * ‖c‖ + c₀.re := by
        rw [show c * ((r : ℂ) * u) = (r : ℂ) * (c * u) by ring, hcu]
        simp
      have hval := hbd' ((r : ℂ) * u)
      rw [hfac ((r : ℂ) * u), norm_mul, Complex.norm_exp, hre, hnorm] at hval
      have hexp1 : (0 : ℝ) < Real.exp (r * ‖c‖ + c₀.re) := Real.exp_pos _
      rw [le_div_iff₀ (Real.exp_pos _)]
      have hrw : Real.exp (‖c‖ / 2 * r) * Real.exp (r * ‖c‖ + c₀.re)
          = Real.exp (‖c‖ / 2 * r) * Real.exp (r * ‖c‖) * Real.exp c₀.re := by
        rw [Real.exp_add]; ring
      have hkey : ‖P.eval ((r : ℂ) * u)‖ * Real.exp (r * ‖c‖ + c₀.re)
          ≤ M' * Real.exp (‖c‖ / 2 * r) := hval
      have hstep : ‖P.eval ((r : ℂ) * u)‖ * Real.exp (‖c‖ / 2 * r) * Real.exp (r * ‖c‖ + c₀.re)
          ≤ M' * Real.exp (‖c‖ / 2 * r) * Real.exp (‖c‖ / 2 * r) := by
        nlinarith [Real.exp_pos (‖c‖ / 2 * r)]
      have hcancel : Real.exp (‖c‖ / 2 * r) * Real.exp (‖c‖ / 2 * r)
          = Real.exp (r * ‖c‖ + c₀.re) * Real.exp (-c₀.re) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      nlinarith [Real.exp_pos (r * ‖c‖ + c₀.re)]
    have hsmall := eventually_lt_of_tendsto_zero
      (tendsto_eval_div_exp (Polynomial.C (M' * Real.exp (-c₀.re)))
        (show (0:ℝ) < ‖c‖/2 by linarith))
      hc₁
    obtain ⟨r, hr1, hr2, hr3⟩ :=
      (hsmall.and ((eventually_ge_atTop R₀).and (eventually_ge_atTop (0 : ℝ)))).exists
    have hnorm : ‖(r : ℂ) * u‖ = r := by
      rw [norm_mul, hnu, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr3]
    have h1 := hlow ((r : ℂ) * u) (by rw [hnorm]; exact hr2)
    have h2 := hray r hr3
    rw [Polynomial.eval_C] at hr1
    linarith
  refine ⟨P * Polynomial.C (Complex.exp c₀), fun z => ?_⟩
  rw [hfac z, hc]
  simp

/-! ## Growth of the two factors of `eq:fAC` -/

section Growth

open Rigidity RadialRank

variable {a b : ℕ} {γ : ℝ} {α : Fin a → ℝ} {β : Fin b → ℝ}

/-- `∏_i (1 + α_i t)`, as a real polynomial. -/
noncomputable def linProdPoly {n : ℕ} (α : Fin n → ℝ) : Polynomial ℝ :=
  ∏ i, (1 + Polynomial.C (α i) * Polynomial.X)

theorem eval_linProdPoly {n : ℕ} (α : Fin n → ℝ) (r : ℝ) :
    (linProdPoly α).eval r = ∏ i, (1 + α i * r) := by
  simp [linProdPoly, Polynomial.eval_prod]

private theorem prod_abs_le {n : ℕ} (α : Fin n → ℝ) (hα : ∀ i, 0 ≤ α i) {r : ℝ} (hr : 0 ≤ r) :
    ∏ i, |1 - α i * r| ≤ ∏ i, (1 + α i * r) :=
  Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => by
    have : 0 ≤ α i * r := mul_nonneg (hα i) hr
    rw [abs_le]; constructor <;> linarith

/-- **The numerator of `eq:fAC` on the positive ray.**  `|A(r)| ≤ ∏(1+α_i r) / e^{γr}`: the
exponential factor decays and the product is a polynomial. -/
theorem norm_numerA_pos_le (hα : ∀ i, 0 ≤ α i) {r : ℝ} (hr : 0 ≤ r) :
    ‖numerA γ α (r : ℂ)‖ ≤ (linProdPoly α).eval r / Real.exp (γ * r) := by
  rw [norm_numerA_ofReal, numerAReal, abs_mul, abs_of_pos (Real.exp_pos _), Finset.abs_prod,
    eval_linProdPoly, show (-γ * r) = -(γ * r) by ring, Real.exp_neg, ← div_eq_inv_mul,
    div_le_div_iff_of_pos_right (Real.exp_pos _)]
  exact prod_abs_le α hα hr

/-- **The numerator of `eq:fAC` on the negative ray.**  `A(-r) = e^{γr}∏(1+α_i r) ≥ e^{γr}`. -/
theorem exp_le_norm_numerA_neg (hα : ∀ i, 0 ≤ α i) {r : ℝ} (hr : 0 ≤ r) :
    Real.exp (γ * r) ≤ ‖numerA γ α ((-r : ℝ) : ℂ)‖ := by
  rw [norm_numerA_ofReal, numerAReal]
  have hprod : (1 : ℝ) ≤ ∏ i, (1 - α i * -r) := by
    calc (1 : ℝ) = ∏ _i : Fin a, (1 : ℝ) := by simp
      _ ≤ ∏ i, (1 - α i * -r) :=
          Finset.prod_le_prod₀ (fun i _ => zero_le_one) fun i _ => by
            have : 0 ≤ α i * r := mul_nonneg (hα i) hr
            nlinarith
  rw [abs_of_pos (by positivity), show (-γ * -r) = γ * r by ring]
  nlinarith [Real.exp_pos (γ * r)]

/-- **The denominator of `eq:fAC` on the positive ray.**  `C(r) = ∏(1+β_j r) ≥ 1`. -/
theorem one_le_norm_denomC_pos (hβ : ∀ j, 0 ≤ β j) {r : ℝ} (hr : 0 ≤ r) :
    1 ≤ ‖denomC β (r : ℂ)‖ := by
  rw [norm_denomC_ofReal, denomCReal]
  have hprod : (1 : ℝ) ≤ ∏ j, (1 + β j * r) := by
    calc (1 : ℝ) = ∏ _j : Fin b, (1 : ℝ) := by simp
      _ ≤ ∏ j, (1 + β j * r) :=
          Finset.prod_le_prod₀ (fun j _ => zero_le_one) fun j _ => by
            have : 0 ≤ β j * r := mul_nonneg (hβ j) hr
            linarith
  rw [abs_of_pos (by linarith)]
  exact hprod

/-- **The denominator of `eq:fAC` on the negative ray.**  `|C(-r)| ≤ ∏(1+β_j r)`, a
polynomial. -/
theorem norm_denomC_neg_le (hβ : ∀ j, 0 ≤ β j) {r : ℝ} (hr : 0 ≤ r) :
    ‖denomC β ((-r : ℝ) : ℂ)‖ ≤ (linProdPoly β).eval r := by
  rw [norm_denomC_ofReal, denomCReal, Finset.abs_prod, eval_linProdPoly]
  refine le_trans (le_of_eq (Finset.prod_congr rfl fun j _ => ?_)) (prod_abs_le β hβ hr)
  rw [show 1 + β j * -r = 1 - β j * r by ring]

/-- The numerator of `eq:fAC` is of exponential type `γ + ∑α_i`. -/
theorem norm_numerA_le_exp (hγ : 0 ≤ γ) (hα : ∀ i, 0 ≤ α i) (z : ℂ) :
    ‖numerA γ α z‖ ≤ Real.exp ((γ + ∑ i, α i) * ‖z‖) := by
  rw [numerA, norm_mul, norm_prod]
  have h1 : ‖Complex.exp (-(γ : ℂ) * z)‖ ≤ Real.exp (γ * ‖z‖) := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hre : (-(γ : ℂ) * z).re = -(γ * z.re) := by simp
    rw [hre]
    nlinarith [Complex.abs_re_le_norm z, neg_abs_le z.re, le_abs_self z.re]
  have h2 : ∏ i, ‖1 - (α i : ℂ) * z‖ ≤ Real.exp ((∑ i, α i) * ‖z‖) := by
    have hstep : ∀ i : Fin a, ‖1 - (α i : ℂ) * z‖ ≤ Real.exp (α i * ‖z‖) := by
      intro i
      refine le_trans (norm_sub_le _ _) ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hα i), norm_one]
      linarith [Real.add_one_le_exp (α i * ‖z‖)]
    calc ∏ i, ‖1 - (α i : ℂ) * z‖ ≤ ∏ i, Real.exp (α i * ‖z‖) :=
          Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => hstep i
      _ = Real.exp ((∑ i, α i) * ‖z‖) := by rw [← Real.exp_sum, Finset.sum_mul]
  calc ‖Complex.exp (-(γ : ℂ) * z)‖ * ∏ i, ‖1 - (α i : ℂ) * z‖
      ≤ Real.exp (γ * ‖z‖) * Real.exp ((∑ i, α i) * ‖z‖) := by
        exact mul_le_mul h1 h2 (Finset.prod_nonneg fun i _ => norm_nonneg _) (Real.exp_pos _).le
    _ = Real.exp ((γ + ∑ i, α i) * ‖z‖) := by rw [← Real.exp_add]; ring_nf

/-- The denominator of `eq:fAC` is of exponential type `∑β_j`. -/
theorem norm_denomC_le_exp (hβ : ∀ j, 0 ≤ β j) (z : ℂ) :
    ‖denomC β z‖ ≤ Real.exp ((∑ j, β j) * ‖z‖) := by
  rw [denomC, norm_prod]
  have hstep : ∀ j : Fin b, ‖1 + (β j : ℂ) * z‖ ≤ Real.exp (β j * ‖z‖) := by
    intro j
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hβ j), norm_one]
    linarith [Real.add_one_le_exp (β j * ‖z‖)]
  calc ∏ j, ‖1 + (β j : ℂ) * z‖ ≤ ∏ j, Real.exp (β j * ‖z‖) :=
        Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => hstep j
    _ = Real.exp ((∑ j, β j) * ‖z‖) := by rw [← Real.exp_sum, Finset.sum_mul]

/-! ## `lem:no-escape`: the finite-zero half when the exponential factor is present -/

/-- **`lem:no-escape`, the finite-zero half, for `γ > 0`.**  If `A + qC` had finitely many
zeros then, being entire of exponential type, it would be `Pe^{cz+c₀}` by `exists_poly_exp`.
The paper rules that out by comparing indicators; the same contradiction is available from the
two real rays alone.  On the positive ray `|A| → 0` while `|C| ≥ 1`, so `|A+qC| ≥ ‖q‖/2`; on
the negative ray `|A| ≥ e^{γr}` while `|C|` is polynomial, so `|A+qC| ≥ e^{γr}/2`.  The
*product* of the two values is `P(r)P(-r)e^{2c₀}`, in which the exponential cancels, so a
polynomial would have to dominate `e^{γr}`. -/
theorem no_escape_of_gamma_pos (hγ : 0 < γ) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    {q : ℂ} (hq : q ≠ 0) {s : Finset ℂ}
    (hs : ∀ z : ℂ, numerA γ α z + q * denomC β z = 0 → z ∈ s) : False := by
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  set F : ℂ → ℂ := fun z => numerA γ α z + q * denomC β z with hFdef
  have hF : Differentiable ℂ F :=
    differentiable_numerA.add (differentiable_denomC.const_mul q)
  have hsF : ∀ z : ℂ, F z = 0 → z ∈ s := hs
  -- The positive ray: `‖F(r)‖` stays away from `0`.
  have hpos : ∀ᶠ r : ℝ in atTop, ‖q‖ / 2 ≤ ‖F (r : ℂ)‖ := by
    have h1 := eventually_lt_of_tendsto_zero (tendsto_eval_div_exp (linProdPoly α) hγ)
      (show (0 : ℝ) < ‖q‖ / 2 by linarith)
    filter_upwards [h1, eventually_ge_atTop (0 : ℝ)] with r hr1 hr0
    have hA := norm_numerA_pos_le (γ := γ) hα hr0
    have hC := one_le_norm_denomC_pos (β := β) hβ hr0
    have hqC : ‖q‖ ≤ ‖q * denomC β (r : ℂ)‖ := by
      rw [norm_mul]; nlinarith
    have hsub : ‖q * denomC β (r : ℂ)‖ - ‖numerA γ α (r : ℂ)‖ ≤ ‖F (r : ℂ)‖ := by
      have h := norm_sub_norm_le (q * denomC β (r : ℂ)) (-(numerA γ α (r : ℂ)))
      simpa [hFdef, sub_neg_eq_add, norm_neg, add_comm] using h
    linarith
  -- The negative ray: `‖F(-r)‖` grows like `e^{γr}`.
  have hneg : ∀ᶠ r : ℝ in atTop, Real.exp (γ * r) / 2 ≤ ‖F ((-r : ℝ) : ℂ)‖ := by
    have htend : Tendsto (fun r : ℝ => ‖q‖ * ((linProdPoly β).eval r / Real.exp (γ * r)))
        atTop (𝓝 0) := by
      simpa using (tendsto_eval_div_exp (linProdPoly β) hγ).const_mul ‖q‖
    have h1 := eventually_lt_of_tendsto_zero htend (show (0 : ℝ) < 1 / 2 by norm_num)
    filter_upwards [h1, eventually_ge_atTop (0 : ℝ)] with r hr1 hr0
    have hexp : 0 < Real.exp (γ * r) := Real.exp_pos _
    have hA := exp_le_norm_numerA_neg (γ := γ) hα hr0
    have hC := norm_denomC_neg_le (β := β) hβ hr0
    have hr1' : ‖q‖ * (linProdPoly β).eval r / Real.exp (γ * r) < 1 / 2 := by
      rw [mul_div_assoc]; exact hr1
    rw [div_lt_iff₀ hexp] at hr1'
    have hqC : ‖q * denomC β ((-r : ℝ) : ℂ)‖ ≤ ‖q‖ * (linProdPoly β).eval r := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left hC (norm_nonneg q)
    have hsub : ‖numerA γ α ((-r : ℝ) : ℂ)‖ - ‖q * denomC β ((-r : ℝ) : ℂ)‖
        ≤ ‖F ((-r : ℝ) : ℂ)‖ := by
      have h := norm_sub_norm_le (numerA γ α ((-r : ℝ) : ℂ)) (-(q * denomC β ((-r : ℝ) : ℂ)))
      simpa [hFdef, sub_neg_eq_add, norm_neg] using h
    linarith
  have hnz : ∃ z : ℂ, F z ≠ 0 := by
    obtain ⟨r, hr⟩ := hpos.exists
    refine ⟨(r : ℂ), fun h => ?_⟩
    rw [h, norm_zero] at hr
    linarith
  -- `F` is of exponential type.
  have hsumα : 0 ≤ ∑ i, α i := Finset.sum_nonneg fun i _ => hα i
  have hsumβ : 0 ≤ ∑ j, β j := Finset.sum_nonneg fun j _ => hβ j
  set A : ℝ := γ + ∑ i, α i + ∑ j, β j with hAdef
  have hA0 : 0 ≤ A := by rw [hAdef]; linarith
  have hbd : ∀ z : ℂ, ‖F z‖ ≤ (1 + ‖q‖) * Real.exp (A * ‖z‖) := by
    intro z
    have h1 : ‖numerA γ α z‖ ≤ Real.exp (A * ‖z‖) :=
      le_trans (norm_numerA_le_exp hγ.le hα z) (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by rw [hAdef]; linarith) (norm_nonneg z)))
    have h2 : ‖denomC β z‖ ≤ Real.exp (A * ‖z‖) :=
      le_trans (norm_denomC_le_exp hβ z) (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by rw [hAdef]; linarith) (norm_nonneg z)))
    calc ‖F z‖ ≤ ‖numerA γ α z‖ + ‖q * denomC β z‖ := norm_add_le _ _
      _ = ‖numerA γ α z‖ + ‖q‖ * ‖denomC β z‖ := by rw [norm_mul]
      _ ≤ Real.exp (A * ‖z‖) + ‖q‖ * Real.exp (A * ‖z‖) := by gcongr
      _ = (1 + ‖q‖) * Real.exp (A * ‖z‖) := by ring
  obtain ⟨P, c, c₀, hP, hfac⟩ :=
    exists_poly_exp hF hsF hnz (M := 1 + ‖q‖) (A := A) (by positivity) hA0 hbd
  -- The product over the two rays cancels the exponential factor.
  set S : Polynomial ℂ :=
    P * P.comp (-Polynomial.X) * Polynomial.C (Complex.exp (2 * c₀)) with hSdef
  have hSeval : ∀ r : ℝ, S.eval (r : ℂ) = F (r : ℂ) * F ((-r : ℝ) : ℂ) := by
    intro r
    have hnegc : ((-r : ℝ) : ℂ) = -(r : ℂ) := by push_cast; ring
    rw [hSdef]
    simp only [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_neg,
      Polynomial.eval_X, Polynomial.eval_C]
    rw [hfac (r : ℂ), hfac ((-r : ℝ) : ℂ), hnegc,
      show Complex.exp (2 * c₀)
        = Complex.exp (c * (r : ℂ) + c₀) * Complex.exp (c * -(r : ℂ) + c₀) by
        rw [← Complex.exp_add]; congr 1; ring]
    ring
  have hlow : ∀ᶠ r : ℝ in atTop, ‖q‖ / 4 ≤ ‖S.eval (r : ℂ)‖ / Real.exp (γ * r) := by
    filter_upwards [hpos, hneg] with r h1 h2
    rw [hSeval r, norm_mul, le_div_iff₀ (Real.exp_pos _)]
    nlinarith [Real.exp_pos (γ * r), norm_nonneg (F (r : ℂ)), norm_nonneg (F ((-r : ℝ) : ℂ))]
  have hhigh := eventually_lt_of_tendsto_zero (tendsto_norm_eval_div_exp S hγ)
    (show (0 : ℝ) < ‖q‖ / 4 by linarith)
  obtain ⟨r, h1, h2⟩ := (hlow.and hhigh).exists
  linarith

/-- **`lem:no-escape`, the finite-zero half, for `γ > 0`**, as the paper states it: the level
equation `A(t) + qC(t) = 0` of `eq:level` has infinitely many solutions. -/
theorem infinite_setOf_levelRoot (hγ : 0 < γ) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    {q : ℂ} (hq : q ≠ 0) :
    {z : ℂ | numerA γ α z + q * denomC β z = 0}.Infinite := by
  intro hfin
  exact no_escape_of_gamma_pos hγ hα hβ hq (s := hfin.toFinset)
    fun z hz => hfin.mem_toFinset.mpr hz

/-- The smallest instance of `infinite_setOf_levelRoot`, as a non-vacuity witness: with no
parameters at all the level equation of `eq:level` is `e^{-t} + 1 = 0`, whose solutions are
the odd multiples of `iπ`. -/
example : {z : ℂ | numerA (a := 0) 1 Fin.elim0 z + 1 * denomC (b := 0) Fin.elim0 z = 0}.Infinite :=
  infinite_setOf_levelRoot one_pos (fun i => i.elim0) (fun j => j.elim0) one_ne_zero

end Growth

/-! ## Axiom footprint

The guards of `EdreiClass.AxiomCheck` for the declarations of this module. -/

/-- info: 'EdreiClass.NoEscape.exists_entire_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_entire_log

/-- info: 'EdreiClass.NoEscape.exists_affine_of_expType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_affine_of_expType

/-- info: 'EdreiClass.NoEscape.exists_pow_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_pow_mul

/-- info: 'EdreiClass.NoEscape.exists_poly_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_poly_mul

/-- info: 'EdreiClass.NoEscape.exists_poly_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_poly_exp

/-- info: 'EdreiClass.NoEscape.exists_poly_of_minimalType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_poly_of_minimalType

/-- info: 'EdreiClass.NoEscape.no_escape_of_gamma_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms no_escape_of_gamma_pos

/-- info: 'EdreiClass.NoEscape.infinite_setOf_levelRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms infinite_setOf_levelRoot

end NoEscape

end EdreiClass
