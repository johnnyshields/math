/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import EdreiClass.RadialRank

/-!
# The argument principle for the factors of `eq:fAC`

Formalizes `shields-2026-edrei-spectral-classification.tex`, §7 «Meromorphic exterior
asymptotics» (`sec:exterior-asymptotics`, `lem:radial-rank`, `eq:fAC`, `eq:level`).

`RadialRank` runs the Rouché homotopy in the level and fixes the counting *integral* of
`g_{c'} = A - c'C` over the critical circle, but not a *number*: reading a count off the integral
needs the argument principle, and `ZeroCounting.argumentPrinciple` is stated for a function
already presented in factored form with index set `ℕ`.  This module supplies the argument
principle in the generality `lem:radial-rank` needs, and reads the count off.

What is proved:

* **The factored argument principle over an arbitrary index type, with multiplicities.**  For
  `f = (∏_{j∈s}(z - x_j)^{m_j})·q` with the `x_j` inside the circle and `q` analytic and
  zero-free on the closed disk, `∮ f'/f = 2πi·∑_j m_j`.  The logarithmic derivative splits by
  `logDeriv_prod`, so no derivative of a product is computed.

* **`A` and `C` are in factored form on every disk that misses their zeros.**  Splitting the
  parameter index set at `r` and absorbing the outside factors — together with `e^{-γt}` and the
  constants `-α_i`, `β_j` — into a cofactor `q` gives `A = (∏_{α_i^{-1} < r}(t - α_i^{-1}))·q_A`
  and `C = (∏_{β_j^{-1} < r}(t + β_j^{-1}))·q_C`, with `q_A`, `q_C` entire and zero-free on
  `|t| ≤ r`.  The hypotheses are exactly the ones `RadialRank`'s homotopy lemmas already carry:
  `A(r) ≠ 0` on the positive ray, `C(-r) ≠ 0` on the negative one.

* **The read-out at the endpoints.**  `circleIntegral_logDeriv_numerA` and
  `circleIntegral_logDeriv_denomC`: `∮_{|t|=r} A'/A = 2πi·Z(r)` and `∮_{|t|=r} C'/C = 2πi·P(r)`,
  with `Z` and `P` the `zeroCount` and `poleCount` of `eq:radial-signs`.  Composing with
  `RadialRank.circleIntegral_logDeriv_levelFn_eq_numerA` and its clause-2 twin,
  `circleIntegral_logDeriv_levelFn_eq_zeroCount` and
  `circleIntegral_logDeriv_levelFn_eq_poleCount` give those values for the counting integral of
  `g_{c'}` itself, at every level of the homotopy.

* **The argument principle for a function with no factored presentation.**  `g_{c'}` is entire
  but, once `γ > 0`, transcendental, so no product formula exposes its zeros.
  `exists_factored_of_analytic` produces one anyway: `MeromorphicOn.extract_zeros_poles` splits
  off the zeros of any entire function on a disk up to equality on a codiscrete subset, the
  identity principle upgrades that to equality on the disk, and the zeros outside the circle are
  absorbed into the cofactor.  `circleIntegral_logDeriv_eq_sum_analyticOrder` is the resulting
  argument principle: `∮ f'/f = 2πi·∑_w ord_w f` over the zeros in the open disk.

* **The level roots inside the critical disk, counted.**
  `sum_analyticOrder_levelFn_eq_zeroCount` and `sum_analyticOrder_levelFn_eq_poleCount`: at every
  level of the homotopy the zeros of `g_{c'}` in `|t| < r`, counted with multiplicity, number
  exactly `Z(r)` and `P(r)`.  This is the paper's "`k` level roots inside `|t| < τ`" as a
  cardinality rather than an integral.

`RadialRank`'s `hstable` needed one more step beyond the above: the passage from a level `c'`
strictly inside the homotopy to the critical level `c = f(τ)` itself, where the Rouché
domination degenerates to an equality at `t = τ`.  That is closed in `CriticalLevel`, so
`lem:radial-rank` is unconditional.  It needed no limit at all in the end: the two real level
roots are placed directly in `(ρ, τ)` and `(τ, σ)` by the intermediate value theorem and the
domination pushes them into the `ε`-disc, and the count runs on **three** circles — `|z| = ρ`
and `|z - τ| = ε` for Rouché, `|z| = τ` for the homotopy — rather than on one.

* that `g_{c'}` is zero-free, for `c'` close enough to `c`, on the compact set
  `{ρ ≤ |t| ≤ τ} \ {|t - τ| < ε}` where `g_c` is zero-free, and
* that the two real level roots of `exists_levelRoot_lt_and_gt` — one inside `|t| < τ`, one
  outside — both enter `|t - τ| < ε` as `c' ↓ c`.

The count in `|t - τ| < ε` is then `2` by Rouché together with `Rigidity.levelFn_order_two`, and
`hstable` follows.

Sorry-free.
-/

open Set Filter Topology

namespace EdreiClass

namespace ArgPrinciple

open Rigidity RadialRank

/-! ## The factored argument principle over an arbitrary index type

`ZeroCounting.argumentPrinciple` fixes the index type of the root family to `ℕ`, and the
parameters of `eq:fAC` are indexed by `Fin a` and `Fin b`.  The two statements below are the
same mathematics with the index type free; the split of the logarithmic derivative is
`logDeriv_prod` rather than a product rule. -/

/-- **The simple poles contribute `2πi` each.**  For finitely many points `x_j` inside the
circle, `∮ ∑_j (z - x_j)⁻¹ = 2πi·#s`, over an arbitrary index type. -/
theorem circleIntegral_sum_sub_inv {ι : Type*} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (s : Finset ι) (x : ι → ℂ) (hx : ∀ j ∈ s, x j ∈ Metric.ball c R) :
    (∮ z in C(c, R), ∑ j ∈ s, (z - x j)⁻¹) = s.card * (2 * Real.pi * Complex.I) := by
  have hns : ∀ j ∈ s, x j ∉ Metric.sphere c |R| := by
    intro j hj hmem
    rw [Metric.mem_sphere, abs_of_pos hR] at hmem
    exact absurd hmem (ne_of_lt (Metric.mem_ball.mp (hx j hj)))
  rw [circleIntegral.integral_fun_sum
    (fun j hj => circleIntegrable_sub_inv_iff.2 (Or.inr (hns j hj)))]
  rw [Finset.sum_congr rfl fun j hj => circleIntegral.integral_sub_inv_of_mem_ball (hx j hj)]
  simp [Finset.sum_const, nsmul_eq_mul]

/-- **The argument principle for a function in factored form.**  If `f = (∏_{j∈s}(· - x_j))·q`
with every `x_j` inside the circle `|z - c| = R` and `q` analytic and zero-free on the closed
disk, then
\[
  \oint_{|z-c|=R}\frac{f'}{f} = 2\pi i\,\#s .
\]
Repeated `x_j` are counted with their multiplicity, so no injectivity is assumed. -/
theorem circleIntegral_logDeriv_eq_card {ι : Type*} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (s : Finset ι) (x : ι → ℂ) (q f : ℂ → ℂ)
    (hx : ∀ j ∈ s, x j ∈ Metric.ball c R)
    (hq : AnalyticOnNhd ℂ q (Metric.closedBall c R))
    (hqne : ∀ z ∈ Metric.closedBall c R, q z ≠ 0)
    (hfac : ∀ z, f z = (∏ j ∈ s, (z - x j)) * q z) :
    (∮ z in C(c, R), deriv f z / f z) = s.card * (2 * Real.pi * Complex.I) := by
  -- on the circle every factor is nonzero
  have hsub : Metric.sphere c R ⊆ Metric.closedBall c R := Metric.sphere_subset_closedBall
  have hxne : ∀ z ∈ Metric.sphere c R, ∀ j ∈ s, z - x j ≠ 0 := by
    intro z hz j hj hzero
    have hzx : z = x j := by linear_combination hzero
    rw [Metric.mem_sphere, hzx] at hz
    exact absurd hz (ne_of_lt (Metric.mem_ball.mp (hx j hj)))
  -- the split of the logarithmic derivative
  have hsplit : Set.EqOn (fun z => deriv f z / f z)
      (fun z => (∑ j ∈ s, (z - x j)⁻¹) + deriv q z / q z) (Metric.sphere c R) := by
    intro z hz
    have hfeq : f = fun w => (∏ j ∈ s, (w - x j)) * q w := funext hfac
    have hqz : q z ≠ 0 := hqne z (hsub hz)
    have hdq : DifferentiableAt ℂ q z := (hq z (hsub hz)).differentiableAt
    have hpne : (∏ j ∈ s, (z - x j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj => hxne z hz j hj
    have hdp : DifferentiableAt ℂ (fun w : ℂ => ∏ j ∈ s, (w - x j)) z :=
      DifferentiableAt.fun_finsetProd fun j _ => differentiableAt_id.sub_const _
    have hlog : logDeriv f z
        = logDeriv (fun w : ℂ => ∏ j ∈ s, (w - x j)) z + logDeriv q z := by
      rw [hfeq]
      exact logDeriv_mul z hpne hqz hdp hdq
    have hprod : logDeriv (fun w : ℂ => ∏ j ∈ s, (w - x j)) z = ∑ j ∈ s, (z - x j)⁻¹ := by
      rw [logDeriv_fun_prod (fun j hj => hxne z hz j hj)
        (fun j _ => differentiableAt_id.sub_const _)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [logDeriv_apply, deriv_sub_const, deriv_id'', one_div]
    rw [hprod] at hlog
    simpa only [logDeriv_apply] using hlog
  -- both pieces are circle integrable
  have hint₁ : CircleIntegrable (fun z => ∑ j ∈ s, (z - x j)⁻¹) c R := by
    refine ContinuousOn.circleIntegrable hR.le ?_
    refine continuousOn_finsetSum _ fun j hj => ?_
    exact (continuousOn_id.sub continuousOn_const).inv₀ fun z hz => hxne z hz j hj
  have hint₂ : CircleIntegrable (fun z => deriv q z / q z) c R := by
    refine ContinuousOn.circleIntegrable hR.le ?_
    refine ContinuousOn.div ?_ ?_ fun z hz => hqne z (hsub hz)
    · exact fun z hz => ((hq z (hsub hz)).deriv.continuousAt).continuousWithinAt
    · exact fun z hz => ((hq z (hsub hz)).continuousAt).continuousWithinAt
  rw [circleIntegral.integral_congr hR.le hsplit, circleIntegral.integral_add hint₁ hint₂,
    circleIntegral_sum_sub_inv hR s x hx,
    EdreiClass.circleIntegral_logDeriv_eq_zero hR.le q hq hqne, add_zero]

/-- **The simple poles with multiplicity.**  `∮ ∑_j m_j(z - x_j)⁻¹ = 2πi·∑_j m_j`. -/
theorem circleIntegral_sum_nsmul_sub_inv {ι : Type*} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (s : Finset ι) (x : ι → ℂ) (m : ι → ℕ) (hx : ∀ j ∈ s, x j ∈ Metric.ball c R) :
    (∮ z in C(c, R), ∑ j ∈ s, (m j : ℂ) * (z - x j)⁻¹)
      = (∑ j ∈ s, m j : ℕ) * (2 * Real.pi * Complex.I) := by
  have hxne : ∀ z ∈ Metric.sphere c R, ∀ j ∈ s, z - x j ≠ 0 := by
    intro z hz j hj hzero
    have hzx : z = x j := by linear_combination hzero
    rw [Metric.mem_sphere, hzx] at hz
    exact absurd hz (ne_of_lt (Metric.mem_ball.mp (hx j hj)))
  have hint : ∀ j ∈ s, CircleIntegrable (fun z => (m j : ℂ) * (z - x j)⁻¹) c R := by
    intro j hj
    refine ContinuousOn.circleIntegrable hR.le (continuousOn_const.mul ?_)
    exact (continuousOn_id.sub continuousOn_const).inv₀ fun z hz => hxne z hz j hj
  rw [circleIntegral.integral_fun_sum hint]
  rw [Finset.sum_congr rfl fun j hj => by
    rw [circleIntegral.integral_const_mul, circleIntegral.integral_sub_inv_of_mem_ball (hx j hj)]]
  rw [← Finset.sum_mul]
  push_cast
  ring

/-- **The argument principle for a function in factored form, with multiplicities.**  If
`f = (∏_{j∈s}(· - x_j)^{m_j})·q` with the `x_j` inside the circle and `q` analytic and zero-free
on the closed disk, then `∮ f'/f = 2πi·∑_j m_j`. -/
theorem circleIntegral_logDeriv_eq_sum {ι : Type*} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (s : Finset ι) (x : ι → ℂ) (m : ι → ℕ) (q f : ℂ → ℂ)
    (hx : ∀ j ∈ s, x j ∈ Metric.ball c R)
    (hq : AnalyticOnNhd ℂ q (Metric.closedBall c R))
    (hqne : ∀ z ∈ Metric.closedBall c R, q z ≠ 0)
    (hfac : ∀ z, f z = (∏ j ∈ s, (z - x j) ^ m j) * q z) :
    (∮ z in C(c, R), deriv f z / f z) = (∑ j ∈ s, m j : ℕ) * (2 * Real.pi * Complex.I) := by
  have hsub : Metric.sphere c R ⊆ Metric.closedBall c R := Metric.sphere_subset_closedBall
  have hxne : ∀ z ∈ Metric.sphere c R, ∀ j ∈ s, z - x j ≠ 0 := by
    intro z hz j hj hzero
    have hzx : z = x j := by linear_combination hzero
    rw [Metric.mem_sphere, hzx] at hz
    exact absurd hz (ne_of_lt (Metric.mem_ball.mp (hx j hj)))
  have hsplit : Set.EqOn (fun z => deriv f z / f z)
      (fun z => (∑ j ∈ s, (m j : ℂ) * (z - x j)⁻¹) + deriv q z / q z) (Metric.sphere c R) := by
    intro z hz
    have hfeq : f = fun w => (∏ j ∈ s, (w - x j) ^ m j) * q w := funext hfac
    have hqz : q z ≠ 0 := hqne z (hsub hz)
    have hdq : DifferentiableAt ℂ q z := (hq z (hsub hz)).differentiableAt
    have hfne : ∀ j ∈ s, (z - x j) ^ m j ≠ 0 := fun j hj => pow_ne_zero _ (hxne z hz j hj)
    have hdj : ∀ j ∈ s, DifferentiableAt ℂ (fun w : ℂ => (w - x j) ^ m j) z :=
      fun j _ => (differentiableAt_id.sub_const _).pow _
    have hpne : (∏ j ∈ s, (z - x j) ^ m j) ≠ 0 := Finset.prod_ne_zero_iff.mpr hfne
    have hdp : DifferentiableAt ℂ (fun w : ℂ => ∏ j ∈ s, (w - x j) ^ m j) z :=
      DifferentiableAt.fun_finsetProd hdj
    have hlog : logDeriv f z
        = logDeriv (fun w : ℂ => ∏ j ∈ s, (w - x j) ^ m j) z + logDeriv q z := by
      rw [hfeq]
      exact logDeriv_mul z hpne hqz hdp hdq
    have hprod : logDeriv (fun w : ℂ => ∏ j ∈ s, (w - x j) ^ m j) z
        = ∑ j ∈ s, (m j : ℂ) * (z - x j)⁻¹ := by
      rw [logDeriv_fun_prod hfne hdj]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [logDeriv_fun_pow (differentiableAt_id.sub_const _), logDeriv_apply, deriv_sub_const,
        deriv_id'', one_div]
    rw [hprod] at hlog
    simpa only [logDeriv_apply] using hlog
  have hint₁ : CircleIntegrable (fun z => ∑ j ∈ s, (m j : ℂ) * (z - x j)⁻¹) c R := by
    refine ContinuousOn.circleIntegrable hR.le ?_
    refine continuousOn_finsetSum _ fun j hj => ?_
    exact continuousOn_const.mul
      ((continuousOn_id.sub continuousOn_const).inv₀ fun z hz => hxne z hz j hj)
  have hint₂ : CircleIntegrable (fun z => deriv q z / q z) c R := by
    refine ContinuousOn.circleIntegrable hR.le ?_
    refine ContinuousOn.div ?_ ?_ fun z hz => hqne z (hsub hz)
    · exact fun z hz => ((hq z (hsub hz)).deriv.continuousAt).continuousWithinAt
    · exact fun z hz => ((hq z (hsub hz)).continuousAt).continuousWithinAt
  rw [circleIntegral.integral_congr hR.le hsplit, circleIntegral.integral_add hint₁ hint₂,
    circleIntegral_sum_nsmul_sub_inv hR s x m hx,
    EdreiClass.circleIntegral_logDeriv_eq_zero hR.le q hq hqne, add_zero]

/-! ## `eq:fAC` in factored form on a disk that misses its zeros

`A(t) = e^{-γt}∏_i(1 - α_i t)` is not literally a product of monic linear factors, and its zeros
`α_i^{-1}` are not all inside a given disk.  Splitting the index set at `r` and using
`1 - α_i t = -α_i(t - α_i^{-1})` on the inside half puts `A` in exactly the shape
`circleIntegral_logDeriv_eq_card` consumes: the inside zeros as monic factors, everything else —
the exponential, the constants `-α_i`, and the outside linear factors — in a cofactor with no
zero in `|t| ≤ r`.  The same split works for `C(t) = ∏_j(1 + β_j t)` with
`1 + β_j t = β_j(t + β_j^{-1})`. -/

variable {a b : ℕ} {γ : ℝ} {α : Fin a → ℝ} {β : Fin b → ℝ}

/-- The zero-free cofactor of `A` on `|t| ≤ r`: the exponential, the constants `-α_i` released by
`1 - α_i t = -α_i(t - α_i^{-1})` at the zeros inside the disk, and the linear factors of the
zeros outside it. -/
noncomputable def numerAQ (γ : ℝ) (α : Fin a → ℝ) (r : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(γ : ℂ) * z) *
    ((∏ i ∈ Finset.univ.filter fun i => (α i)⁻¹ < r, -(α i : ℂ)) *
      ∏ i ∈ Finset.univ.filter fun i => ¬((α i)⁻¹ < r), (1 - (α i : ℂ) * z))

/-- The zero-free cofactor of `C` on `|t| ≤ r`, by the same split with
`1 + β_j t = β_j(t + β_j^{-1})`. -/
noncomputable def denomCQ (β : Fin b → ℝ) (r : ℝ) (z : ℂ) : ℂ :=
  (∏ j ∈ Finset.univ.filter fun j => (β j)⁻¹ < r, (β j : ℂ)) *
    ∏ j ∈ Finset.univ.filter fun j => ¬((β j)⁻¹ < r), (1 + (β j : ℂ) * z)

theorem differentiable_numerAQ {r : ℝ} : Differentiable ℂ (numerAQ γ α r) :=
  ((differentiable_id.const_mul _).cexp).mul
    ((differentiable_const _).mul
      (Differentiable.fun_finsetProd fun _ _ =>
        (differentiable_const (1 : ℂ)).sub (differentiable_id.const_mul _)))

theorem differentiable_denomCQ {r : ℝ} : Differentiable ℂ (denomCQ β r) :=
  (differentiable_const _).mul
    (Differentiable.fun_finsetProd fun _ _ =>
      (differentiable_const (1 : ℂ)).add (differentiable_id.const_mul _))

/-- **`A` in factored form on `|t| ≤ r`.**  The numerator of `eq:fAC` is the product of the monic
linear factors at its zeros inside the disk with the cofactor `numerAQ`. -/
theorem numerA_eq_prod_mul_numerAQ (hα : ∀ i, 0 < α i) (r : ℝ) (z : ℂ) :
    numerA γ α z
      = (∏ i ∈ Finset.univ.filter fun i => (α i)⁻¹ < r, (z - (((α i)⁻¹ : ℝ) : ℂ)))
          * numerAQ γ α r z := by
  classical
  have hlin : ∀ i : Fin a,
      (1 - (α i : ℂ) * z) = -(α i : ℂ) * (z - (((α i)⁻¹ : ℝ) : ℂ)) := by
    intro i
    have hai : (α i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hα i).ne'
    have hcast : (((α i)⁻¹ : ℝ) : ℂ) = ((α i : ℂ))⁻¹ := by push_cast; ring
    rw [hcast]
    field_simp
    ring
  have hin : (∏ i ∈ Finset.univ.filter fun i => (α i)⁻¹ < r, (1 - (α i : ℂ) * z))
      = (∏ i ∈ Finset.univ.filter fun i => (α i)⁻¹ < r, -(α i : ℂ))
        * ∏ i ∈ Finset.univ.filter fun i => (α i)⁻¹ < r, (z - (((α i)⁻¹ : ℝ) : ℂ)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => hlin i
  have hsplit : (∏ i, (1 - (α i : ℂ) * z))
      = (∏ i ∈ Finset.univ.filter fun i => (α i)⁻¹ < r, (1 - (α i : ℂ) * z))
        * ∏ i ∈ Finset.univ.filter fun i => ¬((α i)⁻¹ < r), (1 - (α i : ℂ) * z) :=
    (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  rw [numerA, numerAQ, hsplit, hin]
  ring

/-- **`C` in factored form on `|t| ≤ r`.** -/
theorem denomC_eq_prod_mul_denomCQ (hβ : ∀ j, 0 < β j) (r : ℝ) (z : ℂ) :
    denomC β z
      = (∏ j ∈ Finset.univ.filter fun j => (β j)⁻¹ < r, (z - ((-(β j)⁻¹ : ℝ) : ℂ)))
          * denomCQ β r z := by
  classical
  have hlin : ∀ j : Fin b,
      (1 + (β j : ℂ) * z) = (β j : ℂ) * (z - ((-(β j)⁻¹ : ℝ) : ℂ)) := by
    intro j
    have hbj : (β j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hβ j).ne'
    have hcast : ((-(β j)⁻¹ : ℝ) : ℂ) = -((β j : ℂ))⁻¹ := by push_cast; ring
    rw [hcast]
    field_simp
    ring
  have hin : (∏ j ∈ Finset.univ.filter fun j => (β j)⁻¹ < r, (1 + (β j : ℂ) * z))
      = (∏ j ∈ Finset.univ.filter fun j => (β j)⁻¹ < r, (β j : ℂ))
        * ∏ j ∈ Finset.univ.filter fun j => (β j)⁻¹ < r, (z - ((-(β j)⁻¹ : ℝ) : ℂ)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => hlin j
  have hsplit : (∏ j, (1 + (β j : ℂ) * z))
      = (∏ j ∈ Finset.univ.filter fun j => (β j)⁻¹ < r, (1 + (β j : ℂ) * z))
        * ∏ j ∈ Finset.univ.filter fun j => ¬((β j)⁻¹ < r), (1 + (β j : ℂ) * z) :=
    (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  rw [denomC, denomCQ, hsplit, hin]
  ring

/-- The cofactor of `A` has no zero in `|t| ≤ r`: the exponential and the constants never vanish,
and the remaining linear factors carry their zeros strictly outside the disk. -/
theorem numerAQ_ne_zero (hα : ∀ i, 0 < α i) {r : ℝ} (hr : ∀ i, (α i)⁻¹ ≠ r)
    {z : ℂ} (hz : ‖z‖ ≤ r) : numerAQ γ α r z ≠ 0 := by
  classical
  refine mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero ?_ ?_)
  · exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (hα i).ne')
  · refine Finset.prod_ne_zero_iff.mpr fun i hi hzero => ?_
    have hout : ¬((α i)⁻¹ < r) := by simpa using (Finset.mem_filter.mp hi).2
    have hgt : r < (α i)⁻¹ := lt_of_le_of_ne (not_lt.mp hout) (Ne.symm (hr i))
    have hai : (α i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hα i).ne'
    have hzv : z = (((α i)⁻¹ : ℝ) : ℂ) := by
      have hcast : (((α i)⁻¹ : ℝ) : ℂ) = ((α i : ℂ))⁻¹ := by push_cast; ring
      rw [hcast]
      field_simp
      linear_combination -hzero
    rw [hzv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hα i))] at hz
    linarith

/-- The cofactor of `C` has no zero in `|t| ≤ r`. -/
theorem denomCQ_ne_zero (hβ : ∀ j, 0 < β j) {r : ℝ} (hr : ∀ j, (β j)⁻¹ ≠ r)
    {z : ℂ} (hz : ‖z‖ ≤ r) : denomCQ β r z ≠ 0 := by
  classical
  refine mul_ne_zero ?_ ?_
  · exact Finset.prod_ne_zero_iff.mpr fun j _ =>
      Complex.ofReal_ne_zero.mpr (hβ j).ne'
  · refine Finset.prod_ne_zero_iff.mpr fun j hj hzero => ?_
    have hout : ¬((β j)⁻¹ < r) := by simpa using (Finset.mem_filter.mp hj).2
    have hgt : r < (β j)⁻¹ := lt_of_le_of_ne (not_lt.mp hout) (Ne.symm (hr j))
    have hbj : (β j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hβ j).ne'
    have hzv : z = ((-(β j)⁻¹ : ℝ) : ℂ) := by
      have hcast : ((-(β j)⁻¹ : ℝ) : ℂ) = -((β j : ℂ))⁻¹ := by push_cast; ring
      rw [hcast]
      field_simp
      linear_combination hzero
    rw [hzv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by simpa using inv_pos.mpr (hβ j))] at hz
    linarith

/-! ## The read-out at the endpoints of the homotopy

`RadialRank.circleIntegral_logDeriv_levelFn_eq_numerA` fixes the counting integral of `g_{c'}`
as the counting integral of `A`; the two theorems below evaluate that integral, so the whole
homotopy carries the value the paper reads off its endpoint. -/

/-- **`∮_{|t|=r} A'/A = 2πi·Z(r)`.**  The counting integral of the numerator of `eq:fAC` over a
circle carrying none of its zeros is `2πi` times `Z(r) = #\{i : α_i^{-1} < r\}`.  The hypothesis
`A(r) ≠ 0` is exactly "no zero on the circle": the zeros of `A` are the positive reals
`α_i^{-1}`, so the only one that can have modulus `r` is `r` itself. -/
theorem circleIntegral_logDeriv_numerA (hα : ∀ i, 0 < α i) {r : ℝ} (hr : 0 < r)
    (hAr : numerA γ α (r : ℂ) ≠ 0) :
    (∮ z in C((0 : ℂ), r), deriv (numerA γ α) z / numerA γ α z)
      = (zeroCount α r : ℂ) * (2 * Real.pi * Complex.I) := by
  classical
  have hne : ∀ i, (α i)⁻¹ ≠ r := fun i hi =>
    hAr ((numerA_eq_zero_iff hα).mpr ⟨i, by rw [hi]⟩)
  have hx : ∀ i ∈ Finset.univ.filter fun i => (α i)⁻¹ < r,
      (((α i)⁻¹ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    intro i hi
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hα i))]
    simpa using (Finset.mem_filter.mp hi).2
  have h := circleIntegral_logDeriv_eq_card (c := (0 : ℂ)) (R := r) hr
    (Finset.univ.filter fun i => (α i)⁻¹ < r) (fun i => (((α i)⁻¹ : ℝ) : ℂ))
    (numerAQ γ α r) (numerA γ α) hx
    (fun z _ => (differentiable_numerAQ (γ := γ) (α := α) (r := r)).analyticAt z)
    (fun z hz => numerAQ_ne_zero hα hne (by simpa using mem_closedBall_zero_iff.mp hz))
    (numerA_eq_prod_mul_numerAQ hα r)
  simpa [zeroCount] using h

/-- **`∮_{|t|=r} C'/C = 2πi·P(r)`.**  The clause-2 endpoint: the counting integral of the
denominator of `eq:fAC` is `2πi` times `P(r) = #\{j : β_j^{-1} < r\}`.  The hypothesis
`C(-r) ≠ 0` is "no pole on the circle", the poles being the negative reals `-β_j^{-1}`. -/
theorem circleIntegral_logDeriv_denomC (hβ : ∀ j, 0 < β j) {r : ℝ} (hr : 0 < r)
    (hCr : denomC β ((-r : ℝ) : ℂ) ≠ 0) :
    (∮ z in C((0 : ℂ), r), deriv (denomC β) z / denomC β z)
      = (poleCount β r : ℂ) * (2 * Real.pi * Complex.I) := by
  classical
  have hne : ∀ j, (β j)⁻¹ ≠ r := fun j hj =>
    hCr ((denomC_eq_zero_iff hβ).mpr ⟨j, by rw [hj]⟩)
  have hx : ∀ j ∈ Finset.univ.filter fun j => (β j)⁻¹ < r,
      ((-(β j)⁻¹ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    intro j hj
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by simpa using inv_pos.mpr (hβ j))]
    have : (β j)⁻¹ < r := by simpa using (Finset.mem_filter.mp hj).2
    linarith
  have h := circleIntegral_logDeriv_eq_card (c := (0 : ℂ)) (R := r) hr
    (Finset.univ.filter fun j => (β j)⁻¹ < r) (fun j => ((-(β j)⁻¹ : ℝ) : ℂ))
    (denomCQ β r) (denomC β) hx
    (fun z _ => (differentiable_denomCQ (β := β) (r := r)).analyticAt z)
    (fun z hz => denomCQ_ne_zero hβ hne (by simpa using mem_closedBall_zero_iff.mp hz))
    (denomC_eq_prod_mul_denomCQ hβ r)
  simpa [poleCount] using h

/-- **Paper `lem:radial-rank`, clause 1: the count along the homotopy, as a number.**  For every
level `c'` strictly nearer `0` than `f(r)`, the counting integral of `g_{c'} = A - c'C` over
`|t| = r` is `2πi·Z(r)`.  Rouché fixes the integral along the segment
(`RadialRank.circleIntegral_logDeriv_levelFn_eq_numerA`) and
`circleIntegral_logDeriv_numerA` evaluates it at the endpoint `c' = 0`. -/
theorem circleIntegral_logDeriv_levelFn_eq_zeroCount (hγ : 0 ≤ γ) (hα : ∀ i, 0 < α i)
    (hβ : ∀ j, 0 < β j) (hnd : 0 < γ ∨ a ≠ 0 ∨ b ≠ 0) {r : ℝ} (hr : 0 < r)
    (hAr : numerA γ α (r : ℂ) ≠ 0)
    {c' : ℂ} (hc' : ‖c'‖ * ‖denomC β (r : ℂ)‖ < ‖numerA γ α (r : ℂ)‖) :
    (∮ z in C((0 : ℂ), r), deriv (levelFn γ α β c') z / levelFn γ α β c' z)
      = (zeroCount α r : ℂ) * (2 * Real.pi * Complex.I) := by
  rw [← circleIntegral_logDeriv_levelFn_eq_numerA hγ hα hβ hnd hr hAr hc']
  exact circleIntegral_logDeriv_numerA hα hr hAr

/-- **Paper `lem:radial-rank`, clause 2: the count along the homotopy, as a number.**  For every
level `c'` strictly further from `0` than `f(-r)`, the counting integral of `g_{c'}` over
`|t| = r` is `2πi·P(r)`, the value at the `c' → -∞` endpoint. -/
theorem circleIntegral_logDeriv_levelFn_eq_poleCount (hγ : 0 ≤ γ) (hα : ∀ i, 0 < α i)
    (hβ : ∀ j, 0 < β j) (hnd : 0 < γ ∨ a ≠ 0 ∨ b ≠ 0) {r : ℝ} (hr : 0 < r)
    (hCr : denomC β ((-r : ℝ) : ℂ) ≠ 0)
    {c' : ℂ} (hc' : ‖numerA γ α ((-r : ℝ) : ℂ)‖ < ‖c'‖ * ‖denomC β ((-r : ℝ) : ℂ)‖) :
    (∮ z in C((0 : ℂ), r), deriv (levelFn γ α β c') z / levelFn γ α β c' z)
      = (poleCount β r : ℂ) * (2 * Real.pi * Complex.I) := by
  rw [← circleIntegral_logDeriv_levelFn_eq_denomC hγ hα hβ hnd hr hCr hc']
  exact circleIntegral_logDeriv_denomC hβ hr hCr

/-! ## The argument principle without a factored presentation

`g_{c'} = A - c'C` is entire but, once `γ > 0`, transcendental: there is no product formula to
read its zeros off, so the read-out above cannot be applied to it directly.  What replaces the
product formula is `MeromorphicOn.extract_zeros_poles`, which turns *any* meromorphic function
with finitely many zeros and poles on a set into a factorized rational function times a
zero-free analytic one — up to equality on a codiscrete subset.  Both sides here are analytic,
so the identity principle upgrades that to equality on the whole disk, and the factored read-out
applies.

The hypotheses below are those of the paper's situation: `f` entire, and no zero on the circle.
Analyticity on a neighborhood of the closed disk would do as well; entirety is what
`Rigidity.differentiable_levelFn` supplies and it keeps the statement free of an auxiliary
radius. -/

open MeromorphicOn in
/-- **Every entire function with no zero on a circle is in factored form on that disk.**  The
zeros in the open disk appear as monic linear factors carrying their analytic order, and
everything else — the zeros outside, and the zero-free part supplied by
`MeromorphicOn.extract_zeros_poles` — is absorbed into a cofactor `q` analytic and zero-free on
the closed disk.  The factorization holds on the open disk of radius `R + 1`, an open
neighborhood of the closed disk, which is what a statement about `deriv` needs. -/
theorem exists_factored_of_analytic {c : ℂ} {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf : ∀ z, AnalyticAt ℂ f z) (hfs : ∀ z ∈ Metric.sphere c R, f z ≠ 0) :
    ∃ (s : Finset ℂ) (q : ℂ → ℂ),
      (∀ w, w ∈ s ↔ (w ∈ Metric.ball c R ∧ f w = 0)) ∧
      AnalyticOnNhd ℂ q (Metric.closedBall c R) ∧
      (∀ z ∈ Metric.closedBall c R, q z ≠ 0) ∧
      (∀ z ∈ Metric.ball c (R + 1),
        f z = (∏ w ∈ s, (z - w) ^ (analyticOrderAt f w).toNat) * q z) := by
  classical
  set U : Set ℂ := Metric.ball c (R + 1) with hUdef
  have hUopen : IsOpen U := Metric.isOpen_ball
  have hUpre : IsPreconnected U := (convex_ball c (R + 1)).isPreconnected
  have hclosed : Metric.closedBall c R ⊆ U := by
    intro z hz
    rw [Metric.mem_closedBall] at hz
    exact Metric.mem_ball.mpr (by linarith)
  have hfU : AnalyticOnNhd ℂ f U := fun z _ => hf z
  have hmU : MeromorphicOn f U := hfU.meromorphicOn
  -- `f` is not the zero function: it is nonzero at `c + R`
  have hpt : c + (R : ℂ) ∈ Metric.sphere c R := by
    simp [abs_of_pos hR]
  have hfne : f ≠ 0 := by
    intro h
    exact hfs _ hpt (by rw [h]; rfl)
  have hordne : ∀ z : ℂ, analyticOrderAt f z ≠ ⊤ := by
    intro z hz
    exact hfne ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z hf).mp hz)
  have h₂f : ∀ u : U, meromorphicOrderAt f u ≠ ⊤ := by
    rintro ⟨u, hu⟩
    rw [(hf u).meromorphicOrderAt_eq]
    simpa using hordne u
  have h₃f : (divisor f U).support.Finite :=
    MeromorphicOn.divisor_ball_support_finite (fun z _ => (hf z).meromorphicAt)
  obtain ⟨g, hg, hgne, hgeq⟩ := hmU.extract_zeros_poles h₂f h₃f
  set D := divisor f U with hD
  have hDnn : 0 ≤ D := hfU.divisor_nonneg
  -- the divisor's value is the analytic order
  have hDorder : ∀ w ∈ U, (D w).toNat = (analyticOrderAt f w).toNat := by
    intro w hw
    rw [hD, hfU.divisor_apply hw]
    lift analyticOrderAt f w to ℕ using hordne w with n hn
    simp
  -- the support of the divisor is the zero set of `f` in `U`
  have hsupp : ∀ w, w ∈ h₃f.toFinset ↔ (w ∈ U ∧ f w = 0) := by
    intro w
    rw [Set.Finite.mem_toFinset, Function.mem_support, hD]
    constructor
    · intro hne
      by_cases hw : w ∈ U
      · refine ⟨hw, ?_⟩
        by_contra hfw
        exact hne (by rw [hfU.divisor_apply hw, (hf w).analyticOrderAt_eq_zero.mpr hfw]; simp)
      · exact absurd (by simp [hw]) hne
    · rintro ⟨hw, hfw⟩
      rw [hfU.divisor_apply hw]
      have hz : analyticOrderAt f w ≠ 0 := (hf w).analyticOrderAt_ne_zero.mpr hfw
      lift analyticOrderAt f w to ℕ using hordne w with n hn
      simp only [ne_eq, Nat.cast_eq_zero] at hz ⊢
      simpa using hz
  -- the factorized rational part
  set P : ℂ → ℂ := ∏ᶠ u, (· - u) ^ D u with hP
  have hPan : AnalyticOnNhd ℂ P U := fun z _ =>
    Function.FactorizedRational.analyticAt (hDnn z)
  set F : ℂ → ℂ := fun z => P z * g z with hF
  have hFan : AnalyticOnNhd ℂ F U := fun z hz => (hPan z hz).mul (hg z hz)
  have hgeq' : f =ᶠ[codiscreteWithin U] F := by
    filter_upwards [hgeq] with z hz
    simpa [hF, Pi.smul_apply', smul_eq_mul] using hz
  -- the identity principle upgrades codiscrete equality to equality on `U`
  have hcU : c ∈ U := Metric.mem_ball_self (by linarith)
  have hfreq : ∃ᶠ z in 𝓝[≠] c, f z = F z := by
    have hmem : {z | f z = F z} ∪ Uᶜ ∈ 𝓝[≠] c :=
      mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp hgeq' c hcU
    have hUmem : U ∈ 𝓝[≠] c := nhdsWithin_le_nhds (hUopen.mem_nhds hcU)
    refine Filter.Eventually.frequently ?_
    filter_upwards [hmem, hUmem] with z h1 h2
    exact h1.resolve_right (by simpa using h2)
  have heq : Set.EqOn f F U :=
    hfU.eqOn_of_preconnected_of_frequently_eq hFan hUpre hcU hfreq
  -- evaluate the factorized rational part as a finite product
  have hPeval : ∀ z : ℂ, P z = ∏ u ∈ h₃f.toFinset, (z - u) ^ (D u).toNat := by
    intro z
    have hfin : (⇑D).HasFiniteSupport := h₃f
    rw [hP, Function.FactorizedRational.finprod_eq_fun hfin]
    change (∏ᶠ u : ℂ, (z - u) ^ D u) = _
    rw [finprod_eq_prod_of_mulSupport_subset (s := h₃f.toFinset) _ ?_]
    · exact Finset.prod_congr rfl fun u _ => by
        rw [← zpow_natCast, Int.toNat_of_nonneg (hDnn u)]
    · intro u hu
      simp only [Function.mem_mulSupport] at hu
      simp only [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
      intro hzero
      exact hu (by rw [hzero, zpow_zero])
  -- split the zeros at the circle
  set sIn := h₃f.toFinset.filter (fun w => w ∈ Metric.ball c R) with hsInDef
  set sOut := h₃f.toFinset.filter (fun w => w ∉ Metric.ball c R) with hsOutDef
  have hOutFar : ∀ u ∈ sOut, u ∉ Metric.closedBall c R := by
    intro u hu hmem
    rw [hsOutDef, Finset.mem_filter] at hu
    have hsph : u ∈ Metric.sphere c R := by
      rw [Metric.mem_sphere]
      rcases lt_or_eq_of_le (Metric.mem_closedBall.mp hmem) with h | h
      · exact absurd (Metric.mem_ball.mpr h) hu.2
      · exact h
    exact hfs u hsph ((hsupp u).mp hu.1).2
  refine ⟨sIn, fun z => (∏ u ∈ sOut, (z - u) ^ (D u).toNat) * g z, ?_, ?_, ?_, ?_⟩
  · intro w
    rw [hsInDef, Finset.mem_filter, hsupp w]
    constructor
    · rintro ⟨⟨-, hfw⟩, hw⟩
      exact ⟨hw, hfw⟩
    · rintro ⟨hw, hfw⟩
      exact ⟨⟨hclosed (Metric.ball_subset_closedBall hw), hfw⟩, hw⟩
  · exact fun z hz => (Finset.analyticAt_fun_prod _ fun u _ =>
      (analyticAt_id.sub analyticAt_const).pow _).mul (hg z (hclosed hz))
  · intro z hz
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun u hu => pow_ne_zero _ ?_) ?_
    · exact sub_ne_zero.mpr fun h => hOutFar u hu (h ▸ hz)
    · exact hgne ⟨z, hclosed hz⟩
  · intro z hz
    have hfz : f z = P z * g z := heq hz
    have hsplit2 : (∏ u ∈ h₃f.toFinset, (z - u) ^ (D u).toNat)
        = (∏ u ∈ sIn, (z - u) ^ (D u).toNat) * ∏ u ∈ sOut, (z - u) ^ (D u).toNat := by
      rw [hsInDef, hsOutDef]
      exact (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
    have hexp : (∏ u ∈ sIn, (z - u) ^ (D u).toNat)
        = ∏ u ∈ sIn, (z - u) ^ (analyticOrderAt f u).toNat := by
      refine Finset.prod_congr rfl fun u hu => ?_
      rw [hsInDef, Finset.mem_filter] at hu
      rw [hDorder u (hclosed (Metric.ball_subset_closedBall hu.2))]
    change f z = (∏ w ∈ sIn, (z - w) ^ (analyticOrderAt f w).toNat)
        * ((∏ u ∈ sOut, (z - u) ^ (D u).toNat) * g z)
    rw [hfz, hPeval z, hsplit2, hexp]
    ring

/-- **The argument principle.**  For an entire `f` with no zero on the circle `|z - c| = R`,
\[
  \oint_{|z-c|=R}\frac{f'}{f} = 2\pi i \sum_{w} \operatorname{ord}_w f ,
\]
the sum running over the zeros of `f` in the open disk.  The zero set is taken as an input
`s` pinned by `hs`; `exists_factored_of_analytic` produces one, so the hypothesis is not
vacuous. -/
theorem circleIntegral_logDeriv_eq_sum_analyticOrder {c : ℂ} {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf : ∀ z, AnalyticAt ℂ f z) (hfs : ∀ z ∈ Metric.sphere c R, f z ≠ 0)
    (s : Finset ℂ) (hs : ∀ w, w ∈ s ↔ (w ∈ Metric.ball c R ∧ f w = 0)) :
    (∮ z in C(c, R), deriv f z / f z)
      = (∑ w ∈ s, (analyticOrderAt f w).toNat : ℕ) * (2 * Real.pi * Complex.I) := by
  obtain ⟨s', q, hs', hq, hqne, hfac⟩ := exists_factored_of_analytic hR hf hfs
  have hss : s = s' := Finset.ext fun w => (hs w).trans (hs' w).symm
  subst hss
  set F : ℂ → ℂ := fun z => (∏ w ∈ s, (z - w) ^ (analyticOrderAt f w).toNat) * q z with hFdef
  have hsub : Metric.sphere c R ⊆ Metric.ball c (R + 1) := by
    intro z hz
    rw [Metric.mem_sphere] at hz
    exact Metric.mem_ball.mpr (by rw [hz]; linarith)
  have hcongr : (∮ z in C(c, R), deriv f z / f z) = ∮ z in C(c, R), deriv F z / F z := by
    refine circleIntegral.integral_congr hR.le fun z hz => ?_
    have hmem : Metric.ball c (R + 1) ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds (hsub hz)
    have hEq : f =ᶠ[𝓝 z] F := Filter.eventuallyEq_of_mem hmem hfac
    rw [hEq.deriv_eq, hfac z (hsub hz)]
  rw [hcongr]
  exact circleIntegral_logDeriv_eq_sum hR s (fun w => w)
    (fun w => (analyticOrderAt f w).toNat) q F (fun w hw => ((hs w).mp hw).1) hq hqne
    fun z => rfl

/-- **The smallest instance, and the normalization.**  Running the argument principle on
`f(z) = z - c`, whose only zero in the disk is the center, forces the order it reads there to be
`1`: the integral is one turn by `RoucheCount.circleIntegral_logDeriv_sub_center`, computed
without the argument principle.  A count off by a factor would fail here. -/
example {c : ℂ} {R : ℝ} (hR : 0 < R) :
    (analyticOrderAt (fun w : ℂ => w - c) c).toNat = 1 := by
  classical
  have hs : ∀ w : ℂ, w ∈ ({c} : Finset ℂ) ↔ (w ∈ Metric.ball c R ∧ (w - c) = 0) := by
    intro w
    simp only [Finset.mem_singleton, sub_eq_zero]
    exact ⟨fun h => ⟨h ▸ Metric.mem_ball_self hR, h⟩, fun h => h.2⟩
  have h1 := circleIntegral_logDeriv_eq_sum_analyticOrder hR
    (f := fun w : ℂ => w - c) (fun _ => analyticAt_id.sub analyticAt_const)
    (fun z hz hzero => by
      rw [Metric.mem_sphere, dist_eq_norm, sub_eq_zero.mp hzero, sub_self, norm_zero] at hz
      exact hR.ne' hz.symm)
    {c} hs
  rw [EdreiClass.circleIntegral_logDeriv_sub_center hR.ne'] at h1
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h2 := (mul_right_cancel₀ h2pi h1).symm
  rw [Finset.sum_singleton] at h2
  exact_mod_cast h2

/-! ## The level roots inside the critical disk, counted

With the argument principle available for `g_{c'}` itself, the counting integral of the homotopy
becomes a cardinality: for every level of the homotopy the zeros of `g_{c'}` in `|t| < r`,
counted with multiplicity, number exactly `Z(r)` on the positive ray and `P(r)` on the negative
one.  This is the paper's "`k` level roots inside `|t| < τ`". -/

/-- The Rouché domination is already the statement that `g_{c'}` has no zero on the circle:
`A = c'C` there would force `‖A‖ = ‖c'‖‖C‖`. -/
theorem levelFn_ne_zero_of_norm_lt_pos (hγ : 0 ≤ γ) (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hnd : 0 < γ ∨ a ≠ 0 ∨ b ≠ 0) {r : ℝ} (hr : 0 < r) (hAr : numerA γ α (r : ℂ) ≠ 0)
    {c' : ℂ} (hc' : ‖c'‖ * ‖denomC β (r : ℂ)‖ < ‖numerA γ α (r : ℂ)‖)
    {z : ℂ} (hz : ‖z‖ = r) : levelFn γ α β c' z ≠ 0 := by
  intro hzero
  have hdom := norm_mul_denomC_lt_pos hγ hα hβ hnd hr hAr hc' hz
  rw [levelFn, sub_eq_zero] at hzero
  rw [hzero, norm_mul] at hdom
  exact lt_irrefl _ hdom

/-- The clause-2 twin of `levelFn_ne_zero_of_norm_lt_pos`. -/
theorem levelFn_ne_zero_of_norm_lt_neg (hγ : 0 ≤ γ) (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hnd : 0 < γ ∨ a ≠ 0 ∨ b ≠ 0) {r : ℝ} (hr : 0 < r)
    (hCr : denomC β ((-r : ℝ) : ℂ) ≠ 0)
    {c' : ℂ} (hc' : ‖numerA γ α ((-r : ℝ) : ℂ)‖ < ‖c'‖ * ‖denomC β ((-r : ℝ) : ℂ)‖)
    {z : ℂ} (hz : ‖z‖ = r) : levelFn γ α β c' z ≠ 0 := by
  intro hzero
  have hdom := norm_numerA_lt_neg hγ hα hβ hnd hr hCr hc' hz
  rw [levelFn, sub_eq_zero] at hzero
  rw [hzero, norm_mul] at hdom
  exact lt_irrefl _ hdom

/-- **The level roots inside the disk are a finite set.**  The `hs` hypothesis of the two
counting theorems below is therefore satisfiable, and they are not vacuous. -/
theorem exists_levelRoots_finset (hγ : 0 ≤ γ) (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hnd : 0 < γ ∨ a ≠ 0 ∨ b ≠ 0) {r : ℝ} (hr : 0 < r) (hAr : numerA γ α (r : ℂ) ≠ 0)
    {c' : ℂ} (hc' : ‖c'‖ * ‖denomC β (r : ℂ)‖ < ‖numerA γ α (r : ℂ)‖) :
    ∃ s : Finset ℂ, ∀ w, w ∈ s ↔ (w ∈ Metric.ball (0 : ℂ) r ∧ levelFn γ α β c' w = 0) := by
  obtain ⟨s, -, hs, -, -, -⟩ := exists_factored_of_analytic (c := (0 : ℂ)) hr
    (fun z => (differentiable_levelFn (γ := γ) (α := α) (β := β) (c := c')).analyticAt z)
    fun z hz => levelFn_ne_zero_of_norm_lt_pos hγ hα hβ hnd hr hAr hc' (by simpa using hz)
  exact ⟨s, hs⟩

/-- **Paper `lem:radial-rank`, clause 1: the inner level roots, counted.**  For a level `c'`
strictly nearer `0` than `f(r)`, the zeros of `g_{c'} = A - c'C` in `|t| < r`, counted with
multiplicity, number `Z(r)`. -/
theorem sum_analyticOrder_levelFn_eq_zeroCount (hγ : 0 ≤ γ) (hα : ∀ i, 0 < α i)
    (hβ : ∀ j, 0 < β j) (hnd : 0 < γ ∨ a ≠ 0 ∨ b ≠ 0)
    {r : ℝ} (hr : 0 < r) (hAr : numerA γ α (r : ℂ) ≠ 0)
    {c' : ℂ} (hc' : ‖c'‖ * ‖denomC β (r : ℂ)‖ < ‖numerA γ α (r : ℂ)‖)
    (s : Finset ℂ)
    (hs : ∀ w, w ∈ s ↔ (w ∈ Metric.ball (0 : ℂ) r ∧ levelFn γ α β c' w = 0)) :
    ∑ w ∈ s, (analyticOrderAt (levelFn γ α β c') w).toNat = zeroCount α r := by
  have hne : ∀ z ∈ Metric.sphere (0 : ℂ) r, levelFn γ α β c' z ≠ 0 := fun z hz =>
    levelFn_ne_zero_of_norm_lt_pos hγ hα hβ hnd hr hAr hc' (by simpa using hz)
  have h1 := circleIntegral_logDeriv_eq_sum_analyticOrder hr
    (fun z => (differentiable_levelFn (γ := γ) (α := α) (β := β) (c := c')).analyticAt z) hne s hs
  have h2 := circleIntegral_logDeriv_levelFn_eq_zeroCount hγ hα hβ hnd hr hAr hc'
  rw [h1] at h2
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  exact_mod_cast mul_right_cancel₀ h2pi h2

/-- **Paper `lem:radial-rank`, clause 2: the inner level roots, counted.**  For a level `c'`
strictly further from `0` than `f(-r)`, the zeros of `g_{c'}` in `|t| < r`, counted with
multiplicity, number `P(r)`. -/
theorem sum_analyticOrder_levelFn_eq_poleCount (hγ : 0 ≤ γ) (hα : ∀ i, 0 < α i)
    (hβ : ∀ j, 0 < β j) (hnd : 0 < γ ∨ a ≠ 0 ∨ b ≠ 0)
    {r : ℝ} (hr : 0 < r) (hCr : denomC β ((-r : ℝ) : ℂ) ≠ 0)
    {c' : ℂ} (hc' : ‖numerA γ α ((-r : ℝ) : ℂ)‖ < ‖c'‖ * ‖denomC β ((-r : ℝ) : ℂ)‖)
    (s : Finset ℂ)
    (hs : ∀ w, w ∈ s ↔ (w ∈ Metric.ball (0 : ℂ) r ∧ levelFn γ α β c' w = 0)) :
    ∑ w ∈ s, (analyticOrderAt (levelFn γ α β c') w).toNat = poleCount β r := by
  have hne : ∀ z ∈ Metric.sphere (0 : ℂ) r, levelFn γ α β c' z ≠ 0 := fun z hz =>
    levelFn_ne_zero_of_norm_lt_neg hγ hα hβ hnd hr hCr hc' (by simpa using hz)
  have h1 := circleIntegral_logDeriv_eq_sum_analyticOrder hr
    (fun z => (differentiable_levelFn (γ := γ) (α := α) (β := β) (c := c')).analyticAt z) hne s hs
  have h2 := circleIntegral_logDeriv_levelFn_eq_poleCount hγ hα hβ hnd hr hCr hc'
  rw [h1] at h2
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  exact_mod_cast mul_right_cancel₀ h2pi h2

end ArgPrinciple

/-! ## Axiom footprint -/

/-- info: 'EdreiClass.ArgPrinciple.circleIntegral_sum_sub_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArgPrinciple.circleIntegral_sum_sub_inv

/-- info: 'EdreiClass.ArgPrinciple.circleIntegral_logDeriv_eq_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArgPrinciple.circleIntegral_logDeriv_eq_card

/-- info: 'EdreiClass.ArgPrinciple.circleIntegral_sum_nsmul_sub_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArgPrinciple.circleIntegral_sum_nsmul_sub_inv

/-- info: 'EdreiClass.ArgPrinciple.circleIntegral_logDeriv_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArgPrinciple.circleIntegral_logDeriv_eq_sum

/-- info: 'EdreiClass.ArgPrinciple.numerA_eq_prod_mul_numerAQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArgPrinciple.numerA_eq_prod_mul_numerAQ

/-- info: 'EdreiClass.ArgPrinciple.denomC_eq_prod_mul_denomCQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArgPrinciple.denomC_eq_prod_mul_denomCQ

/-- info: 'EdreiClass.ArgPrinciple.numerAQ_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArgPrinciple.numerAQ_ne_zero

/-- info: 'EdreiClass.ArgPrinciple.denomCQ_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArgPrinciple.denomCQ_ne_zero

/-- info: 'EdreiClass.ArgPrinciple.circleIntegral_logDeriv_numerA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArgPrinciple.circleIntegral_logDeriv_numerA

/-- info: 'EdreiClass.ArgPrinciple.circleIntegral_logDeriv_denomC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArgPrinciple.circleIntegral_logDeriv_denomC

/-- info: 'EdreiClass.ArgPrinciple.circleIntegral_logDeriv_levelFn_eq_zeroCount' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ArgPrinciple.circleIntegral_logDeriv_levelFn_eq_zeroCount

/-- info: 'EdreiClass.ArgPrinciple.circleIntegral_logDeriv_levelFn_eq_poleCount' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ArgPrinciple.circleIntegral_logDeriv_levelFn_eq_poleCount

/-- info: 'EdreiClass.ArgPrinciple.exists_factored_of_analytic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArgPrinciple.exists_factored_of_analytic

/-- info: 'EdreiClass.ArgPrinciple.circleIntegral_logDeriv_eq_sum_analyticOrder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ArgPrinciple.circleIntegral_logDeriv_eq_sum_analyticOrder

/-- info: 'EdreiClass.ArgPrinciple.exists_levelRoots_finset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArgPrinciple.exists_levelRoots_finset

/-- info: 'EdreiClass.ArgPrinciple.sum_analyticOrder_levelFn_eq_zeroCount' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ArgPrinciple.sum_analyticOrder_levelFn_eq_zeroCount

/-- info: 'EdreiClass.ArgPrinciple.sum_analyticOrder_levelFn_eq_poleCount' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ArgPrinciple.sum_analyticOrder_levelFn_eq_poleCount

end EdreiClass
