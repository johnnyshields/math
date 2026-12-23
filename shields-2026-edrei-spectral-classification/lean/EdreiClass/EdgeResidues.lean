/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import EdreiClass.Rigidity
import EdreiClass.TwoCluster

/-!
# The cubic coefficient of `eq:edge-uniformizer`, and `eq:beta-shift`

Formalizes `shields-2026-edrei-spectral-classification.tex`, §9 «Generic bi-infinite bands
and two sinc edges» (`sec:bands`, `lem:edge-normal-form`, `eq:edge-uniformizer`,
`eq:beta-shift`), completing what `TwoCluster` leaves at second order.

`TwoCluster` proves `eq:edge-morse` and `eq:Cpm` (`edgeParam_sub`, `scaleConst_div_pi_sq`)
and `Rigidity.iteratedDeriv_two_symbolF` gives `f''(τ) = -f(τ)R'(τ)/τ`.  Both stop at the
second derivative, and `lem:edge-normal-form` needs the third: the cubic coefficient

  `a = τ f'''(τ) / (6 f''(τ))`

of `eq:edge-uniformizer`, and with it the endpoint shift `β_{k,±}` of `eq:beta-shift`.

## The third derivative of the symbol

* `pickDeriv2` and `hasDerivAt_pickDeriv` — `R''`, the second derivative of `eq:PickR`.
* `iteratedDeriv_three_symbolF` — **`f'''(τ) = -f(τ)(τR''(τ) - 2R'(τ))/τ²`** at a nonzero
  critical point.  Proved by differentiating `z f'(z) = -R(z) f(z)`, which is `eq:PickR`
  cleared of denominators, twice: the first differentiation at `τ` is
  `iteratedDeriv_two_symbolF`, the second is this.  Nothing here needs an expansion.

## The cubic coefficient, from the Morse coordinate

`eq:edge-uniformizer` reads `a` off `t_± = τ(1 ± iθ + aθ² + O(θ³))`.  In the Morse
coordinate of `Confluence.exists_morse_inverse` — `t = ψ(u)` with `f(ψ(u)) = f(τ) + κu²`,
`ψ` analytic, `ψ(0) = τ` — the same coefficient is `a = -τψ''(0)/(2ψ'(0)²)`, because the
uniformizer `θ` of `eq:edge-theta` is odd with `θ'(0) = ψ'(0)/(iτ)`, and

* `morse_deriv_two` — **`ψ''(0) = -f'''(τ)ψ'(0)²/(3f''(τ))`**, from the Morse identity
  differentiated three times.  The first two differentiations are `f'(τ) = 0` and
  `f''(τ)ψ'(0)² = 2κ` (`morse_deriv_one_sq`, which is `eq:edge-morse`'s constant); the
  third is the cubic term.
* `edgeCubic_eq` — **`a = τ f'''(τ)/(6 f''(τ))`**, the value `eq:edge-uniformizer`
  asserts, obtained by substitution.  No asymptotic expansion is used anywhere: the
  paper's `s_± = ±σ - f'''σ²/(6f'') + O(σ³)` is a route to the coefficient, not the
  content, and the Morse chain rule reaches it exactly.
* `edgeCubic_sub_eq` — the paper's own reduction `τf'''/(2f'') - a = τf'''/(3f'')`, the
  coefficient of the linear term of `f'(t_+)` in `θ`.

## `eq:beta-shift`

* `innerLogDeriv_eq` — `τ g'(τ)/g(τ) = -k + 2τ Σ_ν (τ - t_ν)^{-1}` for the inner-cluster
  factor `g(t) = t^{-k} ∏_ν (t - t_ν)²` of `lem:edge-normal-form`'s proof.
* `betaShift` and `betaShift_eq_neg_deltaDeriv` — `eq:beta-shift` itself:
  `-δ'(0) = k + τf'''(τ)/(3f''(τ)) - 2τ Σ_ν (τ - t_ν)^{-1}`, given the proof's
  `δ'(0) = τg'(τ)/g(τ) - τf'''(τ)/(3f''(τ))`.

What is **not** proved: that `-τψ''(0)/(2ψ'(0)²)` is the `θ²` Taylor coefficient of
`t_+/τ`.  That is the change of coordinate from `u` to the uniformizer `θ` of
`eq:edge-theta`, and needs `θ` odd with `θ'(0) ≠ 0` — both in `TwoCluster`
(`edgeTheta_neg`, `hasDerivAt_edgeTheta`) — composed to second order.  `edgeCubicMorse`
carries the `u`-coordinate reading in its definition, so no theorem below asserts the
`θ`-coordinate one.  Also not proved: that `δ'(0)` has the value the proof of
`lem:edge-normal-form` computes for it, which is a statement about `arg` of the amplitude.

`scripts/verify_edge_uniformizer_expansion.py` checks the five expansion steps of
`lem:edge-normal-form` symbolically, and `scripts/verify_edge_third_derivative.py` checks
`iteratedDeriv_three_symbolF` and `morse_deriv_two` numerically.

Sorry-free.
-/

open Set Filter Topology

namespace EdreiClass

namespace EdgeResidues

open Rigidity

variable {a b : ℕ} {γ : ℝ} {α : Fin a → ℝ} {β : Fin b → ℝ}

/-! ## `R''`, the second derivative of `eq:PickR` -/

/-- The second derivative of `eq:PickR`:
`R''(z) = 2∑_i α_i²/(1-α_i z)³ - 2∑_j β_j²/(1+β_j z)³`.

`γ` is absent: the exponential factor of `eq:fAC` contributes the linear term `γz` to `R`,
which survives one differentiation and not two. -/
noncomputable def pickDeriv2 (α : Fin a → ℝ) (β : Fin b → ℝ) (z : ℂ) : ℂ :=
  2 * (∑ i, (α i : ℂ) ^ 2 / (1 - (α i : ℂ) * z) ^ 3)
    - 2 * ∑ j, (β j : ℂ) ^ 2 / (1 + (β j : ℂ) * z) ^ 3

theorem hasDerivAt_pickDeriv {z : ℂ} (hzα : ∀ i, (1 : ℂ) - (α i : ℂ) * z ≠ 0)
    (hzβ : ∀ j, (1 : ℂ) + (β j : ℂ) * z ≠ 0) :
    HasDerivAt (pickDeriv γ α β) (pickDeriv2 α β z) z := by
  have h1 : ∀ i : Fin a, HasDerivAt (fun w : ℂ => (α i : ℂ) / (1 - (α i : ℂ) * w) ^ 2)
      (2 * ((α i : ℂ) ^ 2 / (1 - (α i : ℂ) * z) ^ 3)) z := by
    intro i
    have hn : HasDerivAt (fun w : ℂ => (α i : ℂ) * w) (α i : ℂ) z := by
      simpa using (hasDerivAt_id z).const_mul ((α i : ℂ))
    have hd : HasDerivAt (fun w : ℂ => 1 - (α i : ℂ) * w) (-(α i : ℂ)) z := hn.const_sub 1
    have hd2 : HasDerivAt (fun w : ℂ => (1 - (α i : ℂ) * w) ^ 2)
        (2 * (1 - (α i : ℂ) * z) * -(α i : ℂ)) z := by
      simpa using hd.fun_pow 2
    have hne : ((1 : ℂ) - (α i : ℂ) * z) ^ 2 ≠ 0 := pow_ne_zero _ (hzα i)
    refine ((hasDerivAt_const z ((α i : ℂ))).div hd2 hne).congr_deriv ?_
    field_simp
    ring
  have h2 : ∀ j : Fin b, HasDerivAt (fun w : ℂ => (β j : ℂ) / (1 + (β j : ℂ) * w) ^ 2)
      (-(2 * ((β j : ℂ) ^ 2 / (1 + (β j : ℂ) * z) ^ 3))) z := by
    intro j
    have hn : HasDerivAt (fun w : ℂ => (β j : ℂ) * w) (β j : ℂ) z := by
      simpa using (hasDerivAt_id z).const_mul ((β j : ℂ))
    have hd : HasDerivAt (fun w : ℂ => 1 + (β j : ℂ) * w) ((β j : ℂ)) z := hn.const_add 1
    have hd2 : HasDerivAt (fun w : ℂ => (1 + (β j : ℂ) * w) ^ 2)
        (2 * (1 + (β j : ℂ) * z) * (β j : ℂ)) z := by
      simpa using hd.fun_pow 2
    have hne : ((1 : ℂ) + (β j : ℂ) * z) ^ 2 ≠ 0 := pow_ne_zero _ (hzβ j)
    refine ((hasDerivAt_const z ((β j : ℂ))).div hd2 hne).congr_deriv ?_
    field_simp
    ring
  have hs1 : HasDerivAt (fun w : ℂ => ∑ i, (α i : ℂ) / (1 - (α i : ℂ) * w) ^ 2)
      (∑ i, 2 * ((α i : ℂ) ^ 2 / (1 - (α i : ℂ) * z) ^ 3)) z :=
    HasDerivAt.fun_sum fun i _ => h1 i
  have hs2 : HasDerivAt (fun w : ℂ => ∑ j, (β j : ℂ) / (1 + (β j : ℂ) * w) ^ 2)
      (∑ j, -(2 * ((β j : ℂ) ^ 2 / (1 + (β j : ℂ) * z) ^ 3))) z :=
    HasDerivAt.fun_sum fun j _ => h2 j
  have := ((hasDerivAt_const z (γ : ℂ)).add hs1).add hs2
  refine this.congr_deriv ?_
  simp only [pickDeriv2, Finset.sum_neg_distrib, Finset.mul_sum]
  ring

/-! ## The third derivative of the symbol at a critical point -/

theorem analyticAt_symbolF {z : ℂ} (hC : denomC β z ≠ 0) :
    AnalyticAt ℂ (symbolF γ α β) z := by
  have hAa : AnalyticAt ℂ (numerA γ α) z :=
    (differentiable_numerA (γ := γ) (α := α)).differentiableOn.analyticAt
      (isOpen_univ.mem_nhds (mem_univ z))
  have hCa : AnalyticAt ℂ (denomC β) z :=
    (differentiable_denomC (β := β)).differentiableOn.analyticAt
      (isOpen_univ.mem_nhds (mem_univ z))
  exact hAa.div hCa hC

/-- **`lem:edge-normal-form`, the third derivative.**  At a nonzero critical point of the
symbol of `eq:fAC`,
`f'''(τ) = -f(τ)·(τR''(τ) - 2R'(τ))/τ²`.
The proof differentiates `z f'(z) = -R(z)f(z)` — `eq:PickR` cleared of denominators — twice
and evaluates at `τ`, where `f'(τ) = 0` and `R(τ) = 0`.  The single differentiation is
`Rigidity.iteratedDeriv_two_symbolF`. -/
theorem iteratedDeriv_three_symbolF {z : ℂ} (hz : z ≠ 0) (hA : numerA γ α z ≠ 0)
    (hC : denomC β z ≠ 0) (hcrit : deriv (symbolF γ α β) z = 0) :
    iteratedDeriv 3 (symbolF γ α β) z
      = -(symbolF γ α β z * (z * pickDeriv2 α β z - 2 * pickDeriv γ α β z)) / z ^ 2 := by
  have hAev : ∀ᶠ w in 𝓝 z, numerA γ α w ≠ 0 :=
    (differentiable_numerA (γ := γ) (α := α)).continuous.continuousAt.eventually_ne hA
  have hCev : ∀ᶠ w in 𝓝 z, denomC β w ≠ 0 :=
    (differentiable_denomC (β := β)).continuous.continuousAt.eventually_ne hC
  have hfa : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ (symbolF γ α β) w :=
    (analyticAt_symbolF hC).eventually_analyticAt
  -- `w f'(w) = -R(w) f(w)` near `z`
  have E0 : (fun w => w * deriv (symbolF γ α β) w)
      =ᶠ[𝓝 z] fun w => -(pickR γ α β w) * symbolF γ α β w := by
    filter_upwards [hAev, hCev] with w hw1 hw2
    rw [deriv_symbolF hw1 hw2, pickR_eq_neg_mul_logDerivF]
    ring
  -- one differentiation
  have hL1 : ∀ᶠ w in 𝓝 z, deriv (fun v => v * deriv (symbolF γ α β) v) w
      = deriv (symbolF γ α β) w + w * deriv (deriv (symbolF γ α β)) w := by
    filter_upwards [hfa] with w hw
    have h : HasDerivAt (fun v : ℂ => v * deriv (symbolF γ α β) v)
        (1 * deriv (symbolF γ α β) w + w * deriv (deriv (symbolF γ α β)) w) w :=
      (hasDerivAt_id' (x := w)).fun_mul hw.deriv.differentiableAt.hasDerivAt
    rw [h.deriv]; ring
  have hR1 : ∀ᶠ w in 𝓝 z, deriv (fun v => -(pickR γ α β v) * symbolF γ α β v) w
      = -(pickDeriv γ α β w) * symbolF γ α β w
        - pickR γ α β w * deriv (symbolF γ α β) w := by
    filter_upwards [hAev, hCev, hfa] with w hw1 hw2 hw3
    have hp := hasDerivAt_pickR (γ := γ) (one_sub_ne_zero_of_numerA hw1)
      (one_add_ne_zero_of_denomC hw2)
    have h : HasDerivAt (fun v : ℂ => -(pickR γ α β v) * symbolF γ α β v)
        (-(pickDeriv γ α β w) * symbolF γ α β w
          + -(pickR γ α β w) * deriv (symbolF γ α β) w) w :=
      hp.fun_neg.fun_mul hw3.differentiableAt.hasDerivAt
    rw [h.deriv]; ring
  have E1 : (fun w => deriv (symbolF γ α β) w + w * deriv (deriv (symbolF γ α β)) w)
      =ᶠ[𝓝 z] fun w => -(pickDeriv γ α β w) * symbolF γ α β w
        - pickR γ α β w * deriv (symbolF γ α β) w := by
    filter_upwards [E0.deriv, hL1, hR1] with w h h1 h2
    rw [← h1, h, h2]
  -- a second differentiation
  have hL2 : ∀ᶠ w in 𝓝 z,
      deriv (fun v => deriv (symbolF γ α β) v + v * deriv (deriv (symbolF γ α β)) v) w
      = 2 * deriv (deriv (symbolF γ α β)) w
        + w * deriv (deriv (deriv (symbolF γ α β))) w := by
    filter_upwards [hfa] with w hw
    have h : HasDerivAt (fun v : ℂ => deriv (symbolF γ α β) v
          + v * deriv (deriv (symbolF γ α β)) v)
        (deriv (deriv (symbolF γ α β)) w
          + (1 * deriv (deriv (symbolF γ α β)) w
            + w * deriv (deriv (deriv (symbolF γ α β))) w)) w :=
      hw.deriv.differentiableAt.hasDerivAt.fun_add
        ((hasDerivAt_id' (x := w)).fun_mul hw.deriv.deriv.differentiableAt.hasDerivAt)
    rw [h.deriv]; ring
  have hR2 : ∀ᶠ w in 𝓝 z, deriv (fun v => -(pickDeriv γ α β v) * symbolF γ α β v
        - pickR γ α β v * deriv (symbolF γ α β) v) w
      = -(pickDeriv2 α β w) * symbolF γ α β w
        - 2 * pickDeriv γ α β w * deriv (symbolF γ α β) w
        - pickR γ α β w * deriv (deriv (symbolF γ α β)) w := by
    filter_upwards [hAev, hCev, hfa] with w hw1 hw2 hw3
    have hzα := one_sub_ne_zero_of_numerA (γ := γ) hw1
    have hzβ := one_add_ne_zero_of_denomC (β := β) hw2
    have hp1 := hasDerivAt_pickR (γ := γ) hzα hzβ
    have hp2 := hasDerivAt_pickDeriv (γ := γ) hzα hzβ
    have h : HasDerivAt (fun v : ℂ => -(pickDeriv γ α β v) * symbolF γ α β v
          - pickR γ α β v * deriv (symbolF γ α β) v)
        ((-(pickDeriv2 α β w) * symbolF γ α β w
            + -(pickDeriv γ α β w) * deriv (symbolF γ α β) w)
          - (pickDeriv γ α β w * deriv (symbolF γ α β) w
            + pickR γ α β w * deriv (deriv (symbolF γ α β)) w)) w :=
      (hp2.fun_neg.fun_mul hw3.differentiableAt.hasDerivAt).fun_sub
        (hp1.fun_mul hw3.deriv.differentiableAt.hasDerivAt)
    rw [h.deriv]; ring
  have E2 : ∀ᶠ w in 𝓝 z, 2 * deriv (deriv (symbolF γ α β)) w
        + w * deriv (deriv (deriv (symbolF γ α β))) w
      = -(pickDeriv2 α β w) * symbolF γ α β w
        - 2 * pickDeriv γ α β w * deriv (symbolF γ α β) w
        - pickR γ α β w * deriv (deriv (symbolF γ α β)) w := by
    filter_upwards [E1.deriv, hL2, hR2] with w h h1 h2
    rw [← h1, h, h2]
  -- evaluate at `z`
  have hRz : pickR γ α β z = 0 := by
    rw [pickR_eq_neg_mul_logDerivF, logDerivF_eq_zero_of_deriv_eq_zero hA hC hcrit, mul_zero]
  have hkey := E2.self_of_nhds
  rw [hcrit, hRz] at hkey
  have h2nd : deriv (deriv (symbolF γ α β)) z
      = -(symbolF γ α β z * pickDeriv γ α β z) / z := by
    have := iteratedDeriv_two_symbolF hz hA hC hcrit
    rwa [iteratedDeriv_succ, iteratedDeriv_one] at this
  have h3rd : iteratedDeriv 3 (symbolF γ α β) z
      = deriv (deriv (deriv (symbolF γ α β))) z := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
  rw [h3rd]
  rw [h2nd] at hkey
  field_simp at hkey ⊢
  linear_combination hkey

/-! ## The cubic coefficient from the Morse coordinate -/

/-- The cubic coefficient `a` of `eq:edge-uniformizer`, read in the Morse coordinate of
`Confluence.exists_morse_inverse`: with `t = ψ(u)` and `f(ψ(u)) = f(τ) + κu²`, the
uniformizer `θ` of `eq:edge-theta` is odd with `θ'(0) = ψ'(0)/(iτ)`, so the `θ²`
coefficient of `t_+/τ` is `-τψ''(0)/(2ψ'(0)²)`. -/
noncomputable def edgeCubicMorse (τ psi1 psi2 : ℂ) : ℂ := -(τ * psi2) / (2 * psi1 ^ 2)

/-- The Morse identity `f(ψ(u)) = f(τ) + κu²` differentiated once, twice and three times on a
neighborhood of the origin.  Everything the cubic coefficient needs is here; the paper's
`s_± = ±σ - f'''σ²/(6f'') + O(σ³)` is one way of reading the third line, not an input. -/
private theorem morse_chain {f ψ : ℂ → ℂ} {κ τ : ℂ}
    (hf : AnalyticAt ℂ f τ) (hψ : AnalyticAt ℂ ψ 0) (hψ0 : ψ 0 = τ)
    (heq : ∀ᶠ w in 𝓝 (0 : ℂ), f (ψ w) = f τ + κ * w ^ 2) :
    (∀ᶠ w in 𝓝 (0 : ℂ), deriv f (ψ w) * deriv ψ w = 2 * κ * w) ∧
      (∀ᶠ w in 𝓝 (0 : ℂ), deriv (deriv f) (ψ w) * deriv ψ w ^ 2
        + deriv f (ψ w) * deriv (deriv ψ) w = 2 * κ) ∧
      (∀ᶠ w in 𝓝 (0 : ℂ), deriv (deriv (deriv f)) (ψ w) * deriv ψ w ^ 3
        + 3 * (deriv (deriv f) (ψ w) * (deriv ψ w * deriv (deriv ψ) w))
        + deriv f (ψ w) * deriv (deriv (deriv ψ)) w = 0) := by
  have hψn : ∀ᶠ w in 𝓝 (0 : ℂ), AnalyticAt ℂ ψ w := hψ.eventually_analyticAt
  have htend : Tendsto ψ (𝓝 0) (𝓝 τ) := hψ0 ▸ hψ.continuousAt
  have hfn : ∀ᶠ w in 𝓝 (0 : ℂ), AnalyticAt ℂ f (ψ w) := htend.eventually hf.eventually_analyticAt
  -- first differentiation
  have hL1 : ∀ᶠ w in 𝓝 (0 : ℂ), deriv (fun v => f (ψ v)) w = deriv f (ψ w) * deriv ψ w := by
    filter_upwards [hψn, hfn] with w h1 h2
    exact (h2.differentiableAt.hasDerivAt.comp w h1.differentiableAt.hasDerivAt).deriv
  have hR1 : ∀ w : ℂ, deriv (fun v : ℂ => f τ + κ * v ^ 2) w = 2 * κ * w := fun w => by
    have h : HasDerivAt (fun v : ℂ => f τ + κ * v ^ 2) (2 * κ * w) w := by
      refine ((hasDerivAt_const w (f τ)).fun_add
        (((hasDerivAt_id' (x := w)).fun_pow 2).const_mul κ)).congr_deriv ?_
      push_cast; ring
    exact h.deriv
  have E1 : ∀ᶠ w in 𝓝 (0 : ℂ), deriv f (ψ w) * deriv ψ w = 2 * κ * w := by
    filter_upwards [Filter.EventuallyEq.deriv heq, hL1] with w h h1
    rw [← h1, h, hR1]
  -- second differentiation
  have hL2 : ∀ᶠ w in 𝓝 (0 : ℂ), deriv (fun v => deriv f (ψ v) * deriv ψ v) w
      = deriv (deriv f) (ψ w) * deriv ψ w ^ 2 + deriv f (ψ w) * deriv (deriv ψ) w := by
    filter_upwards [hψn, hfn] with w h1 h2
    have ha : HasDerivAt (fun v => deriv f (ψ v)) (deriv (deriv f) (ψ w) * deriv ψ w) w :=
      (h2.deriv.differentiableAt.hasDerivAt).comp w h1.differentiableAt.hasDerivAt
    have hb : HasDerivAt (deriv ψ) (deriv (deriv ψ) w) w := h1.deriv.differentiableAt.hasDerivAt
    have h : HasDerivAt (fun v : ℂ => deriv f (ψ v) * deriv ψ v)
        (deriv (deriv f) (ψ w) * deriv ψ w * deriv ψ w
          + deriv f (ψ w) * deriv (deriv ψ) w) w := ha.fun_mul hb
    rw [h.deriv]; ring
  have hR2 : ∀ w : ℂ, deriv (fun v : ℂ => 2 * κ * v) w = 2 * κ := fun w => by
    have h : HasDerivAt (fun v : ℂ => 2 * κ * v) (2 * κ * 1) w :=
      (hasDerivAt_id' (x := w)).const_mul (2 * κ)
    rw [h.deriv]; ring
  have E2 : ∀ᶠ w in 𝓝 (0 : ℂ), deriv (deriv f) (ψ w) * deriv ψ w ^ 2
      + deriv f (ψ w) * deriv (deriv ψ) w = 2 * κ := by
    filter_upwards [Filter.EventuallyEq.deriv E1, hL2] with w h h1
    rw [← h1, h, hR2]
  -- third differentiation
  have hL3 : ∀ᶠ w in 𝓝 (0 : ℂ),
      deriv (fun v => deriv (deriv f) (ψ v) * deriv ψ v ^ 2 + deriv f (ψ v) * deriv (deriv ψ) v) w
      = deriv (deriv (deriv f)) (ψ w) * deriv ψ w ^ 3
        + 3 * (deriv (deriv f) (ψ w) * (deriv ψ w * deriv (deriv ψ) w))
        + deriv f (ψ w) * deriv (deriv (deriv ψ)) w := by
    filter_upwards [hψn, hfn] with w h1 h2
    have hψ1 : HasDerivAt ψ (deriv ψ w) w := h1.differentiableAt.hasDerivAt
    have hψ2 : HasDerivAt (deriv ψ) (deriv (deriv ψ) w) w := h1.deriv.differentiableAt.hasDerivAt
    have hψ3 : HasDerivAt (deriv (deriv ψ)) (deriv (deriv (deriv ψ)) w) w :=
      h1.deriv.deriv.differentiableAt.hasDerivAt
    have hf1 : HasDerivAt (fun v => deriv f (ψ v)) (deriv (deriv f) (ψ w) * deriv ψ w) w :=
      (h2.deriv.differentiableAt.hasDerivAt).comp w hψ1
    have hf2 : HasDerivAt (fun v => deriv (deriv f) (ψ v))
        (deriv (deriv (deriv f)) (ψ w) * deriv ψ w) w :=
      (h2.deriv.deriv.differentiableAt.hasDerivAt).comp w hψ1
    have hsq : HasDerivAt (fun v : ℂ => deriv ψ v ^ 2)
        (2 * deriv ψ w * deriv (deriv ψ) w) w := by
      refine (hψ2.fun_pow 2).congr_deriv ?_
      push_cast; ring
    have h : HasDerivAt (fun v : ℂ => deriv (deriv f) (ψ v) * deriv ψ v ^ 2
          + deriv f (ψ v) * deriv (deriv ψ) v)
        (deriv (deriv (deriv f)) (ψ w) * deriv ψ w ^ 3
          + 3 * (deriv (deriv f) (ψ w) * (deriv ψ w * deriv (deriv ψ) w))
          + deriv f (ψ w) * deriv (deriv (deriv ψ)) w) w := by
      refine ((hf2.fun_mul hsq).fun_add (hf1.fun_mul hψ3)).congr_deriv ?_
      ring
    exact h.deriv
  have hR3 : ∀ w : ℂ, deriv (fun _ : ℂ => 2 * κ) w = 0 := fun w => deriv_const w _
  have E3 : ∀ᶠ w in 𝓝 (0 : ℂ), deriv (deriv (deriv f)) (ψ w) * deriv ψ w ^ 3
      + 3 * (deriv (deriv f) (ψ w) * (deriv ψ w * deriv (deriv ψ) w))
      + deriv f (ψ w) * deriv (deriv (deriv ψ)) w = 0 := by
    filter_upwards [Filter.EventuallyEq.deriv E2, hL3] with w h h1
    rw [← h1, h, hR3]
  exact ⟨E1, E2, E3⟩

/-- **`eq:edge-morse`'s constant, from the Morse chain rule**: `f''(τ)ψ'(0)² = 2κ`.  This is
the second of the three differentiations of the Morse identity; `TwoCluster.edgeParam_sub`
and `scaleConst_div_pi_sq` carry it downstream as `𝒞_{k,±}/π² = p_*²κτ²`. -/
theorem morse_deriv_one_sq {f ψ : ℂ → ℂ} {κ τ : ℂ}
    (hf : AnalyticAt ℂ f τ) (hψ : AnalyticAt ℂ ψ 0) (hψ0 : ψ 0 = τ)
    (heq : ∀ᶠ w in 𝓝 (0 : ℂ), f (ψ w) = f τ + κ * w ^ 2) (hcrit : deriv f τ = 0) :
    deriv (deriv f) τ * deriv ψ 0 ^ 2 = 2 * κ := by
  obtain ⟨-, hE2, -⟩ := morse_chain hf hψ hψ0 heq
  have h := hE2.self_of_nhds
  rw [hψ0, hcrit] at h
  linear_combination h

/-- **The cubic term of the Morse chain rule**: `ψ''(0) = -f'''(τ)ψ'(0)²/(3f''(τ))`.
Differentiating `f(ψ(u)) = f(τ) + κu²` three times gives
`f'''(ψ)ψ'³ + 3f''(ψ)ψ'ψ'' + f'(ψ)ψ''' = 0`, which at `u = 0` loses its last term to
`f'(τ) = 0`. -/
theorem morse_deriv_two {f ψ : ℂ → ℂ} {κ τ : ℂ}
    (hf : AnalyticAt ℂ f τ) (hψ : AnalyticAt ℂ ψ 0) (hψ0 : ψ 0 = τ)
    (heq : ∀ᶠ w in 𝓝 (0 : ℂ), f (ψ w) = f τ + κ * w ^ 2) (hcrit : deriv f τ = 0)
    (hf2 : deriv (deriv f) τ ≠ 0) (hψ1 : deriv ψ 0 ≠ 0) :
    deriv (deriv ψ) 0
      = -(deriv (deriv (deriv f)) τ * deriv ψ 0 ^ 2) / (3 * deriv (deriv f) τ) := by
  obtain ⟨-, -, hE3⟩ := morse_chain hf hψ hψ0 heq
  have h := hE3.self_of_nhds
  rw [hψ0, hcrit] at h
  have hmul : deriv ψ 0 * (deriv (deriv (deriv f)) τ * deriv ψ 0 ^ 2
      + 3 * (deriv (deriv f) τ * deriv (deriv ψ) 0)) = 0 := by linear_combination h
  have hcore : deriv (deriv (deriv f)) τ * deriv ψ 0 ^ 2
      + 3 * (deriv (deriv f) τ * deriv (deriv ψ) 0) = 0 :=
    (mul_eq_zero.mp hmul).resolve_left hψ1
  field_simp
  linear_combination hcore

/-- **`eq:edge-uniformizer`, the cubic coefficient.**  `a = τ f'''(τ)/(6 f''(τ))`. -/
theorem edgeCubic_eq {f ψ : ℂ → ℂ} {κ τ : ℂ}
    (hf : AnalyticAt ℂ f τ) (hψ : AnalyticAt ℂ ψ 0) (hψ0 : ψ 0 = τ)
    (heq : ∀ᶠ w in 𝓝 (0 : ℂ), f (ψ w) = f τ + κ * w ^ 2) (hcrit : deriv f τ = 0)
    (hf2 : deriv (deriv f) τ ≠ 0) (hψ1 : deriv ψ 0 ≠ 0) :
    edgeCubicMorse τ (deriv ψ 0) (deriv (deriv ψ) 0)
      = τ * deriv (deriv (deriv f)) τ / (6 * deriv (deriv f) τ) := by
  rw [edgeCubicMorse, morse_deriv_two hf hψ hψ0 heq hcrit hf2 hψ1]
  field_simp
  ring

/-- The paper's reduction inside the proof of `lem:edge-normal-form`: the linear coefficient
of `f'(t_+)` in `θ` is `τf'''/(2f'') - a`, and with `a = τf'''/(6f'')` that is
`τf'''/(3f'')` — the constant of `eq:beta-shift`. -/
theorem edgeCubic_sub_eq {τ f2 f3 : ℂ} (hf2 : f2 ≠ 0) :
    τ * f3 / (2 * f2) - τ * f3 / (6 * f2) = τ * f3 / (3 * f2) := by
  field_simp
  ring

/-! ## `eq:beta-shift` -/

/-- The inner-cluster factor `g(t) = t^{-k} ∏_ν (t - t_ν)²` of the proof of
`lem:edge-normal-form`. -/
noncomputable def innerG {ι : Type*} (k : ℕ) (t : ι → ℂ) (s : Finset ι) (w : ℂ) : ℂ :=
  (∏ ν ∈ s, (w - t ν) ^ 2) / w ^ k

/-- **The inner-cluster logarithmic derivative of `lem:edge-normal-form`**:
`τ g'(τ)/g(τ) = -k + 2τ ∑_ν (τ - t_ν)^{-1}`. -/
theorem innerLogDeriv_eq {ι : Type*} (k : ℕ) (t : ι → ℂ) (s : Finset ι) {τ : ℂ}
    (hτ : τ ≠ 0) (ht : ∀ ν ∈ s, τ - t ν ≠ 0) :
    τ * logDeriv (innerG k t s) τ = -(k : ℂ) + 2 * τ * ∑ ν ∈ s, (τ - t ν)⁻¹ := by
  have hnum : (∏ ν ∈ s, (τ - t ν) ^ 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ν hν => pow_ne_zero _ (ht ν hν)
  have hden : τ ^ k ≠ 0 := pow_ne_zero _ hτ
  have hsub : ∀ ν : ι, DifferentiableAt ℂ (fun w : ℂ => w - t ν) τ :=
    fun ν => differentiableAt_id.sub_const (t ν)
  have hdnum : DifferentiableAt ℂ (fun w : ℂ => ∏ ν ∈ s, (w - t ν) ^ 2) τ :=
    DifferentiableAt.fun_finsetProd fun ν _ => (hsub ν).fun_pow 2
  have hdden : DifferentiableAt ℂ (fun w : ℂ => w ^ k) τ := by fun_prop
  have hsplit : logDeriv (innerG k t s) τ
      = logDeriv (fun w : ℂ => ∏ ν ∈ s, (w - t ν) ^ 2) τ - logDeriv (fun w : ℂ => w ^ k) τ :=
    logDeriv_div τ hnum hden hdnum hdden
  have hprod : logDeriv (fun w : ℂ => ∏ ν ∈ s, (w - t ν) ^ 2) τ
      = ∑ ν ∈ s, 2 * (τ - t ν)⁻¹ := by
    rw [show (fun w : ℂ => ∏ ν ∈ s, (w - t ν) ^ 2)
        = (∏ ν ∈ s, (fun w : ℂ => (w - t ν) ^ 2) ·) from funext fun w => by simp,
      logDeriv_fun_prod (f := fun ν (w : ℂ) => (w - t ν) ^ 2)
        (fun ν hν => pow_ne_zero _ (ht ν hν)) (fun ν _ => (hsub ν).fun_pow 2)]
    refine Finset.sum_congr rfl fun ν hν => ?_
    rw [logDeriv_fun_pow (hsub ν) 2, logDeriv_apply]
    have hd1 : deriv (fun w : ℂ => w - t ν) τ = 1 := by simp
    rw [hd1]
    push_cast
    ring
  have hs : τ * (∑ ν ∈ s, 2 * (τ - t ν)⁻¹) = 2 * τ * ∑ ν ∈ s, (τ - t ν)⁻¹ := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ν _ => by ring
  rw [hsplit, hprod, logDeriv_pow, mul_sub, hs]
  field_simp
  ring

/-- Paper `eq:beta-shift` — the endpoint shift
`β_{k,±} = k + τf'''(τ)/(3f''(τ)) - 2τ ∑_{ν<k} (τ - t_ν)^{-1}`. -/
noncomputable def betaShift {ι : Type*} (k : ℕ) (τ f2 f3 : ℂ) (t : ι → ℂ) (s : Finset ι) : ℂ :=
  (k : ℂ) + τ * f3 / (3 * f2) - 2 * τ * ∑ ν ∈ s, (τ - t ν)⁻¹

/-- **`eq:beta-shift`.**  The proof of `lem:edge-normal-form` computes
`δ'(0) = τg'(τ)/g(τ) - τf'''(τ)/(3f''(τ))`; with the inner-cluster logarithmic derivative
of `innerLogDeriv_eq` this says `-δ'(0) = β_{k,±}`. -/
theorem betaShift_eq_neg_deltaDeriv {ι : Type*} (k : ℕ) (t : ι → ℂ) (s : Finset ι)
    {τ f2 f3 : ℂ} (hτ : τ ≠ 0) (ht : ∀ ν ∈ s, τ - t ν ≠ 0) :
    -(τ * logDeriv (innerG k t s) τ - τ * f3 / (3 * f2)) = betaShift k τ f2 f3 t s := by
  rw [innerLogDeriv_eq k t s hτ ht, betaShift]
  ring

end EdgeResidues

/-! ## Axiom footprint

The guards of `EdreiClass.AxiomCheck` for the declarations of this module. -/

/-- info: 'EdreiClass.EdgeResidues.hasDerivAt_pickDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdgeResidues.hasDerivAt_pickDeriv

/-- info: 'EdreiClass.EdgeResidues.iteratedDeriv_three_symbolF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdgeResidues.iteratedDeriv_three_symbolF

/-- info: 'EdreiClass.EdgeResidues.morse_deriv_one_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdgeResidues.morse_deriv_one_sq

/-- info: 'EdreiClass.EdgeResidues.morse_deriv_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdgeResidues.morse_deriv_two

/-- info: 'EdreiClass.EdgeResidues.edgeCubic_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdgeResidues.edgeCubic_eq

/-- info: 'EdreiClass.EdgeResidues.innerLogDeriv_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdgeResidues.innerLogDeriv_eq

/-- info: 'EdreiClass.EdgeResidues.betaShift_eq_neg_deltaDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdgeResidues.betaShift_eq_neg_deltaDeriv

end EdreiClass
