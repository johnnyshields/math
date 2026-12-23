/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.Profile
import Shields.Analysis.Complex.WeierstrassPreparation

/-!
# `𝒥_k` is holomorphic in the face parameter, for a general family

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, appendix A (`app:Newton-proof`), the
holomorphy clause of `lem:appNF-collision`:

> The function `𝒥_k` is holomorphic on `\C^d` and independent of the admissible contour.

`Profile.differentiableAt_Jk_level` proves this for the shape the paper's own faces have,
`P_λ = P₀ - λ`, where the parameter enters as a *level* and
`Shields.hasDerivAt_circleIntegral_inv_sub` differentiates the resolvent by an algebraic
identity.  That is not the general statement: on a face with several coefficients the parameter
enters every coefficient of both `H_λ` and `P_λ`, and no resolvent is available.

Here it is proved for an arbitrary family `(H_l, P_l)` of polynomials whose coefficients vary
holomorphically — `differentiableOn_Jk_family`.  Two ingredients: the separation of the `k`-fold
integral into a finite sum of products of one-variable integrals, which holds at a collision as
well as at distinct roots, and `Shields.differentiableOn_circleIntegral_param`, holomorphy of a
contour integral in a parameter, which is proved by Morera on the parameter rather than by
differentiating under the integral sign.

Holomorphy on `\C^d` is then holomorphy along every holomorphic slice `\C → \C^d`, which is the
form `cor:appNF-zero-transfer` consumes — it quantifies over holomorphic maps
`s ↦ \boldsymbol λ(s)` from a plane domain.  Mathlib carries no several-variable holomorphy at
the pinned revision, so the slice statement is the sharpest available and it is the one used.

The continuity hypothesis `hratio` is the analogue of the `hlogc` that
`Shields.exists_differentiableOn_analytic_preparation` carries: joint continuity of the
integrand along the contour.  `differentiableOn_Jk_family_of_ne_zero` discharges it from
non-vanishing of the denominator on the contour.

Sorry-free.
-/

open Complex Metric Finset

open scoped Real

namespace NewtonBoundary

/-- **`lem:appNF-collision`, holomorphy in the face parameter, for a general family.**  If the
coefficients of `H_l` and `P_l` are holomorphic in `l` on an open set and every root of `P_l`
lies inside the contour there, then `𝒥_k` is holomorphic in `l`. -/
theorem differentiableOn_Jk_family {U : Set ℂ} (hU : IsOpen U) {H P : ℂ → Polynomial ℂ} {k : ℕ}
    {ρ : ℝ} (hρ : 0 < ρ) (hroot : ∀ l ∈ U, RootsInside (P l) ρ)
    (hratio : Continuous fun p : ℂ × ℝ =>
      (H p.1).eval (circleMap 0 ρ p.2) / (P p.1).eval (circleMap 0 ρ p.2))
    (hholH : ∀ θ : ℝ, DifferentiableOn ℂ (fun l => (H l).eval (circleMap 0 ρ θ)) U)
    (hholP : ∀ θ : ℝ, DifferentiableOn ℂ (fun l => (P l).eval (circleMap 0 ρ θ)) U) :
    DifferentiableOn ℂ (fun l => Jk (H l) (P l) k ρ) U := by
  classical
  have hnorm : ∀ θ : ℝ, ‖circleMap (0 : ℂ) ρ θ‖ = ρ := by
    intro θ
    have hm := circleMap_mem_sphere (0 : ℂ) hρ.le θ
    rwa [Metric.mem_sphere, dist_zero_right] at hm
  have hPne : ∀ θ : ℝ, ∀ l ∈ U, (P l).eval (circleMap 0 ρ θ) ≠ 0 := fun θ l hl =>
    eval_ne_zero_of_rootsInside (hroot l hl) (hnorm θ)
  -- one separated factor
  have hfactor : ∀ m : ℕ, DifferentiableOn ℂ
      (fun l => ∮ z in C((0 : ℂ), ρ), z ^ m *
        (Complex.exp z * (H l).eval z / (P l).eval z)) U := by
    intro m
    refine Shields.differentiableOn_circleIntegral_param hU
      (fun l z => z ^ m * (Complex.exp z * (H l).eval z / (P l).eval z)) ?_ ?_
    · have hg : Continuous fun p : ℂ × ℝ =>
          (circleMap (0 : ℂ) ρ p.2) ^ m * Complex.exp (circleMap (0 : ℂ) ρ p.2) :=
        (((continuous_circleMap 0 ρ).comp continuous_snd).pow m).mul
          (Complex.continuous_exp.comp ((continuous_circleMap 0 ρ).comp continuous_snd))
      refine (hg.mul hratio).congr fun p => ?_
      simp only [Pi.mul_apply]
      ring
    · intro θ
      have hdiv : DifferentiableOn ℂ (fun l : ℂ =>
          (H l).eval (circleMap (0 : ℂ) ρ θ) / (P l).eval (circleMap (0 : ℂ) ρ θ)) U :=
        (hholH θ).div (hholP θ) fun l hl => hPne θ l hl
      have hmul : DifferentiableOn ℂ (fun l : ℂ =>
          ((circleMap (0 : ℂ) ρ θ) ^ m * Complex.exp (circleMap (0 : ℂ) ρ θ)) *
            ((H l).eval (circleMap (0 : ℂ) ρ θ) / (P l).eval (circleMap (0 : ℂ) ρ θ))) U :=
        (differentiableOn_const _).mul hdiv
      refine hmul.congr fun l hl => ?_
      ring
  -- the separated form of `𝒥_k`
  have hsep : Set.EqOn (fun l => Jk (H l) (P l) k ρ)
      (fun l => (Nat.factorial k : ℂ)⁻¹ * ((2 * π * I : ℂ) ^ k)⁻¹ *
        ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
          ((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ) *
            ∏ a, ∮ z in C((0 : ℂ), ρ), z ^ ((p.1 a : ℕ) + (p.2 a : ℕ)) *
              (Complex.exp z * (H l).eval z / (P l).eval z)) U := by
    intro l hl
    simp only [Jk]
    rw [circleIntegralPow_profileIntegrand_eq hρ (hroot l hl)]
  refine DifferentiableOn.congr ?_ hsep
  refine DifferentiableOn.const_mul ?_ _
  refine DifferentiableOn.fun_sum fun p _ => ?_
  refine DifferentiableOn.const_mul ?_ _
  exact DifferentiableOn.fun_finsetProd fun a _ => hfactor _

/-- The continuity hypothesis discharged: if the denominator has no root on the contour at
**any** parameter — not only inside the open set — the integrand is jointly continuous. -/
theorem differentiableOn_Jk_family_of_ne_zero {U : Set ℂ} (hU : IsOpen U)
    {H P : ℂ → Polynomial ℂ} {k : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (hroot : ∀ l ∈ U, RootsInside (P l) ρ)
    (hcontH : Continuous fun p : ℂ × ℝ => (H p.1).eval (circleMap 0 ρ p.2))
    (hcontP : Continuous fun p : ℂ × ℝ => (P p.1).eval (circleMap 0 ρ p.2))
    (hne : ∀ (l : ℂ) (θ : ℝ), (P l).eval (circleMap 0 ρ θ) ≠ 0)
    (hholH : ∀ θ : ℝ, DifferentiableOn ℂ (fun l => (H l).eval (circleMap 0 ρ θ)) U)
    (hholP : ∀ θ : ℝ, DifferentiableOn ℂ (fun l => (P l).eval (circleMap 0 ρ θ)) U) :
    DifferentiableOn ℂ (fun l => Jk (H l) (P l) k ρ) U :=
  differentiableOn_Jk_family hU hρ hroot (hcontH.div hcontP fun p => hne p.1 p.2) hholH hholP

end NewtonBoundary
