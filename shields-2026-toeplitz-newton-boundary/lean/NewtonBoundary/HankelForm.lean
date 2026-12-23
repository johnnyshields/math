/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.AndreiefRep
import NewtonBoundary.Profile

/-!
# `eq:appNF-Jk-Hankel`: the profile as a Hankel determinant

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, appendix A (`app:Newton-proof`), the
first line of the proof of `lem:appNF-effective-rank`:

  `𝒥_k = \det[ϖ_{s+t-2}]_{s,t=1}^k`,  `ϖ_s = L(z^s)`,
  `L(q) = (2πi)^{-1}∮_Γ q(z)e^zH(z)/P(z)\,dz`.

`Hankel` recorded this passage as checked numerically rather than proved.  It is proved here,
and it needs no second Andréief argument: `AndreiefRep.appNF_andreief` already carries the
identity, and at the weight `n = -k` its `t_a^{-n-k}` collapses to `1`, so the `k`-fold integral
it produces **is** `eq:appNF-Jk`.  What it produces on the other side is the *staircase*
determinant `\det[c_{-k-i+j}]`, which is Toeplitz; reversing the columns turns `-k-i+j` into
`i+j`, and the reversal contributes `σ_k = (-1)^{k(k-1)/2}` — the same sign
`eq:appNF-Andreief` already carries, so the two cancel and the identity has no constant at all.

The statement is proved for an arbitrary weight `F` on the circle, `gram_eq_hankel_det`, since
the scaling orbit of `eq:appNF-scaled-sum` needs it at `F(z) = e^{cz}H(z)/P(z)` as well as at
the paper's `e^zH(z)/P(z)`.

Sorry-free.
-/

open Complex Finset Polynomial

open scoped Real Matrix

namespace NewtonBoundary

/-- The moments `ϖ_s = (2πi)^{-1}∮_Γ z^sF(z)\,dz` of a weight `F` on the circle `|z| = ρ`. -/
noncomputable def weightMoment (F : ℂ → ℂ) (ρ : ℝ) (s : ℕ) : ℂ :=
  (2 * (Real.pi : ℂ) * I)⁻¹ * ∮ z in C((0 : ℂ), ρ), F z * z ^ s

/-- **Andréief in Gram form.**  The `k`-fold integral of `Δ(z)^2∏_aF(z_a)`, normalized as
`eq:appNF-Jk` normalizes it, is the `k × k` Hankel determinant of the moments of `F`. -/
theorem gram_eq_hankel_det {F : ℂ → ℂ} {k : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (hF : ContinuousOn F (Metric.sphere (0 : ℂ) ρ)) :
    (Nat.factorial k : ℂ)⁻¹ * ((2 * (Real.pi : ℂ) * I) ^ k)⁻¹ *
        circleIntegralPow k ρ (fun z => vandermondeProd z ^ 2 * ∏ a, F (z a))
      = (Matrix.of fun i j : Fin k => weightMoment F ρ ((i : ℕ) + (j : ℕ))).det := by
  classical
  set cc : ℤ → ℂ := fun m =>
    (2 * (Real.pi : ℂ) * I)⁻¹ * ∮ t in C((0 : ℂ), ρ), F t * t ^ (-m - 1) with hccdef
  have hc : ∀ m : ℤ,
      cc m = (2 * (Real.pi : ℂ) * I)⁻¹ * ∮ t in C((0 : ℂ), ρ), F t * t ^ (-m - 1) := fun _ => rfl
  have hand := appNF_andreief (k := k) (ρ := ρ) (F := F) (-(k : ℤ)) hρ hF hc
  have hint : circleIntegralPow k ρ
      (fun t => vandermondeProd t ^ 2 * ∏ a, F (t a) * t a ^ (-(-(k : ℤ)) - (k : ℤ)))
      = circleIntegralPow k ρ (fun z => vandermondeProd z ^ 2 * ∏ a, F (z a)) := by
    congr 1
    funext t
    have hz : ∀ a : Fin k, t a ^ (-(-(k : ℤ)) - (k : ℤ)) = 1 := by
      intro a
      rw [neg_neg, sub_self, zpow_zero]
    simp only [hz, mul_one]
  have hfacne : ((Nat.factorial k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2pi : (2 * (Real.pi : ℂ) * I) ^ k ≠ 0 := pow_ne_zero _ two_pi_I_ne_zero
  have hDnk : Dnk cc (-(k : ℤ)) k
      = sigmaSign k * ((Nat.factorial k : ℂ)⁻¹ * ((2 * (Real.pi : ℂ) * I) ^ k)⁻¹ *
          circleIntegralPow k ρ (fun z => vandermondeProd z ^ 2 * ∏ a, F (z a))) := by
    rw [hand, hint]
    field_simp
  have hpm : ∀ s : ℕ, weightMoment F ρ s = cc (-(s : ℤ) - 1) := by
    intro s
    rw [weightMoment, hc]
    congr 1
    refine circleIntegral.integral_congr hρ.le fun z _ => ?_
    congr 1
    rw [show -(-(s : ℤ) - 1) - 1 = (s : ℤ) from by ring, zpow_natCast]
  have hHank : (Matrix.of fun i j : Fin k => weightMoment F ρ ((i : ℕ) + (j : ℕ)))
      = (Matrix.of fun i j : Fin k => cc (-(k : ℤ) - (i : ℕ) + (j : ℕ))).submatrix id
          (Fin.revPerm : Equiv.Perm (Fin k)) := by
    ext i j
    rw [Matrix.submatrix_apply, Matrix.of_apply, Matrix.of_apply, id_eq, hpm]
    congr 1
    have hjk : (j : ℕ) < k := j.isLt
    have hrev : ((Fin.revPerm j : Fin k) : ℕ) = k - 1 - (j : ℕ) := by
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega
    rw [hrev]
    omega
  have hsign : ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin k)) : ℤ) : ℂ) = sigmaSign k := by
    rw [Shields.sign_finRevPerm, sigmaSign]
    push_cast
    ring
  have hsq : sigmaSign k * sigmaSign k = 1 := by
    rw [sigmaSign, ← pow_add]
    exact Even.neg_one_pow ⟨k * (k - 1) / 2, rfl⟩
  rw [hHank, Matrix.det_permute', hsign,
    show (Matrix.of fun i j : Fin k => cc (-(k : ℤ) - (i : ℕ) + (j : ℕ))).det
      = Dnk cc (-(k : ℤ)) k from rfl, hDnk, ← mul_assoc, hsq, one_mul]

/-- The moments of `eq:appNF-Jk-Hankel` itself: the weight is `e^zH(z)/P(z)`. -/
noncomputable def profileMoment (H P : ℂ[X]) (ρ : ℝ) (s : ℕ) : ℂ :=
  weightMoment (fun z => Complex.exp z * (H.eval z / P.eval z)) ρ s

/-- The weight of `eq:appNF-Jk` is continuous on the circle as soon as `P` has no root there. -/
theorem continuousOn_expWeight {H P : ℂ[X]} {ρ : ℝ} (hP : RootsInside P ρ) (c : ℂ) :
    ContinuousOn (fun z => Complex.exp (c * z) * (H.eval z / P.eval z))
      (Metric.sphere (0 : ℂ) ρ) := by
  refine ContinuousOn.mul
    ((Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn) ?_
  refine ContinuousOn.div (Polynomial.continuous H).continuousOn
    (Polynomial.continuous P).continuousOn fun z hz => ?_
  refine eval_ne_zero_of_rootsInside hP ?_
  rw [Metric.mem_sphere, dist_zero_right] at hz
  exact hz

/-- **`eq:appNF-Jk-Hankel`.**  The rank-`k` profile is the `k × k` Hankel determinant of the
moments of `e^zH/P`. -/
theorem Jk_eq_hankel_det {H P : ℂ[X]} {k : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (hP : RootsInside P ρ) :
    Jk H P k ρ = (Matrix.of fun i j : Fin k => profileMoment H P ρ ((i : ℕ) + (j : ℕ))).det := by
  have hF := continuousOn_expWeight (H := H) (P := P) hP 1
  simp only [one_mul] at hF
  simp only [profileMoment]
  rw [← gram_eq_hankel_det hρ hF, Jk]
  congr 2
  funext z
  simp only [profileIntegrand]
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
  ring

end NewtonBoundary
