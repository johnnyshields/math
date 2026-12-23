/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.MLSpectrumProduct
import NewtonBoundary.EntireDivision
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# `Φ_m` is entire, and Hadamard's input made concrete

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, `thm:ML-spectrum`.

`EntireDivision` reduces Hadamard's genus-zero factorization to the constancy of a quotient, but
that reduction cannot even be *stated* for `Φ_m` without knowing `Φ_m` is entire — and the only
route to that in this development ran through the product itself, which is what Hadamard is
supposed to supply.  The circle is cut here: `differentiable_Phi` proves `Φ_m` entire straight
from `eq:Phi-m`, by the Weierstrass `M`-test on the series whose summability
`MittagLefflerZeros.summable_phiSeries` already establishes, with the terms dominated on
`‖λ‖ ≤ R` by those of `e^R`.

`Phi_eq_mul_canonicalProduct_of_quot_const` is then Hadamard for `Φ_m` with its remaining
content isolated: given the zeros — positive, distinct, summable reciprocals, and zeros of
`Φ_m` — the factorization `Φ_m(λ) = Φ_m(0)∏(1-λ/w_j)` holds **exactly when** the entire quotient
is constant.  Nothing else is assumed: exhaustion of the zero set is not needed for this
direction, because the zeros of the product are the `w_j` by
`Shields.canonicalProduct_eq_zero_iff` and those are zeros of `Φ_m` by hypothesis.

So the cited half of `thm:ML-spectrum` is now one sentence about one explicit entire function,
rather than an appeal to a general factorization theorem.

Sorry-free.
-/

open Complex Metric Filter Topology

namespace NewtonBoundary

/-! ### `Φ_m` is entire -/

/-- The terms of `eq:Phi-m` are dominated on a ball by those of `e^R`. -/
theorem norm_phiTerm_le {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (j : ℕ) {lam : ℂ}
    (hlam : lam ∈ closedBall (0 : ℂ) R) :
    ‖(-lam) ^ j / (Nat.factorial (m * j + m - 1) : ℂ)‖ ≤ R ^ j / (Nat.factorial j : ℝ) := by
  have hR : ‖lam‖ ≤ R := by
    rw [mem_closedBall, dist_zero_right] at hlam; exact hlam
  have hj : j ≤ m * j + m - 1 := by
    have h1 : j ≤ m * j := Nat.le_mul_of_pos_left j hm
    omega
  have hfac : (Nat.factorial j : ℝ) ≤ (Nat.factorial (m * j + m - 1) : ℝ) := by
    exact_mod_cast Nat.factorial_le hj
  have hpos : (0 : ℝ) < (Nat.factorial j : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hR0 : (0 : ℝ) ≤ R := le_trans (norm_nonneg lam) hR
  have hn0 : (0 : ℝ) ≤ ‖lam‖ := norm_nonneg lam
  rw [norm_div, norm_pow, norm_neg, Complex.norm_natCast]
  gcongr

/-- **`Φ_m` is entire.**  Straight from `eq:Phi-m`: the partial sums are polynomials, the
`M`-test makes them converge uniformly on every ball, and a locally uniform limit of
holomorphic functions is holomorphic.  Nothing about the zeros or the product is used. -/
theorem differentiable_Phi {m : ℕ} (hm : 1 ≤ m) : Differentiable ℂ (Phi m) := by
  have hball : ∀ R : ℝ, DifferentiableOn ℂ (Phi m) (ball (0 : ℂ) R) := by
    intro R
    have hu : Summable fun j : ℕ => R ^ j / (Nat.factorial j : ℝ) :=
      Real.summable_pow_div_factorial R
    have hunif : TendstoUniformlyOn
        (fun N (lam : ℂ) => ∑ j ∈ Finset.range N,
          (-lam) ^ j / (Nat.factorial (m * j + m - 1) : ℂ))
        (fun lam => ∑' j : ℕ, (-lam) ^ j / (Nat.factorial (m * j + m - 1) : ℂ))
        atTop (closedBall (0 : ℂ) R) :=
      tendstoUniformlyOn_tsum_nat hu fun j lam hlam => norm_phiTerm_le hm j hlam
    have hloc : TendstoLocallyUniformlyOn
        (fun N (lam : ℂ) => ∑ j ∈ Finset.range N,
          (-lam) ^ j / (Nat.factorial (m * j + m - 1) : ℂ))
        (fun lam => ∑' j : ℕ, (-lam) ^ j / (Nat.factorial (m * j + m - 1) : ℂ))
        atTop (ball (0 : ℂ) R) :=
      (hunif.mono ball_subset_closedBall).tendstoLocallyUniformlyOn
    have hpoly : ∀ N : ℕ, DifferentiableOn ℂ
        (fun lam : ℂ => ∑ j ∈ Finset.range N,
          (-lam) ^ j / (Nat.factorial (m * j + m - 1) : ℂ)) (ball (0 : ℂ) R) := by
      intro N
      refine DifferentiableOn.fun_sum fun j _ => ?_
      exact (((differentiable_neg.pow j).div_const _).differentiableOn)
    have htsum : DifferentiableOn ℂ
        (fun lam : ℂ => ∑' j : ℕ, (-lam) ^ j / (Nat.factorial (m * j + m - 1) : ℂ))
        (ball (0 : ℂ) R) :=
      hloc.differentiableOn (.of_forall hpoly) isOpen_ball
    have hmul : DifferentiableOn ℂ
        (fun lam : ℂ => (Nat.factorial (m - 1) : ℂ) *
          ∑' j : ℕ, (-lam) ^ j / (Nat.factorial (m * j + m - 1) : ℂ)) (ball (0 : ℂ) R) :=
      htsum.const_mul _
    have hPhi : Phi m = fun lam : ℂ => (Nat.factorial (m - 1) : ℂ) *
        ∑' j : ℕ, (-lam) ^ j / (Nat.factorial (m * j + m - 1) : ℂ) := rfl
    rw [hPhi]
    exact hmul
  intro z
  have hz : z ∈ ball (0 : ℂ) (‖z‖ + 1) := by
    rw [mem_ball, dist_zero_right]; linarith
  exact (hball (‖z‖ + 1) z hz).differentiableAt (isOpen_ball.mem_nhds hz)

/-! ### Hadamard for `Φ_m`, with its remaining content isolated -/

/-- **`eq:Phi-product` reduced to one sentence.**  With the zeros positive, distinct and of
summable reciprocals, `Φ_m` is `Φ_m(0)` times the canonical product over them **exactly when**
the entire quotient of the two is constant.  Entirety of the quotient is
`EntireDivision.differentiable_entireQuot`, which applies because the product's zeros are simple
and are zeros of `Φ_m`. -/
theorem Phi_eq_mul_canonicalProduct_of_quot_const {m : ℕ} {w : ℕ → ℝ}
    (hpos : ∀ j, 0 < w j)
    (hsum : Summable fun j => ‖((w j : ℝ) : ℂ)‖⁻¹)
    (hzero : ∀ j, Phi m ((w j : ℝ) : ℂ) = 0)
    (hconst : ∀ z, entireQuot (Phi m) (Shields.canonicalProduct fun j => ((w j : ℝ) : ℂ)) z
      = Phi m 0) (z : ℂ) :
    Phi m z = Phi m 0 * Shields.canonicalProduct (fun j => ((w j : ℝ) : ℂ)) z := by
  refine eq_const_mul_of_entireQuot_const (fun v hv => ?_) hconst z
  obtain ⟨j, hj⟩ :=
    (Shields.canonicalProduct_eq_zero_iff
      (fun j => Complex.ofReal_ne_zero.mpr (hpos j).ne') hsum v).mp hv
  rw [← hj]
  exact hzero j

/-- The hypotheses of the reduction are satisfiable in the shape `thm:ML-spectrum` needs: the
quotient's entirety holds outright, so only its constancy is at issue. -/
theorem differentiable_entireQuot_Phi {m : ℕ} (hm : 1 ≤ m) {w : ℕ → ℝ}
    (hpos : ∀ j, 0 < w j) (hmono : StrictMono w)
    (hsum : Summable fun j => ‖((w j : ℝ) : ℂ)‖⁻¹)
    (hzero : ∀ j, Phi m ((w j : ℝ) : ℂ) = 0) :
    Differentiable ℂ
      (entireQuot (Phi m) (Shields.canonicalProduct fun j => ((w j : ℝ) : ℂ))) := by
  have hne : ∀ j, ((w j : ℝ) : ℂ) ≠ 0 := fun j => Complex.ofReal_ne_zero.mpr (hpos j).ne'
  have hinj : Function.Injective fun j => ((w j : ℝ) : ℂ) := fun i j hij =>
    hmono.injective (Complex.ofReal_injective hij)
  refine differentiable_entireQuot (differentiable_Phi hm)
    (Shields.differentiable_canonicalProduct hsum) (fun v hv => ?_) (fun v hv => ?_)
  · obtain ⟨j, hj⟩ := (Shields.canonicalProduct_eq_zero_iff hne hsum v).mp hv
    rw [← hj]; exact hzero j
  · obtain ⟨j, hj⟩ := (Shields.canonicalProduct_eq_zero_iff hne hsum v).mp hv
    rw [← hj]
    exact Shields.deriv_canonicalProduct_ne_zero hne hinj hsum j

end NewtonBoundary
