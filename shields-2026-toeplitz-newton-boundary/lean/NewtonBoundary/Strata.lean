import NewtonBoundary.Residue
import NewtonBoundary.RepeatedFactor
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# The canonical strata

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, §3 «Finite Newton-face classification
of local profiles» (`sec:profiles`), `cor:Newton-strata`, together with the closing display of
appendix A's «Canonical faces and exact scope».

The corollary lists the familiar boundary functions as the rank-one profiles of exposed Newton
faces:

    P_λ(z) = z² + κλ              ⟹  sinc √(κλ)
    P_λ(z) = z^m + κλ             ⟹  E_{m,m}(-κλ)
    P_{s,u}(z) = ∏_ν (z - s_ν) + u ⟹  ℰ_s(u)

This module is an assembly: each row is read off a result proved elsewhere, and the point of
collecting them is that the correspondence the corollary asserts becomes checkable rather than
narrative.

* `strata_quadratic` is the first row.  It specializes `Residue`'s evaluation of
  `∮ e^z/(z² - w²)` at `w = i√(κλ)`, where `z² - w² = z² + κλ`, so the profile is
  `sinh(i√(κλ))/(i√(κλ)) = sinc √(κλ)`.  Carrying `w` as a free variable with `w² = -κλ` rather
  than a complex square root is what keeps the branch cut out of the statement.
* `strata_transverse` is the second row.  `RepeatedFactor.faceProfile_one` evaluates the
  rank-one residue sum of `z^m + c` to `∑_q (-c)^q/(mq+m-1)!`, and for integer `m ≥ 1` that
  series **is** `E_{m,m}(-c)`, since `Γ(mq+m) = (mq+m-1)!`.  `mlSeries_eq_mittagLeffler` records
  that identification, so the row is an equality of the profile with the Mittag-Leffler
  function rather than a resemblance.
* The third row is `def:coalescence-profile` itself: `ℰ_s` is *defined* as that contour
  integral, so the row asserts nothing beyond the definition.  `Residue.Ecal2_eq_sinh_div` is
  its `m = 2` evaluation, and `strata_coalescence_two` states the resulting agreement of rows
  one and three at `s = 0`, which is the corollary's "the three displayed rows are named
  instances" read at the one place two of them meet.

**Scope.**  The corollary's closing sentence — that no principal local profile outside the
exposed-face family occurs within the regime of `thm:Newton-face` — is *not* formalized: it is
the completeness statement `prop:app-Newton-completeness`, which needs the Newton-polyhedron
geometry Mathlib does not carry.  Nothing here asserts exhaustiveness.

Sorry-free.
-/

open scoped Real Nat
open Complex

namespace NewtonBoundary

/-- **`cor:Newton-strata`, first row.**  The rank-one profile of the quadratic transverse face
`P_λ(z) = z² + κλ` with numerator face `1` is `sinc √(κλ)`.

The contour must enclose both roots `±i√(κλ)`, which is the hypothesis `√(κλ) < R`. -/
theorem strata_quadratic {kl : ℝ} (hk : 0 < kl) {R : ℝ} (hR : Real.sqrt kl < R) :
    (2 * π * I : ℂ)⁻¹ * (∮ z in C(0, R), Complex.exp z / (z ^ 2 + (kl : ℂ)))
      = (Real.sinc (Real.sqrt kl) : ℂ) := by
  have ht : 0 < Real.sqrt kl := Real.sqrt_pos.mpr hk
  set t : ℝ := Real.sqrt kl with htdef
  set w : ℂ := (t : ℂ) * I with hwdef
  have hw : w ≠ 0 := by
    simp only [hwdef]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt ht)) Complex.I_ne_zero
  have hnorm : ‖w‖ = t := by
    simp [hwdef, abs_of_pos ht]
  have hw2 : w ^ 2 = -(kl : ℂ) := by
    have : (t : ℂ) ^ 2 = (kl : ℂ) := by
      rw [← Complex.ofReal_pow, htdef, Real.sq_sqrt (le_of_lt hk)]
    simp only [hwdef, mul_pow, Complex.I_sq, this]
    ring
  have hrw : ∀ z : ℂ, z ^ 2 - w ^ 2 = z ^ 2 + (kl : ℂ) := by
    intro z; rw [hw2]; ring
  have hint := two_pi_I_inv_circleIntegral_exp_div_sq_sub_sq hw (by rw [hnorm]; exact hR)
  simp only [hrw] at hint
  rw [hint, hwdef, Complex.sinh_mul_I]
  rw [Real.sinc_of_ne_zero (ne_of_gt ht)]
  push_cast
  rw [mul_comm ((t : ℂ)) I, ← Complex.ofReal_sin]
  field_simp

/-- The series of `RepeatedFactor.mlSeries` **is** the Mittag-Leffler function `E_{m,m}(-c)`:
for integer `m ≥ 1`, `Γ(mq+m) = (mq+m-1)!`, so the two coefficient sequences agree termwise.
This is what makes the second row of `cor:Newton-strata` an identity rather than a
resemblance. -/
theorem mlSeries_eq_mittagLeffler {m : ℕ} (hm : m ≠ 0) (c : ℂ) :
    mlSeries m c = ∑' q : ℕ, (-c) ^ q / Complex.Gamma ((m * q + m : ℕ) : ℂ) := by
  refine tsum_congr fun q => ?_
  have hΓ : Complex.Gamma ((m * q + m : ℕ) : ℂ) = ((m * q + m - 1)! : ℂ) := by
    obtain ⟨n, hn⟩ : ∃ n : ℕ, m * q + m = n + 1 :=
      ⟨m * q + m - 1, by have := Nat.pos_of_ne_zero hm; omega⟩
    rw [hn]
    push_cast
    rw [Complex.Gamma_nat_eq_factorial]
  rw [hΓ]

/-- **`cor:Newton-strata`, second row.**  The rank-one profile of the transverse face
`P_λ(z) = z^m + c` with numerator face `1` is `E_{m,m}(-c)`.  Normalizing at the origin turns
it into `Γ(m)E_{m,m}(-c) = Φ_m(c)`, which is `RepeatedFactor.faceProfile_one_div`. -/
theorem strata_transverse {m : ℕ} {c : ℂ} {ζ : Fin m → ℂ} (hζ : IsFaceRoots m c ζ)
    (hm : m ≠ 0) (hc : c ≠ 0) :
    faceProfile ζ 1 = ∑' q : ℕ, (-c) ^ q / Complex.Gamma ((m * q + m : ℕ) : ℂ) := by
  rw [faceProfile_one hζ hm hc, mlSeries_eq_mittagLeffler hm]

/-- **`cor:Newton-strata`, rows one and three agree at the centered configuration.**  The
coalescence profile `ℰ_s` of `eq:Es` at `m = 2` and `s = (-σ, σ)` is the quadratic row's
`sinh`-quotient, and at `σ = 0` the two configurations coincide, so the third row degenerates
to the first.  This is the one place two of the corollary's three rows meet. -/
theorem strata_coalescence_two {u : ℝ} (hu : 0 < u) {R : ℝ} (hR : Real.sqrt u < R) :
    Ecal2 0 (u : ℂ) R = (Real.sinc (Real.sqrt u) : ℂ) := by
  have h : Ecal2 0 (u : ℂ) R
      = (2 * π * I : ℂ)⁻¹ * (∮ z in C(0, R), Complex.exp z / (z ^ 2 + (u : ℂ))) := by
    rw [Ecal2]
    congr 1
    refine circleIntegral.integral_congr (le_of_lt (lt_of_le_of_lt (Real.sqrt_nonneg u) hR))
      fun z _ => ?_
    congr 1
    ring
  rw [h, strata_quadratic hu hR]

end NewtonBoundary
