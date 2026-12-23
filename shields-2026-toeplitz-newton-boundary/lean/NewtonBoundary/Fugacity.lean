import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Common

/-!
# The boundary fugacity map and its linearization

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, §3 «Finite Newton-face
classification of local profiles» (`sec:profiles`), `rem:fugacity-transport`
(`eq:boundary-fugacity-map`, `eq:boundary-fugacity-linearization`).

The remark transports a local law stated in the spectral parameter `p ∈ (0,1]` to the
fugacity variable

    v = -(1 - p)/p,

whose inverse is `p = (1 - v)⁻¹`, and records that the transport is linear to first
order with derivative `p_•^2`.

The paper writes the linearization with an `O((v - v_•)^2)` remainder.  The remainder is
in fact exact:

    p - p_• - p_•^2 (v - v_•) = p_•^2 p (v - v_•)^2,

so `fugacity_linearization_exact` below is an identity, and the paper's estimate is the
bound `fugacity_linearization_bound` read off from it on a set where `p` is bounded.
Stating the exact form costs nothing and removes the implicit constant.

The map is singular at `p_• = 0`, which is why the remark declines to transport the lower
hard-edge limits; `fugacity_singular_at_zero` records that the forward map has no value
there.

Sorry-free.
-/

namespace NewtonBoundary

/-- The boundary fugacity map `v = -(1-p)/p` of `eq:boundary-fugacity-map`. -/
noncomputable def fugacity (p : ℝ) : ℝ := -(1 - p) / p

/-- The inverse map `p = (1 - v)⁻¹` named in `rem:fugacity-transport`. -/
noncomputable def spectral (v : ℝ) : ℝ := (1 - v)⁻¹

/-- `eq:boundary-fugacity-map` is inverted by `spectral`: for `p ≠ 0`, `p = (1 - v)⁻¹`. -/
theorem spectral_fugacity {p : ℝ} (hp : p ≠ 0) : spectral (fugacity p) = p := by
  unfold spectral fugacity
  field_simp
  ring

/-- The other composite: for `v ≠ 1` the fugacity of `(1 - v)⁻¹` is `v`. -/
theorem fugacity_spectral {v : ℝ} (hv : v ≠ 1) : fugacity (spectral v) = v := by
  have h : 1 - v ≠ 0 := sub_ne_zero.mpr (Ne.symm hv)
  unfold spectral fugacity
  field_simp
  ring

/-- `spectral` never vanishes, so the composite above is always legitimate. -/
theorem spectral_ne_zero {v : ℝ} (hv : v ≠ 1) : spectral v ≠ 0 := by
  have h : 1 - v ≠ 0 := sub_ne_zero.mpr (Ne.symm hv)
  simpa [spectral] using inv_ne_zero h

/-- The difference quotient of the inverse map, in closed form: the increment of `p`
factors through the two endpoint values.  This is the identity behind
`eq:boundary-fugacity-linearization`. -/
theorem spectral_sub_spectral {v v₀ : ℝ} (hv : v ≠ 1) (hv₀ : v₀ ≠ 1) :
    spectral v - spectral v₀ = (v - v₀) * spectral v * spectral v₀ := by
  have h : 1 - v ≠ 0 := sub_ne_zero.mpr (Ne.symm hv)
  have h₀ : 1 - v₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hv₀)
  unfold spectral
  field_simp
  ring

/-- **`eq:boundary-fugacity-linearization`, with an exact remainder.**  Writing
`p = spectral v` and `p_• = spectral v_•`,

    p - p_• = p_•^2 (v - v_•) + p_•^2 p (v - v_•)^2 .

The paper states the second term as `O((v - v_•)^2)`; here it is identified, so no
implicit constant is involved. -/
theorem fugacity_linearization_exact {v v₀ : ℝ} (hv : v ≠ 1) (hv₀ : v₀ ≠ 1) :
    spectral v - spectral v₀
      = spectral v₀ ^ 2 * (v - v₀) + spectral v₀ ^ 2 * spectral v * (v - v₀) ^ 2 := by
  have h : 1 - v ≠ 0 := sub_ne_zero.mpr (Ne.symm hv)
  have h₀ : 1 - v₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hv₀)
  unfold spectral
  field_simp
  ring

/-- The paper's `O((v - v_•)^2)` form, with the constant made explicit: on a set where
`|spectral v| ≤ M` the remainder in `eq:boundary-fugacity-linearization` is at most
`p_•^2 M (v - v_•)^2`. -/
theorem fugacity_linearization_bound {v v₀ M : ℝ} (hv : v ≠ 1) (hv₀ : v₀ ≠ 1)
    (hM : |spectral v| ≤ M) :
    |spectral v - spectral v₀ - spectral v₀ ^ 2 * (v - v₀)|
      ≤ spectral v₀ ^ 2 * M * (v - v₀) ^ 2 := by
  have hid : spectral v - spectral v₀ - spectral v₀ ^ 2 * (v - v₀)
      = spectral v₀ ^ 2 * spectral v * (v - v₀) ^ 2 := by
    rw [fugacity_linearization_exact hv hv₀]; ring
  rw [hid, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (spectral v₀)),
    abs_of_nonneg (sq_nonneg (v - v₀))]
  have hnn : (0:ℝ) ≤ spectral v₀ ^ 2 := sq_nonneg _
  have hsq : (0:ℝ) ≤ (v - v₀) ^ 2 := sq_nonneg _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM hnn) hsq

/-- **The transported scaling of `rem:fugacity-transport`.**  The remark asserts that a
spectral scaling `p = p_• + a λ` is equivalent to `v = v_• + a λ / p_•^2 + o(a)`.  Here the
fugacity increment `a λ / p_•^2` is fed in and the resulting spectral increment comes out
as `a λ` plus an explicit quadratic term, so the equivalence holds with the correction
identified rather than estimated. -/
theorem fugacity_scaling_increment {v₀ : ℝ} (hv₀ : v₀ ≠ 1) {a lam : ℝ}
    (hv : v₀ + a * lam / spectral v₀ ^ 2 ≠ 1) :
    spectral (v₀ + a * lam / spectral v₀ ^ 2) - spectral v₀
      = a * lam
        + spectral (v₀ + a * lam / spectral v₀ ^ 2) * (a * lam) ^ 2 / spectral v₀ ^ 2 := by
  have hs₀ : spectral v₀ ≠ 0 := spectral_ne_zero hv₀
  have hs₀sq : spectral v₀ ^ 2 ≠ 0 := pow_ne_zero 2 hs₀
  have hδ : v₀ + a * lam / spectral v₀ ^ 2 - v₀ = a * lam / spectral v₀ ^ 2 := by ring
  rw [fugacity_linearization_exact hv hv₀, hδ]
  field_simp

/-- The map `eq:boundary-fugacity-map` is singular at `p_• = 0`: the forward map is
undefined there, which is the reason `rem:fugacity-transport` declines to transport the
lower hard-edge limits. -/
theorem fugacity_singular_at_zero : ¬ ∃ L : ℝ, ∀ p : ℝ, 0 < p → p < 1 → |fugacity p| ≤ L := by
  rintro ⟨L, hL⟩
  obtain ⟨n, hn⟩ := exists_nat_gt L
  have hn0 : (0:ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hd : (0:ℝ) < (n : ℝ) + 2 := by linarith
  have hp : (0:ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  have hp1 : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one hd]; linarith
  have hval : fugacity (1 / ((n : ℝ) + 2)) = -((n : ℝ) + 1) := by
    unfold fugacity
    field_simp
    ring
  have hb := hL _ hp hp1
  rw [hval, abs_neg, abs_of_nonneg (by linarith : (0:ℝ) ≤ (n : ℝ) + 1)] at hb
  linarith

end NewtonBoundary
