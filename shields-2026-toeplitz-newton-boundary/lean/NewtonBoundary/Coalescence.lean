import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The two-factor coalescence profile and its zero lattice

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, §3
«Finite Newton-face classification of local profiles» (`sec:profiles`) — Theorem
`thm:coalescence` at `m = 2` and its Corollary `cor:two-factor-crossover`
(`eq:two-factor-profile`, `eq:two-factor-roots`).

The paper's profile is

    Φ_σ(u) = (σ / sinh σ) · sinh √(σ² − u) / √(σ² − u),

and the corollary asserts its positive zeros are *exactly* `u_j(σ) = σ² + π²j²`, `j ≥ 1`,
with `j = 0` excluded because the quotient has a removable singularity of value `1` at
`u = σ²`, so `Φ_σ(σ²) = σ / sinh σ ≠ 0`.

On the band `σ² ≤ u` the radicand is `≤ 0`, and `sinh(ix)/(ix) = sin x / x`, so the
profile is real and equals `(σ / sinh σ) · sinc √(u − σ²)`.  That is the form used here,
which keeps everything in `ℝ` and turns the zero set into a statement about `Real.sin`.

The theorem's last clause is a *for every σ* statement: the recentering `u ↦ u − σ²`
sends the zeros to `π²j²` for **every** separation σ, not only in a large-separation
limit.  `twoFactor_recentre` is that clause, and its right-hand side is visibly free of
`σ`.

Sorry-free.
-/

namespace NewtonBoundary

open Real

/-! ### `sinc` comes from Mathlib

`Real.sinc` is `Mathlib/Analysis/SpecialFunctions/Trigonometric/Sinc.lean`, with
this paper's convention (`sinc 0 = 1`) and with `sinc_zero`, `sinc_of_ne_zero`,
`sinc_neg` and `continuous_sinc` already proved.  This module previously carried
a private copy of the definition and two of those lemmas; they are gone, and the
`open Real` above makes every use below resolve to Mathlib's.  Only the one form
Mathlib does not have is kept. -/

/-- `sinc` vanishes exactly at the nonzero zeros of `sin`.  Mathlib has no `iff`
in this form. -/
theorem sinc_eq_zero_iff {x : ℝ} : sinc x = 0 ↔ x ≠ 0 ∧ Real.sin x = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  · simp [Real.sinc_of_ne_zero hx, hx, div_eq_zero_iff]

/-- The `m = 2` two-factor coalescence profile of `eq:two-factor-profile`, on the band
`σ² ≤ u`, written in the real uniformizer `θ = √(u − σ²)`. -/
noncomputable def twoFactorProfile (σ u : ℝ) : ℝ :=
  (σ / Real.sinh σ) * sinc (Real.sqrt (u - σ ^ 2))

/-- At the removable singularity `u = σ²` the profile equals `σ / sinh σ`, nonzero for
`σ > 0`.  This is why the index `j = 0` is excluded from `eq:two-factor-roots`. -/
theorem twoFactorProfile_at_center {σ : ℝ} (hσ : 0 < σ) :
    twoFactorProfile σ (σ ^ 2) = σ / Real.sinh σ ∧ twoFactorProfile σ (σ ^ 2) ≠ 0 := by
  have h : twoFactorProfile σ (σ ^ 2) = σ / Real.sinh σ := by simp [twoFactorProfile]
  exact ⟨h, h ▸ div_ne_zero (ne_of_gt hσ) (Real.sinh_ne_zero.mpr (ne_of_gt hσ))⟩

/-- `eq:two-factor-roots`: for `σ > 0` and `σ² ≤ u`, the profile vanishes exactly at
`u = σ² + π² j²` with `j ≥ 1`. -/
theorem twoFactor_zero_iff {σ u : ℝ} (hσ : 0 < σ) (hu : σ ^ 2 ≤ u) :
    twoFactorProfile σ u = 0 ↔ ∃ j : ℕ, 1 ≤ j ∧ u = σ ^ 2 + π ^ 2 * (j : ℝ) ^ 2 := by
  have hs : Real.sinh σ ≠ 0 := Real.sinh_ne_zero.mpr (ne_of_gt hσ)
  have hpre : σ / Real.sinh σ ≠ 0 := div_ne_zero (ne_of_gt hσ) hs
  have hnn : (0:ℝ) ≤ u - σ ^ 2 := by linarith
  have hθsq : (Real.sqrt (u - σ ^ 2)) ^ 2 = u - σ ^ 2 := Real.sq_sqrt hnn
  have hθnn : 0 ≤ Real.sqrt (u - σ ^ 2) := Real.sqrt_nonneg _
  constructor
  · intro h
    simp only [twoFactorProfile, mul_eq_zero, hpre, false_or] at h
    obtain ⟨hne, hsin⟩ := sinc_eq_zero_iff.mp h
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin
    have hθpos : 0 < Real.sqrt (u - σ ^ 2) := lt_of_le_of_ne hθnn (Ne.symm hne)
    have hnpos : (0:ℝ) < (n : ℝ) := by
      by_contra hc
      rw [not_lt] at hc
      nlinarith [Real.pi_pos]
    have hn0 : (0:ℤ) < n := by exact_mod_cast hnpos
    refine ⟨n.toNat, by omega, ?_⟩
    have hcast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (le_of_lt hn0)]
    rw [hcast]
    nlinarith [hθsq, hn]
  · rintro ⟨j, hj1, hju⟩
    have hjr : (1:ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hpj : (0:ℝ) < π * (j : ℝ) := by positivity
    have hθ : Real.sqrt (u - σ ^ 2) = π * (j : ℝ) := by
      nlinarith [hθsq, hθnn, hpj]
    simp only [twoFactorProfile, mul_eq_zero]
    refine Or.inr (sinc_eq_zero_iff.mpr ⟨by rw [hθ]; positivity, ?_⟩)
    rw [hθ, mul_comm]
    exact Real.sin_nat_mul_pi j

/-- The last clause of `thm:coalescence`: the recentering `u ↦ u − σ²` sends the zeros
`eq:two-factor-roots` to `π² j²` — the quadratic sinc pattern — for **every** separation
`σ`, not only in a large-separation limit.  The right-hand side does not mention `σ`. -/
theorem twoFactor_recentre (σ : ℝ) (j : ℕ) :
    (σ ^ 2 + π ^ 2 * (j : ℝ) ^ 2) - σ ^ 2 = π ^ 2 * (j : ℝ) ^ 2 := by ring

/-- The recentred zero lattice is the same set for any two separations, which is the
content of "for every separation σ". -/
theorem twoFactor_recentre_indep (σ τ : ℝ) (j : ℕ) :
    (σ ^ 2 + π ^ 2 * (j : ℝ) ^ 2) - σ ^ 2 = (τ ^ 2 + π ^ 2 * (j : ℝ) ^ 2) - τ ^ 2 := by
  ring

end NewtonBoundary
