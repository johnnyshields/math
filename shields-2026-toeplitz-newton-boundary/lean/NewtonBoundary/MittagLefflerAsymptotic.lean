import NewtonBoundary.MittagLefflerZeros
import NewtonBoundary.RoucheAnalytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Mittag-Leffler zero asymptotic

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, §3 «Finite Newton-face classification of
local profiles» (`sec:profiles`), the zero-transfer step of `thm:ML-spectrum`
(`eq:ML-zero-asymptotic`).

`eq:root-unity-ML` writes `s^{m-1}Φ_m(s^m)m = -Γ(m)S(s)` for the exponential sum
`S(s) = Σ_{ν<m}ω_ν e^{sω_ν}`.  Split `S = T + R` into the dominant conjugate pair
`eq:ML-two-term` and the `m-2` subdominant terms.  What is proved here:

* `norm_mlSub_le`, `norm_mlSub_le_complex` — the remainder bound of `eq:ML-gap`, summed:
  `‖R(s)‖ ≤ (m-2)e^{s\cos(π/m)}e^{-ϰ_m s}` for real `s ≥ 0`, and
  `‖R(s)‖ ≤ (m-2)e^{\Re s\cos(3π/m) + |\Im s|}` for `\Re s ≥ 0`.
* `mlSum_conj`, `mlSum_ofReal_re` — the exponents pair into conjugates under `ν ↦ m-1-ν`, so `S`
  is real-valued on the real line.
* `mlDom_mlZero_add` — `T(s_j + t) = -2(-1)^je^{(s_j+t)\cos(π/m)}\sin(t\sin(π/m))` at the `j`-th
  two-term zero `s_j` of `eq:ML-two-term-zeros`, which exhibits the sign change across `s_j`.
* `mlSub_lt_mlDom` and `mlThreshold_lt` — the comparison `‖R‖ < ‖T‖` at `s_j ± ρ`, with the
  explicit threshold `s > ϰ_m^{-1}\log(π(m-2)/(4ρ\sin(π/m)))`.
* `exists_mlSum_zero`, `exists_Phi_zero` — the real transfer.  `T` changes sign across `s_j` and
  `R` is smaller than `T` at both endpoints, so `S` changes sign and the intermediate value
  theorem puts a zero of `S`, hence of `Φ_m(s^m)`, in `(s_j - ρ, s_j + ρ)`.
* `exists_Phi_zero_radius` and `eventually_exists_Phi_zero_radius` — the same with the shrinking
  radius `mlRadius m j = π(m-2)e^{ϰ_m}/(2\sin(π/m)) · e^{-ϰ_m s_j}`, which is the
  `O_m(e^{-ϰ_m s})` placement of `eq:ML-zero-asymptotic`, and its validity for all large `j`.
* `mlDom_factored`, `norm_mlDom_ge`, `norm_mlSub_lt_norm_mlDom` — the complex form.
  `T(s_j + z) = ω_0e^{(s_j+z)ω_0}(1 - e^{-2i\sin(π/m)z})` is bounded below on `‖z‖ = ρ` by its
  own linear term, giving `‖R‖ < ‖T‖` on that circle above the explicit threshold
  `mlCircleThreshold m ρ = ϰ_m^{-1}\log((m-2)e^{2ρ}/(2ρ\sin(π/m)(1-2ρ\sin(π/m))))`.
* `zeroCount_mlDom_eq_one`, `zeroCount_mlSum_eq_one`, `existsUnique_Phi_zero_disc` — Rouché,
  through `NewtonBoundary.RoucheAnalytic`.  The zeros of `1 - e^{-2i\sin(π/m)z}` form a lattice of
  spacing `π/\sin(π/m)`, so `T` has exactly one zero in a disc of radius below that spacing, and
  it is simple (`deriv_mlDom_ne_zero`); the count survives the perturbation by `R`.
* `exists_Phi_zero_unique` — both halves together: the zero of `Φ_m(z^m)` attached to `s_j` is
  real, positive, within `ρ` of `s_j`, and the only zero of `Φ_m(z^m)` in that disc, hence simple.

Separating the self-contained argument from what is cited: the transfer above — existence by the
intermediate value theorem, uniqueness and simplicity by Rouché — is proved here in full, for each
`j` whose two-term zero `s_j` clears the stated thresholds.  Everything else in `thm:ML-spectrum`
for `m ≥ 3` is the Popov--Sedletskii input.

**Scope.** Four things this does *not* prove.  (i) That every zero of `Φ_m` lies in one of these
discs.  The count is local: `zeroCount_mlSum_eq_one` says one zero sits near each `s_j` clearing
the threshold, not that the discs exhaust the zero set, so global reality and simplicity of the
zeros of `Φ_m` — Popov--Sedletskii Thm 3.1.1 — remain external.  (ii) That the zero attached to
`s_j` is the `j`-th zero of `Φ_m` with no index shift; that offset is part of the cited
enumeration (Popov--Sedletskii Thm 2.2.2) and is not proved here, so `eq:ML-zero-asymptotic` as an
indexed statement about `w_{m,j}` does not follow from this module alone.  (iii) The finitely many
small `j` below the thresholds: every statement here carries `mlThreshold m ρ < s_j - ρ` or
`mlCircleThreshold m ρ < s_j - ρ` as a hypothesis, discharged for all large `j` by
`eventually_exists_Phi_zero_radius` but not for a named `j` without a numeric check.  (iv) The
case `m = 2`, where `ϰ_2 = 0` leaves nothing to discard; `NewtonBoundary.MittagLeffler` settles it
through `Φ_2(λ) = \sinc\sqrt λ`.

Sorry-free.
-/

namespace NewtonBoundary

open Finset

/-- The exponential sum `S(s) = Σ_{ν<m}ω_ν e^{sω_ν}` of `eq:root-unity-ML`. -/
noncomputable def mlSum (m : ℕ) (s : ℂ) : ℂ :=
  ∑ ν ∈ range m, mlRoot m ν * Complex.exp (s * mlRoot m ν)

/-- The dominant conjugate pair `T(s) = ω_0e^{sω_0} + ω_{m-1}e^{sω_{m-1}}` of
`eq:ML-two-term`. -/
noncomputable def mlDom (m : ℕ) (s : ℂ) : ℂ :=
  mlRoot m 0 * Complex.exp (s * mlRoot m 0)
    + mlRoot m (m - 1) * Complex.exp (s * mlRoot m (m - 1))

/-- The subdominant remainder `R(s) = Σ_{ν=1}^{m-2}ω_ν e^{sω_ν}`, the `m-2` terms discarded in
`eq:ML-gap`. -/
noncomputable def mlSub (m : ℕ) (s : ℂ) : ℂ :=
  ∑ ν ∈ Ico 1 (m - 1), mlRoot m ν * Complex.exp (s * mlRoot m ν)

/-- The `j`-th two-term zero `π/\sin(π/m)·(j + 1/2 - 1/m)` of `eq:ML-two-term-zeros`. -/
noncomputable def mlZero (m j : ℕ) : ℝ :=
  Real.pi / Real.sin (Real.pi / m) * (j + 1 / 2 - 1 / m)

/-- The exponential sum on the real line, where it is real-valued (`mlSum_ofReal_re`). -/
noncomputable def mlSumReal (m : ℕ) (s : ℝ) : ℝ := (mlSum m (s : ℂ)).re

section Split

variable {m : ℕ}

/-- `S = T + R`: the `m` exponents split into the dominant pair `ν ∈ {0, m-1}` and the rest. -/
theorem mlSum_split (hm : 2 ≤ m) (s : ℂ) : mlSum m s = mlDom m s + mlSub m s := by
  have hm1 : m - 1 + 1 = m := by omega
  set f : ℕ → ℂ := fun ν => mlRoot m ν * Complex.exp (s * mlRoot m ν) with hf
  have h1 : ∑ ν ∈ range m, f ν = f 0 + ∑ ν ∈ Ico 1 m, f ν := by
    rw [range_eq_Ico]
    exact Finset.sum_eq_sum_Ico_succ_bot (by omega) f
  have h2 : ∑ ν ∈ Ico 1 m, f ν = (∑ ν ∈ Ico 1 (m - 1), f ν) + f (m - 1) := by
    conv_lhs => rw [← hm1]
    exact Finset.sum_Ico_succ_top (by omega) f
  rw [mlSum, mlDom, mlSub, h1, h2]
  simp only [hf]
  ring

end Split

section Reality

variable {m : ℕ}

/-- The exponents reflect: `(2ν+1)π/m` and `(2(m-1-ν)+1)π/m` sum to `2π`. -/
theorem mlAngle_reflect (hm : 1 ≤ m) {ν : ℕ} (hν : ν < m) :
    mlAngle m (m - 1 - ν) = 2 * Real.pi - mlAngle m ν := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : ((m - 1 - ν : ℕ) : ℝ) = (m : ℝ) - 1 - (ν : ℝ) := by
    have h1 : ν ≤ m - 1 := by omega
    push_cast [Nat.cast_sub h1, Nat.cast_sub hm]
    ring
  simp only [mlAngle, hcast]
  field_simp
  ring

/-- The reflection `ν ↦ m-1-ν` conjugates the exponents: `ω_{m-1-ν} = \overline{ω_ν}`.  This is
`mlRoot_last_eq_conj` for a general index. -/
theorem mlRoot_reflect (hm : 1 ≤ m) {ν : ℕ} (hν : ν < m) :
    mlRoot m (m - 1 - ν) = (starRingEnd ℂ) (mlRoot m ν) := by
  rw [mlRoot, mlRoot, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    mlAngle_reflect hm hν,
    show ((2 * Real.pi - mlAngle m ν : ℝ) : ℂ) * Complex.I
        = (1 : ℕ) * (2 * Real.pi * Complex.I) + ((mlAngle m ν : ℝ) : ℂ) * -Complex.I by
      push_cast; ring,
    Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]

/-- `S` is invariant under conjugation on the real line: the reflection `ν ↦ m-1-ν` matches each
term with its conjugate. -/
theorem mlSum_conj (hm : 1 ≤ m) (s : ℝ) :
    (starRingEnd ℂ) (mlSum m (s : ℂ)) = mlSum m (s : ℂ) := by
  have hrefl : ∑ ν ∈ range m,
      mlRoot m (m - 1 - ν) * Complex.exp ((s : ℂ) * mlRoot m (m - 1 - ν))
      = ∑ ν ∈ range m, mlRoot m ν * Complex.exp ((s : ℂ) * mlRoot m ν) :=
    Finset.sum_range_reflect (fun ν => mlRoot m ν * Complex.exp ((s : ℂ) * mlRoot m ν)) m
  rw [mlSum, map_sum, ← hrefl]
  refine Finset.sum_congr rfl fun ν hν => ?_
  rw [Finset.mem_range] at hν
  rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, mlRoot_reflect hm hν]

/-- `S` is real-valued on the real line. -/
theorem mlSum_ofReal_re (hm : 1 ≤ m) (s : ℝ) : ((mlSumReal m s : ℝ) : ℂ) = mlSum m (s : ℂ) :=
  Complex.conj_eq_iff_re.mp (mlSum_conj hm s)

/-- A real zero of `S` is exactly a zero of its real form. -/
theorem mlSum_eq_zero_iff (hm : 1 ≤ m) (s : ℝ) : mlSum m (s : ℂ) = 0 ↔ mlSumReal m s = 0 := by
  constructor
  · intro h; rw [mlSumReal, h, Complex.zero_re]
  · intro h; rw [← mlSum_ofReal_re hm s, h, Complex.ofReal_zero]

theorem continuous_mlSumReal (m : ℕ) : Continuous (mlSumReal m) := by
  unfold mlSumReal mlSum
  fun_prop

end Reality

section Remainder

variable {m : ℕ}

/-- **T1.**  The `m-2` subdominant terms of `eq:root-unity-ML`, summed: on the real half-line the
remainder is below the dominant scale by the factor `e^{-ϰ_m s}` of `eq:ML-gap`. -/
theorem norm_mlSub_le (hm : 3 ≤ m) {s : ℝ} (hs : 0 ≤ s) :
    ‖mlSub m (s : ℂ)‖
      ≤ ((m : ℝ) - 2) * (Real.exp (s * Real.cos (Real.pi / m)) * Real.exp (-(mlGap m) * s)) := by
  have hcard : ((Ico 1 (m - 1)).card : ℝ) = (m : ℝ) - 2 := by
    rw [Nat.card_Ico]
    have : m - 1 - 1 = m - 2 := by omega
    rw [this, Nat.cast_sub (by omega : 2 ≤ m)]
    norm_num
  calc ‖mlSub m (s : ℂ)‖
      ≤ ∑ ν ∈ Ico 1 (m - 1), ‖mlRoot m ν * Complex.exp ((s : ℂ) * mlRoot m ν)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _ν ∈ Ico 1 (m - 1),
          Real.exp (s * Real.cos (Real.pi / m)) * Real.exp (-(mlGap m) * s) := by
        refine Finset.sum_le_sum fun ν hν => ?_
        rw [Finset.mem_Ico] at hν
        exact norm_mlRoot_mul_exp_le hm hν.1 (by omega) hs
    _ = ((m : ℝ) - 2) * (Real.exp (s * Real.cos (Real.pi / m)) * Real.exp (-(mlGap m) * s)) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]

end Remainder

section Dominant

variable {m : ℕ}

/-- `\cos(jπ + π/2 + x) = -(-1)^j\sin x`. -/
theorem cos_nat_pi_add (j : ℕ) (x : ℝ) :
    Real.cos ((j : ℝ) * Real.pi + (Real.pi / 2 + x)) = -((-1) ^ j * Real.sin x) := by
  rw [Real.cos_add, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, Real.cos_add, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  ring

/-- The phase at `s_j + t` is `jπ + π/2 + t\sin(π/m)`: this is `eq:ML-two-term-zeros` in the form
used by the sign change. -/
theorem mlZero_phase (hm : 2 ≤ m) (j : ℕ) (t : ℝ) :
    (mlZero m j + t) * Real.sin (Real.pi / m) + Real.pi / m
      = (j : ℝ) * Real.pi + (Real.pi / 2 + t * Real.sin (Real.pi / m)) := by
  have hσ : (0 : ℝ) < Real.sin (Real.pi / m) := sin_pi_div_pos hm
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [mlZero]
  field_simp
  ring

/-- **T2, real form.**  `eq:ML-two-term` at `s_j + t`:
`T(s_j+t) = -2(-1)^je^{(s_j+t)\cos(π/m)}\sin(t\sin(π/m))`.  The factor `\sin(t\sin(π/m))` is odd
in `t`, which is the sign change across `s_j` that drives the transfer. -/
theorem mlDom_mlZero_add (hm : 2 ≤ m) (j : ℕ) (t : ℝ) :
    mlDom m ((mlZero m j + t : ℝ) : ℂ)
      = ((-2 * (-1) ^ j * Real.exp ((mlZero m j + t) * Real.cos (Real.pi / m))
            * Real.sin (t * Real.sin (Real.pi / m)) : ℝ) : ℂ) := by
  rw [mlDom, mlRoot_two_term (by omega) (mlZero m j + t), Complex.ofReal_inj, mlZero_phase hm j t,
    cos_nat_pi_add]
  ring

/-- The real form of `S` at `s_j + t`, split into `eq:ML-two-term` and the remainder. -/
theorem mlSumReal_mlZero_add (hm : 2 ≤ m) (j : ℕ) (t : ℝ) :
    mlSumReal m (mlZero m j + t)
      = -2 * (-1) ^ j * Real.exp ((mlZero m j + t) * Real.cos (Real.pi / m))
            * Real.sin (t * Real.sin (Real.pi / m))
          + (mlSub m ((mlZero m j + t : ℝ) : ℂ)).re := by
  rw [mlSumReal, mlSum_split hm, Complex.add_re, mlDom_mlZero_add hm, Complex.ofReal_re]

end Dominant

section Threshold

variable {m : ℕ}

/-- The explicit threshold of **T3**: `ϰ_m^{-1}\log(π(m-2)/(4ρ\sin(π/m)))`.  Above it the summed
remainder bound of `norm_mlSub_le` falls below `2\sin(ρ\sin(π/m))`, the size of the dominant pair
at distance `ρ` from a two-term zero. -/
noncomputable def mlThreshold (m : ℕ) (ρ : ℝ) : ℝ :=
  Real.log (Real.pi * ((m : ℝ) - 2) / (4 * ρ * Real.sin (Real.pi / m))) / mlGap m

/-- Above `mlThreshold m ρ` the remainder factor is beaten by the dominant one.  The proof passes
through Jordan's inequality `2x/π ≤ \sin x`, so the threshold is explicit rather than asymptotic. -/
theorem mlThreshold_lt (hm : 3 ≤ m) {ρ s : ℝ} (hρ : 0 < ρ)
    (hρ' : ρ * Real.sin (Real.pi / m) ≤ Real.pi / 2) (hs : mlThreshold m ρ < s) :
    ((m : ℝ) - 2) * Real.exp (-(mlGap m) * s)
      < 2 * Real.sin (ρ * Real.sin (Real.pi / m)) := by
  have hσ : (0 : ℝ) < Real.sin (Real.pi / m) := sin_pi_div_pos (by omega)
  have hκ : 0 < mlGap m := mlGap_pos hm
  have hm2 : (0 : ℝ) < (m : ℝ) - 2 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hpi := Real.pi_pos
  -- Jordan's inequality supplies the lower bound on the dominant factor.
  have hjordan : 2 / Real.pi * (ρ * Real.sin (Real.pi / m))
      ≤ Real.sin (ρ * Real.sin (Real.pi / m)) :=
    Real.mul_le_sin (by positivity) hρ'
  -- The threshold is the logarithmic form of the comparison.
  have hlog : Real.log (Real.pi * ((m : ℝ) - 2) / (4 * ρ * Real.sin (Real.pi / m)))
      < mlGap m * s := by
    rw [mlThreshold, div_lt_iff₀ hκ] at hs
    linarith
  have hexp : Real.exp (-(mlGap m) * s)
      < 4 * ρ * Real.sin (Real.pi / m) / (Real.pi * ((m : ℝ) - 2)) := by
    have hpos : (0 : ℝ) < Real.pi * ((m : ℝ) - 2) / (4 * ρ * Real.sin (Real.pi / m)) := by
      positivity
    have h1 : Real.exp (mlGap m * s)
        > Real.pi * ((m : ℝ) - 2) / (4 * ρ * Real.sin (Real.pi / m)) :=
      calc Real.pi * ((m : ℝ) - 2) / (4 * ρ * Real.sin (Real.pi / m))
          = Real.exp (Real.log (Real.pi * ((m : ℝ) - 2)
              / (4 * ρ * Real.sin (Real.pi / m)))) := (Real.exp_log hpos).symm
        _ < Real.exp (mlGap m * s) := Real.exp_lt_exp.mpr hlog
    have h2 : Real.exp (-(mlGap m) * s) = (Real.exp (mlGap m * s))⁻¹ := by
      rw [← Real.exp_neg]; ring_nf
    rw [h2]
    rw [show (4 : ℝ) * ρ * Real.sin (Real.pi / m) / (Real.pi * ((m : ℝ) - 2))
        = (Real.pi * ((m : ℝ) - 2) / (4 * ρ * Real.sin (Real.pi / m)))⁻¹ by
      rw [inv_div]]
    exact inv_strictAnti₀ hpos h1
  calc ((m : ℝ) - 2) * Real.exp (-(mlGap m) * s)
      < ((m : ℝ) - 2) * (4 * ρ * Real.sin (Real.pi / m) / (Real.pi * ((m : ℝ) - 2))) := by
        exact mul_lt_mul_of_pos_left hexp hm2
    _ = 2 * (2 / Real.pi * (ρ * Real.sin (Real.pi / m))) := by field_simp; ring
    _ ≤ 2 * Real.sin (ρ * Real.sin (Real.pi / m)) := by linarith

end Threshold

section Transfer

variable {m : ℕ}

/-- **T3.**  At `s_j ± ρ` the remainder is strictly smaller than the dominant pair.  The shared
factor `e^{s\cos(π/m)}` cancels, leaving the comparison of `mlThreshold_lt`. -/
theorem mlSub_lt_mlDom (hm : 3 ≤ m) {ρ s : ℝ} (hρ : 0 < ρ)
    (hρ' : ρ * Real.sin (Real.pi / m) ≤ Real.pi / 2) (hs0 : 0 ≤ s) (hs : mlThreshold m ρ < s) :
    ‖mlSub m (s : ℂ)‖
      < 2 * Real.exp (s * Real.cos (Real.pi / m)) * Real.sin (ρ * Real.sin (Real.pi / m)) := by
  have hE : (0 : ℝ) < Real.exp (s * Real.cos (Real.pi / m)) := Real.exp_pos _
  calc ‖mlSub m (s : ℂ)‖
      ≤ ((m : ℝ) - 2) * (Real.exp (s * Real.cos (Real.pi / m)) * Real.exp (-(mlGap m) * s)) :=
        norm_mlSub_le hm hs0
    _ = Real.exp (s * Real.cos (Real.pi / m)) * (((m : ℝ) - 2) * Real.exp (-(mlGap m) * s)) := by
        ring
    _ < Real.exp (s * Real.cos (Real.pi / m)) * (2 * Real.sin (ρ * Real.sin (Real.pi / m))) :=
        mul_lt_mul_of_pos_left (mlThreshold_lt hm hρ hρ' hs) hE
    _ = 2 * Real.exp (s * Real.cos (Real.pi / m)) * Real.sin (ρ * Real.sin (Real.pi / m)) := by
        ring

/-- The signed value of `S` at `s_j + t`, weighted by `(-1)^j` so that the two endpoints `t = ∓ρ`
read as positive and negative without a parity split. -/
theorem sign_mlSumReal (hm : 3 ≤ m) (j : ℕ) (t : ℝ) :
    (-1 : ℝ) ^ j * mlSumReal m (mlZero m j + t)
      = -2 * Real.exp ((mlZero m j + t) * Real.cos (Real.pi / m))
            * Real.sin (t * Real.sin (Real.pi / m))
          + (-1) ^ j * (mlSub m ((mlZero m j + t : ℝ) : ℂ)).re := by
  rw [mlSumReal_mlZero_add (by omega) j t]
  have hsq : ((-1 : ℝ) ^ j) * ((-1 : ℝ) ^ j) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  set E := Real.exp ((mlZero m j + t) * Real.cos (Real.pi / m))
  set S := Real.sin (t * Real.sin (Real.pi / m))
  linear_combination (-2 * E * S) * hsq

/-- **T4.**  The transfer.  `T` changes sign across the two-term zero `s_j` and `R` is smaller
than `T` at both endpoints, so `S` changes sign and has a real zero in `(s_j - ρ, s_j + ρ)`.

This is the paper's Rouché step of `thm:ML-spectrum` in its existence half; Rouché would also
count the zero, and that count is not obtained here. -/
theorem exists_mlSum_zero (hm : 3 ≤ m) (j : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ' : ρ * Real.sin (Real.pi / m) ≤ Real.pi / 2) (hle : ρ ≤ mlZero m j)
    (hs : mlThreshold m ρ < mlZero m j - ρ) :
    ∃ s : ℝ, mlZero m j - ρ < s ∧ s < mlZero m j + ρ ∧ mlSum m (s : ℂ) = 0 := by
  have hσ : (0 : ℝ) < Real.sin (Real.pi / m) := sin_pi_div_pos (by omega)
  have hpi := Real.pi_pos
  have hsin : 0 < Real.sin (ρ * Real.sin (Real.pi / m)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  set a : ℝ := mlZero m j - ρ with ha
  set b : ℝ := mlZero m j + ρ with hb
  have ha0 : 0 ≤ a := by simp only [ha]; linarith
  have hb0 : 0 ≤ b := by simp only [hb]; linarith [hρ.le]
  have hab : a ≤ b := by simp only [ha, hb]; linarith
  have hthrb : mlThreshold m ρ < b := by simp only [hb]; simp only [ha] at hs; linarith
  -- The remainder is dominated at both endpoints.
  have hRa := mlSub_lt_mlDom hm hρ hρ' ha0 (by simpa only [ha] using hs)
  have hRb := mlSub_lt_mlDom hm hρ hρ' hb0 hthrb
  have hrea : |(mlSub m (a : ℂ)).re| ≤ ‖mlSub m (a : ℂ)‖ := Complex.abs_re_le_norm _
  have hreb : |(mlSub m (b : ℂ)).re| ≤ ‖mlSub m (b : ℂ)‖ := Complex.abs_re_le_norm _
  -- The weighted sum is positive at `a` and negative at `b`.
  set g : ℝ → ℝ := fun s => (-1 : ℝ) ^ j * mlSumReal m s with hg
  have hga : 0 < g a := by
    have hval := sign_mlSumReal hm j (-ρ)
    have hcast : mlZero m j + -ρ = a := by simp only [ha]; ring
    rw [hcast] at hval
    have hodd : Real.sin (-ρ * Real.sin (Real.pi / m))
        = -Real.sin (ρ * Real.sin (Real.pi / m)) := by
      rw [show -ρ * Real.sin (Real.pi / m) = -(ρ * Real.sin (Real.pi / m)) by ring, Real.sin_neg]
    rw [hodd] at hval
    have hpm : |(-1 : ℝ) ^ j * (mlSub m (a : ℂ)).re| = |(mlSub m (a : ℂ)).re| := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hb1 : (-1 : ℝ) ^ j * (mlSub m (a : ℂ)).re ≥ -‖mlSub m (a : ℂ)‖ := by
      have := abs_le.mp (hpm ▸ hrea)
      linarith [this.1]
    simp only [hg, hval]
    linarith
  have hgb : g b < 0 := by
    have hval := sign_mlSumReal hm j ρ
    have hcast : mlZero m j + ρ = b := by simp only [hb]
    rw [hcast] at hval
    have hpm : |(-1 : ℝ) ^ j * (mlSub m (b : ℂ)).re| = |(mlSub m (b : ℂ)).re| := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hb1 : (-1 : ℝ) ^ j * (mlSub m (b : ℂ)).re ≤ ‖mlSub m (b : ℂ)‖ := by
      have := abs_le.mp (hpm ▸ hreb)
      linarith [this.2]
    simp only [hg, hval]
    linarith
  -- The intermediate value theorem.
  have hcont : ContinuousOn g (Set.Icc a b) :=
    (continuous_const.mul (continuous_mlSumReal m)).continuousOn
  have hmem : (0 : ℝ) ∈ Set.Icc (g b) (g a) := ⟨hgb.le, hga.le⟩
  obtain ⟨s, hsmem, hs0⟩ := intermediate_value_Icc' hab hcont hmem
  have hsa : a < s := lt_of_le_of_ne hsmem.1 (by rintro rfl; exact absurd hs0 hga.ne')
  have hsb : s < b := lt_of_le_of_ne hsmem.2 (by rintro rfl; exact absurd hs0 hgb.ne)
  refine ⟨s, hsa, hsb, ?_⟩
  rw [mlSum_eq_zero_iff (by omega)]
  have hpow : (-1 : ℝ) ^ j ≠ 0 := by positivity
  exact (mul_eq_zero.mp hs0).resolve_left hpow

/-- The transfer, read on `Φ_m` through `eq:root-unity-ML`: a zero of the exponential sum at
`s > 0` is a zero of `Φ_m(s^m)`. -/
theorem Phi_eq_zero_of_mlSum_eq_zero (hm : 2 ≤ m) {s : ℝ} (hs : 0 < s)
    (h : mlSum m (s : ℂ) = 0) : Phi m ((s : ℂ) ^ m) = 0 := by
  have hkey := Phi_root_unity_cleared hm (s : ℂ)
  rw [← mlSum, h, mul_zero] at hkey
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hmc : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsp : (s : ℂ) ^ (m - 1) ≠ 0 := pow_ne_zero _ hsc
  rcases mul_eq_zero.mp hkey with h1 | h1
  · exact (mul_eq_zero.mp h1).resolve_left hsp
  · exact absurd h1 hmc

/-- **`eq:ML-zero-asymptotic`, existence half.**  For `m ≥ 3` and any radius `ρ` above the
threshold, `Φ_m` has a zero `w = s^m` with `s` within `ρ` of the two-term zero `s_j` of
`eq:ML-two-term-zeros`. -/
theorem exists_Phi_zero (hm : 3 ≤ m) (j : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ' : ρ * Real.sin (Real.pi / m) ≤ Real.pi / 2) (hle : ρ ≤ mlZero m j)
    (hs : mlThreshold m ρ < mlZero m j - ρ) :
    ∃ s : ℝ, |s - mlZero m j| < ρ ∧ 0 < s ∧ Phi m ((s : ℂ) ^ m) = 0 := by
  obtain ⟨s, hsa, hsb, hzero⟩ := exists_mlSum_zero hm j hρ hρ' hle hs
  have hσ : (0 : ℝ) < Real.sin (Real.pi / m) := sin_pi_div_pos (by omega)
  have hs0 : 0 < s := lt_of_le_of_lt (by linarith) hsa
  exact ⟨s, abs_lt.mpr ⟨by linarith, by linarith⟩, hs0,
    Phi_eq_zero_of_mlSum_eq_zero (by omega) hs0 hzero⟩

end Transfer

section Radius

variable {m : ℕ}

/-- The shrinking radius `π(m-2)e^{-ϰ_m(s_j-1)}/(2\sin(π/m))` of the refined placement.  It is
`C_m e^{-ϰ_m s_j}` with `C_m = π(m-2)e^{ϰ_m}/(2\sin(π/m))`, which is the `O_m(e^{-ϰ_m s})` of
`eq:ML-zero-asymptotic`. -/
noncomputable def mlRadius (m j : ℕ) : ℝ :=
  Real.pi * ((m : ℝ) - 2) * Real.exp (-(mlGap m) * (mlZero m j - 1))
    / (2 * Real.sin (Real.pi / m))

theorem mlRadius_pos (hm : 3 ≤ m) (j : ℕ) : 0 < mlRadius m j := by
  have hσ : (0 : ℝ) < Real.sin (Real.pi / m) := sin_pi_div_pos (by omega)
  have hm2 : (0 : ℝ) < (m : ℝ) - 2 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hpi := Real.pi_pos
  unfold mlRadius
  positivity

/-- `mlRadius` clears its own threshold: at `ρ = mlRadius m j` the comparison holds at
`s_j - ρ`, because `ρ` is twice the quantity `π(m-2)e^{-ϰ_m(s_j-1)}/(4\sin(π/m))` the threshold
asks it to exceed, and `ρ ≤ 1` keeps `s_j - ρ ≥ s_j - 1`. -/
theorem mlThreshold_mlRadius_lt (hm : 3 ≤ m) (j : ℕ) (h1 : mlRadius m j ≤ 1) :
    mlThreshold m (mlRadius m j) < mlZero m j - mlRadius m j := by
  have hσ : (0 : ℝ) < Real.sin (Real.pi / m) := sin_pi_div_pos (by omega)
  have hκ : 0 < mlGap m := mlGap_pos hm
  have hm2 : (0 : ℝ) < (m : ℝ) - 2 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hpi := Real.pi_pos
  have hρ : 0 < mlRadius m j := mlRadius_pos hm j
  -- The argument of the logarithm is `1/2 · e^{ϰ_m(s_j-1)}`.
  have harg : Real.pi * ((m : ℝ) - 2) / (4 * mlRadius m j * Real.sin (Real.pi / m))
      = Real.exp (mlGap m * (mlZero m j - 1)) / 2 := by
    unfold mlRadius
    rw [show -(mlGap m) * (mlZero m j - 1) = -(mlGap m * (mlZero m j - 1)) by ring, Real.exp_neg]
    have hE : Real.exp (mlGap m * (mlZero m j - 1)) ≠ 0 := (Real.exp_pos _).ne'
    field_simp
    ring
  rw [mlThreshold, harg, Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp,
    div_lt_iff₀ hκ]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith [hκ, h1, hρ]

/-- **`eq:ML-zero-asymptotic`, refined placement.**  The zero attached to the two-term zero `s_j`
sits within `mlRadius m j = O_m(e^{-ϰ_m s_j})` of it. -/
theorem exists_Phi_zero_radius (hm : 3 ≤ m) (j : ℕ) (h1 : mlRadius m j ≤ 1)
    (hσ' : mlRadius m j * Real.sin (Real.pi / m) ≤ Real.pi / 2)
    (hle : mlRadius m j ≤ mlZero m j) :
    ∃ s : ℝ, |s - mlZero m j| < mlRadius m j ∧ 0 < s ∧ Phi m ((s : ℂ) ^ m) = 0 :=
  exists_Phi_zero hm j (mlRadius_pos hm j) hσ' hle (mlThreshold_mlRadius_lt hm j h1)

end Radius

section Eventually

variable {m : ℕ}

/-- The two-term zeros march to infinity. -/
theorem tendsto_mlZero (hm : 2 ≤ m) :
    Filter.Tendsto (fun j : ℕ => mlZero m j) Filter.atTop Filter.atTop := by
  have hσ : (0 : ℝ) < Real.sin (Real.pi / m) := sin_pi_div_pos hm
  have hpi := Real.pi_pos
  have hc : (0 : ℝ) < Real.pi / Real.sin (Real.pi / m) := by positivity
  have h1 : Filter.Tendsto (fun j : ℕ => (j : ℝ) + (1 / 2 - 1 / (m : ℝ)))
      Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine (Filter.Tendsto.const_mul_atTop hc h1).congr fun j => ?_
  simp only [mlZero]
  ring

/-- The radius shrinks to `0`, being `C_me^{-ϰ_ms_j}` with `s_j → ∞`. -/
theorem tendsto_mlRadius (hm : 3 ≤ m) :
    Filter.Tendsto (fun j : ℕ => mlRadius m j) Filter.atTop (nhds 0) := by
  have hσ : (0 : ℝ) < Real.sin (Real.pi / m) := sin_pi_div_pos (by omega)
  have hκ : 0 < mlGap m := mlGap_pos hm
  have h1 : Filter.Tendsto (fun j : ℕ => mlGap m * (mlZero m j - 1))
      Filter.atTop Filter.atTop := by
    refine (Filter.Tendsto.const_mul_atTop hκ
      (Filter.tendsto_atTop_add_const_right _ (-1)
        (tendsto_mlZero (m := m) (by omega)))).congr fun j => ?_
    ring
  have h2 : Filter.Tendsto (fun j : ℕ => -(mlGap m) * (mlZero m j - 1))
      Filter.atTop Filter.atBot :=
    (Filter.tendsto_neg_atBot_iff.mpr h1).congr fun j => by ring
  have h4 := (Real.tendsto_exp_atBot.comp h2).const_mul
    (Real.pi * ((m : ℝ) - 2) / (2 * Real.sin (Real.pi / m)))
  rw [mul_zero] at h4
  refine h4.congr fun j => ?_
  simp only [mlRadius, Function.comp_apply]
  ring

/-- **`eq:ML-zero-asymptotic`, refined placement, for all large `j`.**  The side conditions of
`exists_Phi_zero_radius` hold once `j` is large, because `mlRadius m j → 0` and `s_j → ∞`. -/
theorem eventually_exists_Phi_zero_radius (hm : 3 ≤ m) :
    ∀ᶠ j : ℕ in Filter.atTop,
      ∃ s : ℝ, |s - mlZero m j| < mlRadius m j ∧ 0 < s ∧ Phi m ((s : ℂ) ^ m) = 0 := by
  have hσ0 : (0 : ℝ) < Real.sin (Real.pi / m) := sin_pi_div_pos (by omega)
  have hσ1 : Real.sin (Real.pi / m) ≤ 1 := Real.sin_le_one _
  have hr : ∀ᶠ j : ℕ in Filter.atTop, mlRadius m j ≤ 1 :=
    (tendsto_mlRadius hm).eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))
  have hz : ∀ᶠ j : ℕ in Filter.atTop, (1 : ℝ) ≤ mlZero m j :=
    (tendsto_mlZero (m := m) (by omega)).eventually (Filter.eventually_ge_atTop 1)
  filter_upwards [hr, hz] with j hrj hzj
  refine exists_Phi_zero_radius hm j hrj ?_ (hrj.trans hzj)
  have hle : mlRadius m j * Real.sin (Real.pi / m) ≤ 1 * 1 :=
    mul_le_mul hrj hσ1 hσ0.le zero_le_one
  linarith [Real.one_le_pi_div_two]

end Eventually

section Circle

variable {m : ℕ}

open Metric

theorem mlZero_pos (hm : 3 ≤ m) (j : ℕ) : 0 < mlZero m j := by
  have hσ : (0 : ℝ) < Real.sin (Real.pi / m) := sin_pi_div_pos (by omega)
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hpi := Real.pi_pos
  have hinv : 1 / (m : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hm3
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hfac : (0 : ℝ) < (j : ℝ) + 1 / 2 - 1 / m := by linarith
  unfold mlZero
  exact mul_pos (by positivity) hfac

/-- The dominant pair vanishes at each two-term zero of `eq:ML-two-term-zeros`. -/
theorem mlDom_mlZero (hm : 3 ≤ m) (j : ℕ) : mlDom m ((mlZero m j : ℝ) : ℂ) = 0 := by
  rw [mlDom]
  exact (two_term_zero_iff (by omega) (mlZero_pos hm j)).mpr ⟨j, rfl⟩

theorem mlRoot_zero_eq (m : ℕ) : mlRoot m 0
    = ((Real.cos (Real.pi / m) : ℝ) : ℂ) + ((Real.sin (Real.pi / m) : ℝ) : ℂ) * Complex.I := by
  rw [mlRoot, mlAngle_zero, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- The two dominant exponents differ by `-2i\sin(π/m)`. -/
theorem mlRoot_sub (hm : 1 ≤ m) :
    mlRoot m (m - 1) - mlRoot m 0
      = ((-(2 * Real.sin (Real.pi / m)) : ℝ) : ℂ) * Complex.I := by
  rw [mlRoot_last_eq_conj hm, mlRoot_zero_eq, map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- **T2, factored form.**  The dominant pair vanishes at `s_j`, hence factors there:
`T(s_j + z) = ω_0e^{(s_j+z)ω_0}(1 - e^{-2i\sin(π/m)z})`.  The second factor carries the whole
zero structure, and near `z = 0` it is `2i\sin(π/m)z` plus a quadratic tail. -/
theorem mlDom_factored (hm : 3 ≤ m) (j : ℕ) (z : ℂ) :
    mlDom m (((mlZero m j : ℝ) : ℂ) + z)
      = mlRoot m 0 * Complex.exp ((((mlZero m j : ℝ) : ℂ) + z) * mlRoot m 0)
          * (1 - Complex.exp (((-(2 * Real.sin (Real.pi / m)) : ℝ) : ℂ) * Complex.I * z)) := by
  have hsum : mlRoot m 0 * Complex.exp (((mlZero m j : ℝ) : ℂ) * mlRoot m 0)
      + mlRoot m (m - 1) * Complex.exp (((mlZero m j : ℝ) : ℂ) * mlRoot m (m - 1)) = 0 :=
    mlDom_mlZero hm j
  have e0 : Complex.exp ((((mlZero m j : ℝ) : ℂ) + z) * mlRoot m 0)
      = Complex.exp (((mlZero m j : ℝ) : ℂ) * mlRoot m 0) * Complex.exp (z * mlRoot m 0) := by
    rw [← Complex.exp_add]; congr 1; ring
  have e1 : Complex.exp ((((mlZero m j : ℝ) : ℂ) + z) * mlRoot m (m - 1))
      = Complex.exp (((mlZero m j : ℝ) : ℂ) * mlRoot m (m - 1))
        * Complex.exp (z * mlRoot m (m - 1)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have e2 : Complex.exp (z * mlRoot m 0)
        * Complex.exp (((-(2 * Real.sin (Real.pi / m)) : ℝ) : ℂ) * Complex.I * z)
      = Complex.exp (z * mlRoot m (m - 1)) := by
    rw [← Complex.exp_add, ← mlRoot_sub (by omega : 1 ≤ m)]
    congr 1
    ring
  rw [mlDom, e0, e1]
  linear_combination Complex.exp (z * mlRoot m (m - 1)) * hsum
    + mlRoot m 0 * Complex.exp (((mlZero m j : ℝ) : ℂ) * mlRoot m 0) * e2

/-- `‖w‖(1 - ‖w‖) ≤ ‖1 - e^w‖` for `‖w‖ ≤ 1`: the linear term of `e^w - 1` dominates its own
quadratic tail. -/
theorem one_sub_exp_lower {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖w‖ * (1 - ‖w‖) ≤ ‖1 - Complex.exp w‖ := by
  have h := Complex.norm_exp_sub_one_sub_id_le hw
  have h2 : ‖w‖ - ‖Complex.exp w - 1‖ ≤ ‖Complex.exp w - 1 - w‖ :=
    calc ‖w‖ - ‖Complex.exp w - 1‖ ≤ ‖w - (Complex.exp w - 1)‖ := norm_sub_norm_le _ _
      _ = ‖Complex.exp w - 1 - w‖ := by
          rw [← norm_neg (Complex.exp w - 1 - w)]; congr 1; ring
  have h4 : ‖1 - Complex.exp w‖ = ‖Complex.exp w - 1‖ := by
    rw [← norm_neg (Complex.exp w - 1)]; congr 1; ring
  rw [h4]
  nlinarith [h, h2]

/-- **T2, complex form.**  On a circle `‖w‖ = ρ` about `s_j` with `2ρ\sin(π/m) ≤ 1`, the dominant
pair is bounded below by its own linear term. -/
theorem norm_mlDom_ge (hm : 3 ≤ m) (j : ℕ) {ρ : ℝ} {w : ℂ} (hw : ‖w‖ = ρ)
    (hρ : 2 * ρ * Real.sin (Real.pi / m) ≤ 1) :
    Real.exp ((mlZero m j + w.re) * Real.cos (Real.pi / m) - w.im * Real.sin (Real.pi / m))
        * (2 * ρ * Real.sin (Real.pi / m) * (1 - 2 * ρ * Real.sin (Real.pi / m)))
      ≤ ‖mlDom m (((mlZero m j : ℝ) : ℂ) + w)‖ := by
  have hσ : (0 : ℝ) < Real.sin (Real.pi / m) := sin_pi_div_pos (by omega)
  have hρ0 : 0 ≤ ρ := hw ▸ norm_nonneg w
  rw [mlDom_factored hm j w, norm_mul, norm_mul, norm_mlRoot, one_mul, Complex.norm_exp]
  have hre : ((((mlZero m j : ℝ) : ℂ) + w) * mlRoot m 0).re
      = (mlZero m j + w.re) * Real.cos (Real.pi / m) - w.im * Real.sin (Real.pi / m) := by
    rw [mlRoot_zero_eq]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_I_im, Complex.I_re]
    ring
  rw [hre]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hwn : ‖((-(2 * Real.sin (Real.pi / m)) : ℝ) : ℂ) * Complex.I * w‖
      = 2 * ρ * Real.sin (Real.pi / m) := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.sin (Real.pi / m)), hw]
    ring
  have hlow := one_sub_exp_lower (w := ((-(2 * Real.sin (Real.pi / m)) : ℝ) : ℂ) * Complex.I * w)
    (by rw [hwn]; exact hρ)
  rwa [hwn] at hlow

/-- The subdominant terms on a complex argument of nonnegative real part: each is damped by
`\cos(3π/m)` in the real direction and grows at most like `e^{|\Im s|}` in the imaginary one. -/
theorem norm_mlRoot_mul_exp_le_complex (hm : 3 ≤ m) {ν : ℕ} (h1 : 1 ≤ ν) (h2 : ν ≤ m - 2)
    {s : ℂ} (hs : 0 ≤ s.re) :
    ‖mlRoot m ν * Complex.exp (s * mlRoot m ν)‖
      ≤ Real.exp (s.re * Real.cos (3 * Real.pi / m) + |s.im|) := by
  rw [norm_mul, norm_mlRoot, one_mul, Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  rw [Complex.mul_re]
  have hA : s.re * (mlRoot m ν).re ≤ s.re * Real.cos (3 * Real.pi / m) :=
    mul_le_mul_of_nonneg_left (mlRoot_re_le hm h1 h2) hs
  have himle : |(mlRoot m ν).im| ≤ 1 := by
    have h := Complex.abs_im_le_norm (mlRoot m ν)
    rwa [norm_mlRoot] at h
  have hB : -(s.im * (mlRoot m ν).im) ≤ |s.im| :=
    calc -(s.im * (mlRoot m ν).im) ≤ |s.im * (mlRoot m ν).im| := neg_le_abs _
      _ = |s.im| * |(mlRoot m ν).im| := abs_mul _ _
      _ ≤ |s.im| * 1 := mul_le_mul_of_nonneg_left himle (abs_nonneg _)
      _ = |s.im| := mul_one _
  linarith

/-- **T1, complex form.**  The `m-2` subdominant terms of `eq:root-unity-ML`, summed on a complex
argument of nonnegative real part. -/
theorem norm_mlSub_le_complex (hm : 3 ≤ m) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖mlSub m s‖ ≤ ((m : ℝ) - 2) * Real.exp (s.re * Real.cos (3 * Real.pi / m) + |s.im|) := by
  have hcard : ((Ico 1 (m - 1)).card : ℝ) = (m : ℝ) - 2 := by
    rw [Nat.card_Ico]
    have h : m - 1 - 1 = m - 2 := by omega
    rw [h, Nat.cast_sub (by omega : 2 ≤ m)]
    norm_num
  calc ‖mlSub m s‖ ≤ ∑ ν ∈ Ico 1 (m - 1), ‖mlRoot m ν * Complex.exp (s * mlRoot m ν)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _ν ∈ Ico 1 (m - 1), Real.exp (s.re * Real.cos (3 * Real.pi / m) + |s.im|) := by
        refine Finset.sum_le_sum fun ν hν => ?_
        rw [Finset.mem_Ico] at hν
        exact norm_mlRoot_mul_exp_le_complex hm hν.1 (by omega) hs
    _ = ((m : ℝ) - 2) * Real.exp (s.re * Real.cos (3 * Real.pi / m) + |s.im|) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]

/-- The explicit threshold for the circle comparison:
`ϰ_m^{-1}\log((m-2)e^{2ρ}/(2ρ\sin(π/m)(1 - 2ρ\sin(π/m))))`. -/
noncomputable def mlCircleThreshold (m : ℕ) (ρ : ℝ) : ℝ :=
  Real.log (((m : ℝ) - 2) * Real.exp (2 * ρ)
      / (2 * ρ * Real.sin (Real.pi / m) * (1 - 2 * ρ * Real.sin (Real.pi / m)))) / mlGap m

theorem mlCircleThreshold_lt (hm : 3 ≤ m) {ρ s : ℝ} (hρ : 0 < ρ)
    (hρ2 : 2 * ρ * Real.sin (Real.pi / m) < 1) (hs : mlCircleThreshold m ρ < s) :
    ((m : ℝ) - 2) * Real.exp (2 * ρ) * Real.exp (-(mlGap m) * s)
      < 2 * ρ * Real.sin (Real.pi / m) * (1 - 2 * ρ * Real.sin (Real.pi / m)) := by
  have hσ : (0 : ℝ) < Real.sin (Real.pi / m) := sin_pi_div_pos (by omega)
  have hκ : 0 < mlGap m := mlGap_pos hm
  have hm2 : (0 : ℝ) < (m : ℝ) - 2 := by
    have h : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hD : (0 : ℝ) < 2 * ρ * Real.sin (Real.pi / m)
      * (1 - 2 * ρ * Real.sin (Real.pi / m)) := by
    have h1 : (0 : ℝ) < 2 * ρ * Real.sin (Real.pi / m) := by positivity
    nlinarith
  have hE : (0 : ℝ) < Real.exp (mlGap m * s) := Real.exp_pos _
  have hlog : Real.log (((m : ℝ) - 2) * Real.exp (2 * ρ)
      / (2 * ρ * Real.sin (Real.pi / m) * (1 - 2 * ρ * Real.sin (Real.pi / m))))
      < mlGap m * s := by
    rw [mlCircleThreshold, div_lt_iff₀ hκ] at hs
    linarith
  have hquot : ((m : ℝ) - 2) * Real.exp (2 * ρ)
      / (2 * ρ * Real.sin (Real.pi / m) * (1 - 2 * ρ * Real.sin (Real.pi / m)))
      < Real.exp (mlGap m * s) := by
    calc ((m : ℝ) - 2) * Real.exp (2 * ρ)
          / (2 * ρ * Real.sin (Real.pi / m) * (1 - 2 * ρ * Real.sin (Real.pi / m)))
        = Real.exp (Real.log (((m : ℝ) - 2) * Real.exp (2 * ρ)
            / (2 * ρ * Real.sin (Real.pi / m) * (1 - 2 * ρ * Real.sin (Real.pi / m))))) :=
          (Real.exp_log (by positivity)).symm
      _ < Real.exp (mlGap m * s) := Real.exp_lt_exp.mpr hlog
  rw [div_lt_iff₀ hD] at hquot
  have hrw : Real.exp (-(mlGap m) * s) = (Real.exp (mlGap m * s))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  rw [hrw, ← div_eq_mul_inv, div_lt_iff₀ hE]
  exact hquot.trans_eq (mul_comm _ _)

/-- **T3, complex form.**  On the circle `‖w‖ = ρ` about `s_j`, above `mlCircleThreshold`, the
remainder is strictly smaller than the dominant pair.  This is the `‖R‖ < ‖T‖` hypothesis of
Rouché. -/
theorem norm_mlSub_lt_norm_mlDom (hm : 3 ≤ m) (j : ℕ) {ρ : ℝ} {w : ℂ} (hρ : 0 < ρ)
    (hw : ‖w‖ = ρ) (hρ2 : 2 * ρ * Real.sin (Real.pi / m) < 1) (hle : ρ ≤ mlZero m j)
    (hs : mlCircleThreshold m ρ < mlZero m j - ρ) :
    ‖mlSub m (((mlZero m j : ℝ) : ℂ) + w)‖ < ‖mlDom m (((mlZero m j : ℝ) : ℂ) + w)‖ := by
  have hσ : (0 : ℝ) < Real.sin (Real.pi / m) := sin_pi_div_pos (by omega)
  have hσ1 : Real.sin (Real.pi / m) ≤ 1 := Real.sin_le_one _
  have hκ : 0 < mlGap m := mlGap_pos hm
  have hm2 : (0 : ℝ) < (m : ℝ) - 2 := by
    have h : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hre : |w.re| ≤ ρ := by rw [← hw]; exact Complex.abs_re_le_norm w
  have him : |w.im| ≤ ρ := by rw [← hw]; exact Complex.abs_im_le_norm w
  have hwr : -ρ ≤ w.re := (abs_le.mp hre).1
  have hzre : (((mlZero m j : ℝ) : ℂ) + w).re = mlZero m j + w.re := by simp
  have hzim : (((mlZero m j : ℝ) : ℂ) + w).im = w.im := by simp
  have hup : ‖mlSub m (((mlZero m j : ℝ) : ℂ) + w)‖
      ≤ ((m : ℝ) - 2)
        * Real.exp ((mlZero m j + w.re) * Real.cos (3 * Real.pi / m) + |w.im|) := by
    have h := norm_mlSub_le_complex (m := m) hm (s := ((mlZero m j : ℝ) : ℂ) + w)
      (by rw [hzre]; linarith)
    rwa [hzre, hzim] at h
  have hlow := norm_mlDom_ge hm j hw hρ2.le
  refine lt_of_le_of_lt hup (lt_of_lt_of_le ?_ hlow)
  have hwis : w.im * Real.sin (Real.pi / m) ≤ ρ :=
    calc w.im * Real.sin (Real.pi / m) ≤ |w.im| * Real.sin (Real.pi / m) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hσ.le
      _ ≤ ρ * 1 := mul_le_mul him hσ1 hσ.le ((abs_nonneg _).trans him)
      _ = ρ := mul_one ρ
  have hκstep : mlGap m * (mlZero m j - ρ) ≤ mlGap m * (mlZero m j + w.re) :=
    mul_le_mul_of_nonneg_left (by linarith) hκ.le
  have hgap : Real.cos (3 * Real.pi / m) = Real.cos (Real.pi / m) - mlGap m := by
    simp only [mlGap]; ring
  have hUL : (mlZero m j + w.re) * Real.cos (3 * Real.pi / m) + |w.im|
      ≤ ((mlZero m j + w.re) * Real.cos (Real.pi / m) - w.im * Real.sin (Real.pi / m))
          + 2 * ρ - mlGap m * (mlZero m j - ρ) := by
    have hexpand : (mlZero m j + w.re) * Real.cos (3 * Real.pi / m) + |w.im|
        = ((mlZero m j + w.re) * Real.cos (Real.pi / m) - w.im * Real.sin (Real.pi / m))
            + (w.im * Real.sin (Real.pi / m) + |w.im|)
            - mlGap m * (mlZero m j + w.re) := by
      rw [hgap]; ring
    rw [hexpand]
    linarith
  calc ((m : ℝ) - 2) * Real.exp ((mlZero m j + w.re) * Real.cos (3 * Real.pi / m) + |w.im|)
      ≤ ((m : ℝ) - 2) * Real.exp (((mlZero m j + w.re) * Real.cos (Real.pi / m)
            - w.im * Real.sin (Real.pi / m)) + 2 * ρ - mlGap m * (mlZero m j - ρ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hUL) hm2.le
    _ = Real.exp ((mlZero m j + w.re) * Real.cos (Real.pi / m)
            - w.im * Real.sin (Real.pi / m))
          * (((m : ℝ) - 2) * Real.exp (2 * ρ)
            * Real.exp (-(mlGap m) * (mlZero m j - ρ))) := by
        rw [show ((mlZero m j + w.re) * Real.cos (Real.pi / m)
              - w.im * Real.sin (Real.pi / m)) + 2 * ρ - mlGap m * (mlZero m j - ρ)
            = ((mlZero m j + w.re) * Real.cos (Real.pi / m) - w.im * Real.sin (Real.pi / m))
              + 2 * ρ + -(mlGap m) * (mlZero m j - ρ) by ring, Real.exp_add, Real.exp_add]
        ring
    _ < Real.exp ((mlZero m j + w.re) * Real.cos (Real.pi / m)
            - w.im * Real.sin (Real.pi / m))
          * (2 * ρ * Real.sin (Real.pi / m) * (1 - 2 * ρ * Real.sin (Real.pi / m))) :=
        mul_lt_mul_of_pos_left (mlCircleThreshold_lt hm hρ hρ2 hs) (Real.exp_pos _)

end Circle

section Count

variable {m : ℕ}

open Metric

theorem hasDerivAt_mlDom (m : ℕ) (s : ℂ) :
    HasDerivAt (mlDom m)
      (mlRoot m 0 * mlRoot m 0 * Complex.exp (s * mlRoot m 0)
        + mlRoot m (m - 1) * mlRoot m (m - 1) * Complex.exp (s * mlRoot m (m - 1))) s := by
  have h0 : HasDerivAt (fun t : ℂ => t * mlRoot m 0) (mlRoot m 0) s := by
    simpa using (hasDerivAt_id s).mul_const (mlRoot m 0)
  have h1 : HasDerivAt (fun t : ℂ => t * mlRoot m (m - 1)) (mlRoot m (m - 1)) s := by
    simpa using (hasDerivAt_id s).mul_const (mlRoot m (m - 1))
  have h := (h0.cexp.const_mul (mlRoot m 0)).add (h1.cexp.const_mul (mlRoot m (m - 1)))
  have hfun : mlDom m = fun t : ℂ => mlRoot m 0 * Complex.exp (t * mlRoot m 0)
      + mlRoot m (m - 1) * Complex.exp (t * mlRoot m (m - 1)) := rfl
  have hval : mlRoot m 0 * (Complex.exp (s * mlRoot m 0) * mlRoot m 0)
      + mlRoot m (m - 1) * (Complex.exp (s * mlRoot m (m - 1)) * mlRoot m (m - 1))
      = mlRoot m 0 * mlRoot m 0 * Complex.exp (s * mlRoot m 0)
        + mlRoot m (m - 1) * mlRoot m (m - 1) * Complex.exp (s * mlRoot m (m - 1)) := by ring
  rw [hfun, ← hval]
  exact h

theorem differentiable_mlDom (m : ℕ) : Differentiable ℂ (mlDom m) :=
  fun s => (hasDerivAt_mlDom m s).differentiableAt

theorem differentiable_mlSub (m : ℕ) : Differentiable ℂ (mlSub m) := by
  change Differentiable ℂ fun s : ℂ =>
    ∑ ν ∈ Ico 1 (m - 1), mlRoot m ν * Complex.exp (s * mlRoot m ν)
  exact Differentiable.fun_sum fun ν _ =>
    (differentiable_const _).mul ((differentiable_id.mul_const _).cexp)

theorem differentiable_mlSum (m : ℕ) : Differentiable ℂ (mlSum m) := by
  change Differentiable ℂ fun s : ℂ =>
    ∑ ν ∈ range m, mlRoot m ν * Complex.exp (s * mlRoot m ν)
  exact Differentiable.fun_sum fun ν _ =>
    (differentiable_const _).mul ((differentiable_id.mul_const _).cexp)

theorem analyticOnNhd_mlDom (m : ℕ) (U : Set ℂ) : AnalyticOnNhd ℂ (mlDom m) U :=
  fun z _ => (differentiable_mlDom m).analyticAt z

theorem analyticOnNhd_mlSub (m : ℕ) (U : Set ℂ) : AnalyticOnNhd ℂ (mlSub m) U :=
  fun z _ => (differentiable_mlSub m).analyticAt z

theorem analyticOnNhd_mlSum (m : ℕ) (U : Set ℂ) : AnalyticOnNhd ℂ (mlSum m) U :=
  fun z _ => (differentiable_mlSum m).analyticAt z

/-- Inside the disc `‖z - s_j‖ < π/\sin(π/m)` the dominant pair vanishes only at `s_j`: the
zeros of `1 - e^{-2i\sin(π/m)z}` sit on a lattice of spacing `π/\sin(π/m)`. -/
theorem mlDom_ne_zero_of_ne (hm : 3 ≤ m) (j : ℕ) {z : ℂ}
    (hz : ‖z - ((mlZero m j : ℝ) : ℂ)‖ < Real.pi / Real.sin (Real.pi / m))
    (hne : z ≠ ((mlZero m j : ℝ) : ℂ)) : mlDom m z ≠ 0 := by
  have hσ : (0 : ℝ) < Real.sin (Real.pi / m) := sin_pi_div_pos (by omega)
  have hpi := Real.pi_pos
  intro hzero
  have hfac := mlDom_factored hm j (z - ((mlZero m j : ℝ) : ℂ))
  rw [show ((mlZero m j : ℝ) : ℂ) + (z - ((mlZero m j : ℝ) : ℂ)) = z by ring, hzero] at hfac
  have hA : mlRoot m 0 * Complex.exp (z * mlRoot m 0) ≠ 0 :=
    mul_ne_zero (by rw [mlRoot]; exact Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  have hone : Complex.exp (((-(2 * Real.sin (Real.pi / m)) : ℝ) : ℂ) * Complex.I
      * (z - ((mlZero m j : ℝ) : ℂ))) = 1 := by
    rcases mul_eq_zero.mp hfac.symm with h | h
    · exact absurd h hA
    · exact (sub_eq_zero.mp h).symm
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hone
  have hcancel : ((-(2 * Real.sin (Real.pi / m)) : ℝ) : ℂ) * (z - ((mlZero m j : ℝ) : ℂ))
      = (n : ℂ) * (2 * (Real.pi : ℂ)) := by
    refine mul_left_cancel₀ Complex.I_ne_zero ?_
    rw [show Complex.I * (((-(2 * Real.sin (Real.pi / m)) : ℝ) : ℂ)
          * (z - ((mlZero m j : ℝ) : ℂ)))
        = ((-(2 * Real.sin (Real.pi / m)) : ℝ) : ℂ) * Complex.I
            * (z - ((mlZero m j : ℝ) : ℂ)) by ring, hn]
    ring
  have hnormeq : 2 * Real.sin (Real.pi / m) * ‖z - ((mlZero m j : ℝ) : ℂ)‖
      = |(n : ℝ)| * (2 * Real.pi) := by
    have h := congrArg (fun x : ℂ => ‖x‖) hcancel
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      Complex.norm_intCast, Complex.norm_ofNat] at h
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.sin (Real.pi / m)),
      abs_of_pos Real.pi_pos] at h
    linarith [h]
  have hnlt : |(n : ℝ)| < 1 := by
    have h2 : 2 * Real.sin (Real.pi / m) * ‖z - ((mlZero m j : ℝ) : ℂ)‖
        < 2 * Real.sin (Real.pi / m) * (Real.pi / Real.sin (Real.pi / m)) :=
      mul_lt_mul_of_pos_left hz (by positivity)
    rw [hnormeq, show 2 * Real.sin (Real.pi / m) * (Real.pi / Real.sin (Real.pi / m))
        = 2 * Real.pi by field_simp] at h2
    nlinarith
  have hn0 : n = 0 := by
    have hcast : ((|n| : ℤ) : ℝ) < 1 := by rwa [Int.cast_abs]
    have : |n| < 1 := by exact_mod_cast hcast
    exact Int.abs_lt_one_iff.mp this
  rw [hn0] at hcancel
  have hcne : ((-(2 * Real.sin (Real.pi / m)) : ℝ) : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.ofReal_eq_zero, neg_eq_zero]
    positivity
  refine hne (sub_eq_zero.mp ?_)
  simpa using (mul_eq_zero.mp (by simpa using hcancel)).resolve_left hcne

/-- The zero of the dominant pair at `s_j` is simple. -/
theorem deriv_mlDom_ne_zero (hm : 3 ≤ m) (j : ℕ) :
    deriv (mlDom m) ((mlZero m j : ℝ) : ℂ) ≠ 0 := by
  have hσ : (0 : ℝ) < Real.sin (Real.pi / m) := sin_pi_div_pos (by omega)
  rw [(hasDerivAt_mlDom m ((mlZero m j : ℝ) : ℂ)).deriv]
  intro h
  have hsum : mlRoot m 0 * Complex.exp (((mlZero m j : ℝ) : ℂ) * mlRoot m 0)
      + mlRoot m (m - 1) * Complex.exp (((mlZero m j : ℝ) : ℂ) * mlRoot m (m - 1)) = 0 :=
    mlDom_mlZero hm j
  have hsub : mlRoot m (m - 1) - mlRoot m 0
      = ((-(2 * Real.sin (Real.pi / m)) : ℝ) : ℂ) * Complex.I := mlRoot_sub (by omega)
  have hA : mlRoot m 0 * Complex.exp (((mlZero m j : ℝ) : ℂ) * mlRoot m 0) ≠ 0 :=
    mul_ne_zero (by rw [mlRoot]; exact Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  have hd : ((-(2 * Real.sin (Real.pi / m)) : ℝ) : ℂ) * Complex.I ≠ 0 := by
    refine mul_ne_zero ?_ Complex.I_ne_zero
    simp only [ne_eq, Complex.ofReal_eq_zero, neg_eq_zero]
    positivity
  have key : mlRoot m 0 * Complex.exp (((mlZero m j : ℝ) : ℂ) * mlRoot m 0)
      * (((-(2 * Real.sin (Real.pi / m)) : ℝ) : ℂ) * Complex.I) = 0 := by
    linear_combination (-1 : ℂ) * h + mlRoot m (m - 1) * hsum
      + (-(mlRoot m 0 * Complex.exp (((mlZero m j : ℝ) : ℂ) * mlRoot m 0))) * hsub
  rcases mul_eq_zero.mp key with h' | h'
  · exact hA h'
  · exact hd h'

/-- The dominant pair has **exactly one** zero, counted with multiplicity, in a disc about `s_j`
of radius below the lattice spacing `π/\sin(π/m)`. -/
theorem zeroCount_mlDom_eq_one (hm : 3 ≤ m) (j : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < Real.pi / Real.sin (Real.pi / m)) :
    zeroCount (mlDom m) ((mlZero m j : ℝ) : ℂ) ρ = 1 := by
  have hzero : mlDom m ((mlZero m j : ℝ) : ℂ) = 0 := mlDom_mlZero hm j
  rw [show (1 : ℕ) = Multiset.card ({((mlZero m j : ℝ) : ℂ)} : Multiset ℂ) by simp]
  refine zeroCount_eq_card (g := dslope (mlDom m) ((mlZero m j : ℝ) : ℂ)) ?_ ?_ ?_ ?_
  · intro u hu
    rw [Multiset.mem_singleton] at hu
    rw [hu]
    exact mem_ball_self hρ
  · intro z _
    exact analyticOnNhd_iterate_dslope (Set.mem_univ ((mlZero m j : ℝ) : ℂ)) 1
      (analyticOnNhd_mlDom m Set.univ) z (Set.mem_univ z)
  · intro z hz hd0
    have hfac := sub_smul_dslope_of_zero hzero z
    rw [hd0, smul_zero] at hfac
    rcases eq_or_ne z ((mlZero m j : ℝ) : ℂ) with rfl | hne
    · rw [dslope_same] at hd0
      exact deriv_mlDom_ne_zero hm j hd0
    · refine mlDom_ne_zero_of_ne hm j ?_ hne hfac.symm
      calc ‖z - ((mlZero m j : ℝ) : ℂ)‖ = dist z ((mlZero m j : ℝ) : ℂ) := (dist_eq_norm _ _).symm
        _ ≤ ρ := mem_closedBall.mp hz
        _ < Real.pi / Real.sin (Real.pi / m) := hρ1
  · intro z
    rw [show zeroFactor ({((mlZero m j : ℝ) : ℂ)} : Multiset ℂ) z = z - ((mlZero m j : ℝ) : ℂ) by
      simp [zeroFactor], ← smul_eq_mul]
    exact (sub_smul_dslope_of_zero hzero z).symm

/-- **Rouché applied.**  `S = T + R` with `‖R‖ < ‖T‖` on the circle, so the exponential sum of
`eq:root-unity-ML` has exactly one zero, counted with multiplicity, in the disc of radius `ρ`
about the two-term zero `s_j`. -/
theorem zeroCount_mlSum_eq_one (hm : 3 ≤ m) (j : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < Real.pi / Real.sin (Real.pi / m))
    (hρ2 : 2 * ρ * Real.sin (Real.pi / m) < 1) (hle : ρ ≤ mlZero m j)
    (hs : mlCircleThreshold m ρ < mlZero m j - ρ) :
    zeroCount (mlSum m) ((mlZero m j : ℝ) : ℂ) ρ = 1 := by
  have hfun : mlSum m = mlDom m + mlSub m := funext fun s => mlSum_split (by omega) s
  rw [hfun]
  refine zeroCount_add_eq_one hρ (analyticOnNhd_mlDom m _) (analyticOnNhd_mlSub m _) ?_
    (zeroCount_mlDom_eq_one hm j hρ hρ1)
  intro z hz
  have hw : ‖z - ((mlZero m j : ℝ) : ℂ)‖ = ρ := by
    rw [← dist_eq_norm]; exact mem_sphere.mp hz
  have h := norm_mlSub_lt_norm_mlDom hm j hρ hw hρ2 hle hs
  rwa [show ((mlZero m j : ℝ) : ℂ) + (z - ((mlZero m j : ℝ) : ℂ)) = z by ring] at h

/-- `eq:root-unity-ML` read as an equivalence: away from the origin, `Φ_m(z^m)` and the
exponential sum vanish together. -/
theorem Phi_eq_zero_iff_mlSum (hm : 2 ≤ m) {z : ℂ} (hz : z ≠ 0) :
    Phi m (z ^ m) = 0 ↔ mlSum m z = 0 := by
  rw [Phi_root_unity hm hz, mlSum]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h' | h'
    · rcases mul_eq_zero.mp h' with h'' | h''
      · rw [neg_eq_zero, div_eq_zero_iff] at h''
        rcases h'' with h3 | h3
        · exact absurd h3 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        · exact absurd h3 (Nat.cast_ne_zero.mpr (by omega : m ≠ 0))
      · exact absurd h'' (zpow_ne_zero _ hz)
    · exact h'
  · intro h
    rw [h, mul_zero]

/-- **`eq:ML-zero-asymptotic`, uniqueness.**  `Φ_m(z^m)` has exactly one zero in the disc of
radius `ρ` about the two-term zero `s_j`.  Combined with `exists_Phi_zero`, whose zero is real and
lies in the same disc, that zero is the one this names. -/
theorem existsUnique_Phi_zero_disc (hm : 3 ≤ m) (j : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < Real.pi / Real.sin (Real.pi / m))
    (hρ2 : 2 * ρ * Real.sin (Real.pi / m) < 1) (hle : ρ ≤ mlZero m j)
    (hs : mlCircleThreshold m ρ < mlZero m j - ρ) :
    ∃! z : ℂ, z ∈ ball ((mlZero m j : ℝ) : ℂ) ρ ∧ Phi m (z ^ m) = 0 := by
  have hσ : (0 : ℝ) < Real.sin (Real.pi / m) := sin_pi_div_pos (by omega)
  -- No point of the disc is the origin, so `Phi_eq_zero_iff_mlSum` applies throughout.
  have hne0 : ∀ z ∈ ball ((mlZero m j : ℝ) : ℂ) ρ, z ≠ 0 := by
    intro z hz hz0
    rw [hz0, mem_ball, dist_eq_norm, zero_sub, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (mlZero_pos hm j)] at hz
    linarith
  have hns : ∀ z ∈ sphere ((mlZero m j : ℝ) : ℂ) ρ, mlSum m z ≠ 0 := by
    intro z hz
    have hw : ‖z - ((mlZero m j : ℝ) : ℂ)‖ = ρ := by
      rw [← dist_eq_norm]; exact mem_sphere.mp hz
    have hlt := norm_mlSub_lt_norm_mlDom hm j hρ hw hρ2 hle hs
    rw [show ((mlZero m j : ℝ) : ℂ) + (z - ((mlZero m j : ℝ) : ℂ)) = z by ring] at hlt
    intro h0
    have hsplit : mlDom m z = -mlSub m z := by
      have := mlSum_split (m := m) (by omega) z
      rw [h0] at this
      linear_combination -this
    rw [hsplit, norm_neg] at hlt
    exact absurd hlt (lt_irrefl _)
  obtain ⟨t, g, hsmem, hg, hgne, hfac⟩ :=
    exists_zeroFactor hρ (analyticOnNhd_mlSum m _) hns
  have hcard : Multiset.card t = 1 := by
    rw [← zeroCount_eq_card hsmem hg hgne hfac]
    exact zeroCount_mlSum_eq_one hm j hρ hρ1 hρ2 hle hs
  obtain ⟨u, rfl⟩ := Multiset.card_eq_one.mp hcard
  have hu : u ∈ ball ((mlZero m j : ℝ) : ℂ) ρ := hsmem u (Multiset.mem_singleton_self u)
  have hfac' : ∀ z, mlSum m z = (z - u) * g z := by
    intro z
    rw [hfac z, show zeroFactor ({u} : Multiset ℂ) z = z - u by simp [zeroFactor]]
  refine ⟨u, ⟨hu, ?_⟩, ?_⟩
  · rw [Phi_eq_zero_iff_mlSum (by omega) (hne0 u hu), hfac', sub_self, zero_mul]
  · rintro y ⟨hy, hy0⟩
    rw [Phi_eq_zero_iff_mlSum (by omega) (hne0 y hy), hfac'] at hy0
    rcases mul_eq_zero.mp hy0 with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h (hgne y (ball_subset_closedBall hy))

/-- **`eq:ML-zero-asymptotic`.**  The zero of `Φ_m(z^m)` attached to the two-term zero `s_j` is
real, positive, lies within `ρ` of `s_j`, and is the only zero of `Φ_m(z^m)` in that disc — so it
is simple.  The intermediate value theorem supplies the real zero and Rouché the count. -/
theorem exists_Phi_zero_unique (hm : 3 ≤ m) (j : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < Real.pi / Real.sin (Real.pi / m))
    (hρ2 : 2 * ρ * Real.sin (Real.pi / m) < 1) (hle : ρ ≤ mlZero m j)
    (hs : mlCircleThreshold m ρ < mlZero m j - ρ) (hs' : mlThreshold m ρ < mlZero m j - ρ) :
    ∃ s : ℝ, |s - mlZero m j| < ρ ∧ 0 < s ∧ Phi m ((s : ℂ) ^ m) = 0 ∧
      ∀ z : ℂ, z ∈ ball ((mlZero m j : ℝ) : ℂ) ρ → Phi m (z ^ m) = 0 → z = (s : ℂ) := by
  have hρ3 : ρ * Real.sin (Real.pi / m) ≤ Real.pi / 2 := by
    have := Real.one_le_pi_div_two
    linarith
  obtain ⟨s, habs, hpos, hzero⟩ := exists_Phi_zero hm j hρ hρ3 hle hs'
  obtain ⟨u, ⟨hu, huz⟩, huniq⟩ := existsUnique_Phi_zero_disc hm j hρ hρ1 hρ2 hle hs
  have hsmem : ((s : ℝ) : ℂ) ∈ ball ((mlZero m j : ℝ) : ℂ) ρ := by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact habs
  have hsu : ((s : ℝ) : ℂ) = u := huniq _ ⟨hsmem, hzero⟩
  refine ⟨s, habs, hpos, hzero, fun z hz hz0 => ?_⟩
  rw [hsu]
  exact huniq z ⟨hz, hz0⟩

end Count

end NewtonBoundary
