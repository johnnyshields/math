import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Tactic.Common

/-!
# The Möbius stratum, its crossed-factor unfolding, and the Toeplitz defect

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, §4
«Möbius collapse and the point-to-band opening» (`sec:mobius-opening`) — the
algebraic content of Theorem `thm:chebyshev-unfolding` and of the defect
`eq:mobius-defect`.

Proved here:

* `chebQ_root` — `eq:Cheb-roots`: for `1 ≤ j ≤ n-1` the point `m_ε + h_ε cos(jπ/n)` is a
  zero of `eq:Cheb-Q`, via `U_{n-1}(cos θ) sin θ = sin (nθ)`.
* `eps_band` — `eq:eps-band`: the endpoints `m_ε ± h_ε` are
  `(√β ± √(εα))² / ((α+β)(1+ε))`.
* `hEps_zero`, `mEps_zero` — the degeneracy the theorem's `ε > 0` hypothesis excludes:
  `h_0 = 0`, so the argument of `eq:Cheb-Q` is `0/0` there, while `m_0 = p_*` of
  `eq:mobius-Q`.
* `defect_gauge` — `eq:mobius-defect` is unchanged by `d_n ↦ cⁿ d_n`, so the
  normalization `d₁ = 1` of `eq:normalized-slice` is a choice of gauge and not a
  restriction on the symbol.

**Scope.** The analytic half of §4 is not formalized: that `Q_{n,ε}` *is* the rank-one
staircase polynomial of the pencil (the generating-function step of the theorem's proof),
the arcsine limit `eq:arcsine`, the square-root width law `thm:square-root-opening`, and
the phase estimate `eq:mobius-root-phase-estimate`.  Those are asymptotics of Toeplitz
minors and are checked numerically by `scripts/verify_sec10_edge_shift_chebyshev.py`,
`scripts/verify_mobius_defect_and_opening.py` and `scripts/verify_arcsine_edge_rate.py`.

Sorry-free.
-/

namespace NewtonBoundary

open Polynomial Polynomial.Chebyshev

/-- `m_ε` of `eq:mh-eps`. -/
noncomputable def mEps (α β ε : ℝ) : ℝ := (β + ε * α) / ((α + β) * (1 + ε))

/-- `h_ε` of `eq:mh-eps`. -/
noncomputable def hEps (α β ε : ℝ) : ℝ := 2 * Real.sqrt (ε * α * β) / ((α + β) * (1 + ε))

/-- `p_*` of `eq:mobius-Q`. -/
noncomputable def pStar (α β : ℝ) : ℝ := β / (α + β)

/-- `Q_{n,ε}` of `eq:Cheb-Q`. -/
noncomputable def chebQ (α β ε : ℝ) (n : ℕ) (p : ℝ) : ℝ :=
  (hEps α β ε / 2) ^ (n - 1) *
    (Polynomial.Chebyshev.U ℝ ((n : ℤ) - 1)).eval ((p - mEps α β ε) / hEps α β ε)

/-- `eq:Cheb-roots`: for `1 ≤ j ≤ n-1` the point `m_ε + h_ε cos(jπ/n)` is a zero of
`eq:Cheb-Q`. -/
theorem chebQ_root {α β ε : ℝ} (hh : hEps α β ε ≠ 0) {n j : ℕ} (hj1 : 1 ≤ j)
    (hjn : j < n) :
    chebQ α β ε n (mEps α β ε + hEps α β ε * Real.cos (j * Real.pi / n)) = 0 := by
  have hnpos : (0:ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le hj1 (le_of_lt hjn)
  have hjn' : (j:ℝ) < (n:ℝ) := by exact_mod_cast hjn
  have hj1' : (1:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj1
  set θ : ℝ := (j : ℝ) * Real.pi / (n : ℝ) with hθ
  have hθalt : θ = ((j:ℝ) / (n:ℝ)) * Real.pi := by rw [hθ]; ring
  have harg : (mEps α β ε + hEps α β ε * Real.cos θ - mEps α β ε) / hEps α β ε
      = Real.cos θ := by
    rw [add_sub_cancel_left, mul_comm, mul_div_assoc, div_self hh, mul_one]
  rw [chebQ, harg]
  have hsin_ne : Real.sin θ ≠ 0 := by
    have h0 : 0 < θ := by
      rw [hθalt]
      have : (0:ℝ) < (j:ℝ) / (n:ℝ) := by positivity
      nlinarith [Real.pi_pos]
    have hlt : θ < Real.pi := by
      have hfrac : (j:ℝ) / (n:ℝ) < 1 := (div_lt_one hnpos).mpr hjn'
      rw [hθalt]
      nlinarith [Real.pi_pos]
    exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi h0 hlt)
  have hkey := Polynomial.Chebyshev.U_real_cos θ ((n : ℤ) - 1)
  have hnθ : ((((n : ℤ) - 1 : ℤ) : ℝ) + 1) * θ = (j : ℝ) * Real.pi := by
    push_cast
    rw [hθ]
    field_simp
    ring
  rw [hnθ, Real.sin_nat_mul_pi] at hkey
  have hU : (Polynomial.Chebyshev.U ℝ ((n : ℤ) - 1)).eval (Real.cos θ) = 0 :=
    (mul_eq_zero.mp hkey).resolve_right hsin_ne
  rw [hU, mul_zero]

/-- `eq:eps-band`: the band endpoints are `(√β ± √(εα))² / ((α+β)(1+ε))`. -/
theorem eps_band {α β ε : ℝ} (hα : 0 < α) (hβ : 0 < β) (hε : 0 ≤ ε) :
    mEps α β ε + hEps α β ε
        = (Real.sqrt β + Real.sqrt (ε * α)) ^ 2 / ((α + β) * (1 + ε)) ∧
      mEps α β ε - hEps α β ε
        = (Real.sqrt β - Real.sqrt (ε * α)) ^ 2 / ((α + β) * (1 + ε)) := by
  have hεα : (0:ℝ) ≤ ε * α := by positivity
  have hsqβ : Real.sqrt β ^ 2 = β := Real.sq_sqrt (le_of_lt hβ)
  have hsqεα : Real.sqrt (ε * α) ^ 2 = ε * α := Real.sq_sqrt hεα
  have hcross : Real.sqrt β * Real.sqrt (ε * α) = Real.sqrt (ε * α * β) := by
    rw [← Real.sqrt_mul (le_of_lt hβ)]
    ring_nf
  have keyAdd : (Real.sqrt β + Real.sqrt (ε * α)) ^ 2 = β + ε * α + 2 * Real.sqrt (ε * α * β) := by
    rw [add_sq, hsqβ, hsqεα, ← hcross]; ring
  have keySub : (Real.sqrt β - Real.sqrt (ε * α)) ^ 2 = β + ε * α - 2 * Real.sqrt (ε * α * β) := by
    rw [sub_sq, hsqβ, hsqεα, ← hcross]; ring
  constructor
  · have e : mEps α β ε + hEps α β ε
        = (β + ε * α + 2 * Real.sqrt (ε * α * β)) / ((α + β) * (1 + ε)) := by
      rw [mEps, hEps]; ring
    rw [e, keyAdd]
  · have e : mEps α β ε - hEps α β ε
        = (β + ε * α - 2 * Real.sqrt (ε * α * β)) / ((α + β) * (1 + ε)) := by
      rw [mEps, hEps]; ring
    rw [e, keySub]

/-- The scale vanishes at `ε = 0`, which is why `eq:Cheb-Q` and `eq:arcsine` are
degenerate there and `thm:chebyshev-unfolding` carries `ε > 0`. -/
@[simp] theorem hEps_zero (α β : ℝ) : hEps α β 0 = 0 := by
  simp [hEps]

/-- At `ε = 0` the center is `p_*` of `eq:mobius-Q`: the unfolding starts on the Möbius
stratum. -/
@[simp] theorem mEps_zero (α β : ℝ) : mEps α β 0 = pStar α β := by
  simp [mEps, pStar]

/-- `eq:mobius-defect` has weight zero under the dilation `d_n ↦ cⁿ d_n`, so the
normalization `d₁ = 1` of `eq:normalized-slice` is a gauge, not a restriction. -/
theorem defect_gauge {d₁ d₂ d₃ c : ℝ} (hd : d₁ ≠ 0) (hc : c ≠ 0) :
    ((c ^ 2 * d₂) ^ 2 - (c * d₁) * (c ^ 3 * d₃)) / (c * d₁) ^ 4
      = (d₂ ^ 2 - d₁ * d₃) / d₁ ^ 4 := by
  field_simp

end NewtonBoundary
