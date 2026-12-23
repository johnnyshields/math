-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Response/ClockAlgebra.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Response/ClockAlgebra.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Response/ClockAlgebra.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Response.Limits
import SkewRibbonPeriod.Response.AnnihilatorCompat

/-!
# The clock algebra of the cap response

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`): the last paragraph of the proof of `lem:boolean` (`eq:clock-infinity` and
the exclusion of a Hall zero beside an ordinary one) and the clock computation in the proof of
`prop:clocks`.

* `clock_infinity`: dividing the ordinary high equation of `eq:cap-high` by `r l` and inserting the
  limits of `lem:boolean` cancels both logarithmic derivatives and leaves
  `λ (1 - e_R - e_L) = a + σ - τ`.
* `hall_ordinary_exclusive`: a Hall zero needs `e_R + e_L = 1`, which contradicts
  `eq:clock-infinity` when `a + σ - τ > 0`.
* `sum_horizon_clock`: with the sum-horizon clock `γ (p - q) = p α - q β`, the difference of the two
  high equations `0 = -p r l - (γ - β) D` gives `(α - β) D = (q - p) r l`, and the clocks differ.
* `clocks_common_sign`: from `(α - β) D = (q - p) r l`, the limit `D / (r l) → η` with `η² = 1`,
  `β = η d_q`, `α = ε d_p` with `d_p = d_q + q - p > 0`, it follows that `η = ε` and `D = ε r l`.
* `mixed_ordinary_hall`: a mixed source `δ_p f = 0` and an ordinary mate `𝔇_q(β) f = 0` give the
  Hall zero `δ_{p+q} f = 0` at the sum horizon.

**Differs from the paper's route.**  The coherent limits of the cap responses enter as the values
`e_R`, `e_L` and the limits of the weighted projections; their derivation is `lem:boolean`.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

section Field

variable {K : Type*} [Field K]

/-- **`eq:clock-infinity`.**  The ordinary high equation divided by `r l`, with
`x⁰ / l → (c - σ) - Θ l / l`, `y⁰ / r → τ - Θ r / r`, `T_R → e_R`, `T_L → e_L`, and the logarithmic
derivative `Θ (r l) / (r l) = Θ r / r + Θ l / l`, gives `λ (1 - e_R - e_L) = a + σ - τ`. -/
theorem clock_infinity {a c σ τ lam eR eL Lr Ll : K}
    (h : (a + c - lam) - (Lr + Ll) - (((c - σ) - Ll) - lam * eR) - ((τ - Lr) - lam * eL) = 0) :
    lam * (1 - eR - eL) = a + σ - τ := by
  linear_combination -h

/-- **`lem:boolean`, last sentence.**  The Hall high equation divided by `r l` tends to
`1 - e_R - e_L`; it cannot vanish beside an ordinary zero when `a + σ - τ ≠ 0`. -/
theorem hall_ordinary_exclusive {a σ τ lam eR eL : K} (hpos : a + σ - τ ≠ 0)
    (hord : lam * (1 - eR - eL) = a + σ - τ) (hhall : 1 - eR - eL = 0) : False :=
  hpos (by rw [← hord, hhall, mul_zero])

/-- **The sum-horizon clock** (`prop:clocks`).  If `γ (p - q) = p α - q β` and the high equations
at `q` and `p + q`, with equal low data, differ by `0 = -p r l - (γ - β) D`, then
`(α - β) D = (q - p) r l`; and the clocks differ when `r l ≠ 0`. -/
theorem sum_horizon_clock {p q α β γ D rl : K} (hp : p ≠ 0) (hpq : p - q ≠ 0)
    (hγ : γ * (p - q) = p * α - q * β) (h : 0 = -p * rl - (γ - β) * D) :
    (α - β) * D = (q - p) * rl ∧ (rl ≠ 0 → α ≠ β) := by
  have hγβ : (γ - β) * (p - q) = p * (α - β) := by linear_combination hγ
  have key : (α - β) * D * p = (q - p) * rl * p := by
    linear_combination (p - q) * h - D * hγβ
  have hmain : (α - β) * D = (q - p) * rl := mul_right_cancel₀ hp key
  refine ⟨hmain, fun hrl hab => ?_⟩
  rw [hab, sub_self, zero_mul] at hmain
  have hqp : q - p ≠ 0 := fun h0 => hpq (by linear_combination -h0)
  exact (mul_ne_zero hqp hrl) hmain.symm

/-- **Common sign and common defect** (`prop:clocks`).  Let `(α - β) D = (q - p) r l`,
let the coherent limit of `D / (r l)` be `η` with `η² = 1` (so that
`(α - β) η = q - p`), and let `β = η d_q`, `α = ε d_p` with `ε² = 1`, `d_p = d_q + q - p` and
`d_p ≠ 0`, `p ≠ q`.  Then `η = ε` and `D = ε r l`. -/
theorem clocks_common_sign {p q α β D rl η ε dp dq : K} (hpq : q - p ≠ 0)
    (hη : η * η = 1) (hε : ε * ε = 1) (hdp0 : dp ≠ 0) (hd : dp = dq + (q - p))
    (hlim : (α - β) * η = q - p) (hβ : β = η * dq) (hα : α = ε * dp)
    (hD : (α - β) * D = (q - p) * rl) : η = ε ∧ D = ε * rl := by
  -- `α = β + (q - p) η = η d_p`
  have hαη : α = η * dp := by
    have : α * η = (β + (q - p) * η) * η := by linear_combination hlim - (q - p) * hη
    have hη0 : η ≠ 0 := fun h0 => by rw [h0, zero_mul] at hη; exact zero_ne_one hη
    have := mul_right_cancel₀ hη0 this
    rw [this, hβ, hd]; ring
  have hηε : η = ε := by
    have : (η - ε) * dp = 0 := by linear_combination -hαη + hα
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hdp0)
  refine ⟨hηε, ?_⟩
  have hab : α - β = ε * (q - p) := by rw [hα, hβ, hηε, hd]; ring
  rw [hab] at hD
  have : (q - p) * (ε * D) = (q - p) * rl := by linear_combination hD
  have h2 := mul_left_cancel₀ hpq this
  linear_combination ε * h2 - D * hε

end Field

/-- **`prop:clocks`, mixed/ordinary.**  A mixed source `δ_p f = 0` and an ordinary mate
`𝔇_q(β) f = 0` give the Hall zero `δ_{p+q} f = 0` at the sum horizon. -/
theorem mixed_ordinary_hall {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (β : ℚ) {f : SkewGluing.Lambda}
    (hδ : hallDer p f = 0) (hβ : clockDer q β f = 0) : hallDer (p + q) f = 0 :=
  annihilator_hall_clock hp hq β hδ hβ


end SkewRibbonPeriod.Response
