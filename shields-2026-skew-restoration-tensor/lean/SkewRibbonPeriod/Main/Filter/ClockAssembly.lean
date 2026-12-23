-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/Filter/ClockAssembly.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/Filter/ClockAssembly.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/Filter/ClockAssembly.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Response.ClockAlgebra

/-!
# The scalar assembly of the clock compatibility

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `lem:boolean`, `prop:clocks`, `eq:cap-high`, `eq:clock-infinity`,
`eq:complementary`).

* `boolean_state_of_clock`: at the actual clock `λ = a + σ - τ > 0`, `eq:clock-infinity` leaves
  only the Boolean state `e_R = e_L = 0` (`σ` not an added upper column, `τ` not an added lower
  row of the `q`-returns).
* `complementary_of_high`: if the shared-high polynomial is `D = w (1 - T_R - T_L)` with `w`
  invertible and `D = ε w`, `ε = 1`, then `T_R + T_L = 0` (`eq:complementary`).
* `clocks_assembly`: from the sum-horizon relation `(α - β) D = (q - p) r l`, the coherent limit
  `η` of `D / (r l)`, and the weighted cap limits `β = η d_q`, `α = ε d_p` (`clocks_common_sign`),
  the common sign `η = ε` and `D = ε r l`; with the positive clock `ε = 1` this is
  `T_R + T_L = 0`.

**Differs from the paper's route.**  The limits `e_R`, `e_L`, `η` and the high equations enter as
hypotheses on field elements; their derivation from the cap setups is `lem:boolean`.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

section Field

variable {K : Type*} [Field K]

/-- **The Boolean state at the actual clock.**  If the clock equals `a + σ - τ ≠ 0` and
`λ (1 - e_R - e_L) = a + σ - τ` with `e_R, e_L ∈ {0, 1}`, then `e_R = e_L = 0`. -/
theorem boolean_state_of_clock {a σ τ lam eR eL : K} [CharZero K] (hpos : a + σ - τ ≠ 0)
    (hlam : lam = a + σ - τ) (hR : eR = 0 ∨ eR = 1) (hL : eL = 0 ∨ eL = 1)
    (h : lam * (1 - eR - eL) = a + σ - τ) : eR = 0 ∧ eL = 0 := by
  rw [hlam] at h
  have h1 : 1 - eR - eL = 1 := by
    have := mul_left_cancel₀ hpos (h.trans (mul_one _).symm)
    exact this
  rcases hR with rfl | rfl <;> rcases hL with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · norm_num at h1
  · norm_num at h1
  · norm_num at h1

/-- **`eq:complementary` from the high identity.**  `D = w (1 - T_R - T_L)` and `D = w` with `w`
invertible give `T_R + T_L = 0`. -/
theorem complementary_of_high {D w TR TL : K} (hw : w ≠ 0) (hD : D = w * (1 - TR - TL))
    (hDw : D = w) : TR + TL = 0 := by
  have : w * (TR + TL) = 0 := by linear_combination hD - hDw
  exact (mul_eq_zero.mp this).resolve_left hw

/-- **`prop:clocks`, the scalar assembly.**  The sum-horizon relation, the coherent limit `η` of
`D / (r l)` and the weighted limits give the common sign and `D = ε r l`; with the positive clock
`ε = 1` and `D = (r l)(1 - T_R - T_L)`, the complementary response `T_R + T_L = 0`. -/
theorem clocks_assembly {p q α β D rl η ε dp dq TR TL : K} (hpq : q - p ≠ 0) (hrl : rl ≠ 0)
    (hη : η * η = 1) (hε : ε * ε = 1) (hε1 : ε = 1) (hdp0 : dp ≠ 0) (hd : dp = dq + (q - p))
    (hlim : (α - β) * η = q - p) (hβ : β = η * dq) (hα : α = ε * dp)
    (hD : (α - β) * D = (q - p) * rl) (hDT : D = rl * (1 - TR - TL)) : TR + TL = 0 := by
  obtain ⟨-, hDε⟩ := clocks_common_sign hpq hη hε hdp0 hd hlim hβ hα hD
  exact complementary_of_high hrl hDT (by rw [hDε, hε1, one_mul])

end Field

end SkewRibbonPeriod.Response
