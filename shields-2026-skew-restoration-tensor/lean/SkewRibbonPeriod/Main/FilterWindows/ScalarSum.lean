-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/ScalarSum.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/ScalarSum.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/ScalarSum.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.Filter.CapHighScalar
import SkewRibbonPeriod.Response.AnnihilatorCompat

/-!
# The scalar high equations are the complementary response

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `prop:clocks`, `eq:complementary`, `eq:cap-high`).

`ScalarHigh a b` quantifies existentially over its eleven scalars, and all of them but `a`, `b` are
free to choose: `scalarHigh_iff` shows it is equivalent to `a + b = 0`.  The content of discharging
it is therefore `eq:complementary` itself, and `sum_zero_of_horizon_pair` isolates the algebra of
the paper's proof: the difference of the cap-high equations at the horizons `q` and `p + q` (with
equal low data and the sum-horizon clock `γ = (p α - q β) / (p - q)`) is
`p + (γ - β)(1 - a - b) = 0`, so `(α - β)(1 - a - b) = q - p` is a rational constant, and a
constant that is `O(ν⁻¹)` (the Boolean limit `e_R = e_L = 0` at the positive clock) vanishes.

**Differs from the paper's route.**  The witnesses of `ScalarHigh` are not the clocks of the
comparison: only the conclusion `a + b = 0` carries content.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open HahnSeries

/-- **`ScalarHigh` is `a + b = 0`.** -/
theorem scalarHigh_iff {a b : HahnSeries ℤ LamK} : ScalarHigh a b ↔ a + b = 0 := by
  constructor
  · exact scalarHigh_sum_zero
  · intro h
    have hb : 1 - a - b = 1 := by rw [sub_sub, h, sub_zero]
    have h1 : (1 : HahnSeries ℤ LamK) ≠ 0 := one_ne_zero
    have hm1 : (-1 : HahnSeries ℤ LamK) ≠ 0 := neg_ne_zero.mpr h1
    refine ⟨1, 0, -1, 0, -1, 1 - a - b, 1, 1, 1, -1, 0, ?_⟩
    refine ⟨by simpa using hm1, h1, by simpa using h1, h1, by ring, by ring, rfl, hm1, by ring,
      by ring, by ring, by ring, by ring, ?_, by ring⟩
    rw [hb]; ring

/-- The ring map of the rationals into the Laurent series. -/
noncomputable def ratHS : ℚ →+* HahnSeries ℤ LamK :=
  HahnSeries.C.comp (algebraMap ℚ LamK)

theorem ratCast_eq (r : ℚ) : (r : HahnSeries ℤ LamK) = ratHS r := by
  have := map_ratCast ratHS r
  simpa using this.symm

/-- The constant coefficient of a rational. -/
theorem coeff_zero_ratHS (r : ℚ) : (ratHS r).coeff 0 = algebraMap ℚ LamK r := by
  unfold ratHS
  rw [RingHom.comp_apply, HahnSeries.C_apply, coeff_single_same]

/-- **The algebra of `prop:clocks`.**  If the difference of the cap-high equations at the horizons
`q` and `p + q` is `p + (γ - β)(1 - a - b) = 0` with the sum-horizon clock
`γ (p - q) = p α - q β`, and `a + b = O(ν⁻¹)`, then `a + b = 0`. -/
theorem sum_zero_of_horizon_pair {a b : HahnSeries ℤ LamK} {p q α β γ : ℚ} (hp : p ≠ 0)
    (hpq : p - q ≠ 0) (hγ : γ * (p - q) = p * α - q * β)
    (hE : (p : HahnSeries ℤ LamK) + ((γ : HahnSeries ℤ LamK) - (β : HahnSeries ℤ LamK)) *
      (1 - a - b) = 0) (hsmall : Small 1 (a + b)) : a + b = 0 := by
  simp only [ratCast_eq] at hE
  set X : HahnSeries ℤ LamK := 1 - a - b with hX
  have hγβ : ratHS ((γ - β) * (p - q)) = ratHS (p * (α - β)) := by
    congr 1; linear_combination hγ
  simp only [map_mul, map_sub] at hγβ
  have hE2 : ratHS p * ((ratHS p - ratHS q) + (ratHS α - ratHS β) * X) = 0 := by
    linear_combination (ratHS p - ratHS q) * hE - X * hγβ
  have hp' : ratHS p ≠ 0 := fun h => hp (ratHS.injective (by rw [h, map_zero]))
  have hE3 := (mul_eq_zero.mp hE2).resolve_left hp'
  have hαβ : α - β ≠ 0 := by
    intro h0
    have h1 : ratHS α - ratHS β = 0 := by rw [← map_sub, h0, map_zero]
    rw [h1, zero_mul, add_zero, ← map_sub] at hE3
    exact hpq (ratHS.injective (by rw [hE3, map_zero]))
  have hαβ' : ratHS α - ratHS β ≠ 0 := by
    rw [← map_sub]; exact fun h => hαβ (ratHS.injective (by rw [h, map_zero]))
  set κ : ℚ := (q - p) / (α - β) with hκ
  have hκm : ratHS (α - β) * ratHS κ = ratHS q - ratHS p := by
    rw [← map_mul, ← map_sub]
    congr 1
    rw [hκ]; field_simp
  have hconst : X = ratHS κ := by
    apply mul_left_cancel₀ hαβ'
    rw [map_sub] at hκm
    linear_combination hE3 - hκm
  have h0 := hsmall 0 (by norm_num)
  have hab : a + b = ratHS (1 - κ) := by
    rw [map_sub, map_one, ← hconst, hX]; ring
  rw [hab, coeff_zero_ratHS] at h0
  have hk1 : (1 - κ : ℚ) = 0 := by
    have : algebraMap ℚ LamK (1 - κ) = 0 := h0
    exact (map_eq_zero_iff _ (algebraMap ℚ LamK).injective).mp this
  rw [hab, hk1, map_zero]

/-- **The sum-horizon clock** (`prop:clocks`).  If `f` is annihilated by `𝔇_p(α)` and `𝔇_q(β)`,
`p ≠ q`, then `𝔇_{p+q}(γ) f = 0` with `γ (p - q) = p α - q β`. -/
theorem clockDer_sum_horizon {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) {α β γ : ℚ}
    (hγ : γ * ((p : ℚ) - q) = p * α - q * β) {f : SkewGluing.Lambda}
    (hα : clockDer p α f = 0) (hβ : clockDer q β f = 0) : clockDer (p + q) γ f = 0 := by
  have h := annihilator_clock_clock hp hq α β hα hβ
  have hne : ((p : ℚ) - q) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hpq)
  have e : clockDer (p + q) γ f = weightDer (p + q) f - γ • hallDer (p + q) f := by
    unfold clockDer; rw [Derivation.sub_apply, Derivation.smul_apply]
  rw [e]
  have h2 : ((p : ℚ) - q) • (weightDer (p + q) f - γ • hallDer (p + q) f) = 0 := by
    rw [smul_sub, smul_smul, mul_comm, hγ, ← h]
    rw [sub_eq_add_neg, ← neg_smul]
    congr 2; ring
  exact (smul_eq_zero.mp h2).resolve_left hne

end SkewRibbonPeriod.Response
