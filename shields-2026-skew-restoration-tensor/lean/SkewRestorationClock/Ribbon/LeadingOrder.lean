/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/LeadingOrder.lean (private-count and pole-threshold route for the ribbon private words)
import Mathlib
import SkewRestorationClock.Operators.Threshold

/-!
# Leading terms of a sum of products do not cancel

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `lem:threshold`): "At the minimum each minimizing split contributes
the product of its two leading coefficients.  No larger combined order is possible there ... In an
ordering of the residue field with each successive free letter above `b` positive and dominant over
earlier letters, all these products have sign `(-1)^k`.  Thus ties do not cancel."

The expansion at the pole coordinate is modeled by Laurent series over an ordered field `κ`
(`LaurentSeries κ`).  If `F_p` has pole order exactly `a_p` and leading coefficient of sign
`(-1)^{a_p}`, and `G_q` likewise with `b_q`, then the pole order of `∑_{p + q = d} F_p G_q` is
`max_{p + q = d} (a_p + b_q)` (`pole_order_sum_mul`).  This is the combinatorial shape of `hmax` of
`Ribbon.lem_threshold`; the analytic input left is the expansion of the coefficients of the two
readings with these orders and signs.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open HahnSeries Finset

variable {κ : Type*} [Field κ] [LinearOrder κ] [IsStrictOrderedRing κ]

/-- The sign condition: pole order exactly `a` and leading coefficient of sign `(-1)^a`. -/
def PoleSign (f : LaurentSeries κ) (a : ℕ) : Prop :=
  f ≠ 0 ∧ f.order = -(a : ℤ) ∧ 0 < (-1 : κ) ^ a * f.leadingCoeff

theorem PoleSign.mul {f g : LaurentSeries κ} {a b : ℕ} (hf : PoleSign f a) (hg : PoleSign g b) :
    (f * g).order = -((a + b : ℕ) : ℤ) ∧
      0 < (-1 : κ) ^ (a + b) * (f * g).leadingCoeff := by
  have hl : f.leadingCoeff * g.leadingCoeff ≠ 0 :=
    mul_ne_zero (leadingCoeff_ne_zero.mpr hf.1) (leadingCoeff_ne_zero.mpr hg.1)
  refine ⟨?_, ?_⟩
  · rw [order_mul_of_ne_zero hl, hf.2.1, hg.2.1]; push_cast; ring
  · rw [leadingCoeff_mul_of_ne_zero hl, _root_.pow_add]
    have := mul_pos hf.2.2 hg.2.2
    calc (0 : κ) < (-1) ^ a * f.leadingCoeff * ((-1) ^ b * g.leadingCoeff) := this
      _ = _ := by ring

/-- **The pole order of a sum of products is the maximum of the pole orders of the products.** -/
theorem pole_order_sum_mul (F G : ℕ → LaurentSeries κ) (a b : ℕ → ℕ)
    (hF : ∀ p, PoleSign (F p) (a p)) (hG : ∀ p, PoleSign (G p) (b p)) (d : ℕ) :
    (∑ p ∈ range (d + 1), F p * G (d - p)) ≠ 0 ∧
      (∑ p ∈ range (d + 1), F p * G (d - p)).order =
        -(((range (d + 1)).sup fun p => a p + b (d - p) : ℕ) : ℤ) := by
  classical
  set M := (range (d + 1)).sup fun p => a p + b (d - p) with hM
  set S := ∑ p ∈ range (d + 1), F p * G (d - p) with hS
  have hterm : ∀ p ∈ range (d + 1), (F p * G (d - p)).order = -((a p + b (d - p) : ℕ) : ℤ) ∧
      0 < (-1 : κ) ^ (a p + b (d - p)) * (F p * G (d - p)).leadingCoeff :=
    fun p _ => (hF p).mul (hG (d - p))
  have hle : ∀ p ∈ range (d + 1), a p + b (d - p) ≤ M := fun p hp =>
    Finset.le_sup (f := fun p => a p + b (d - p)) hp
  have hcoeff : ∀ i : ℤ, i < -(M : ℤ) → S.coeff i = 0 := by
    intro i hi
    rw [hS, coeff_sum]
    refine Finset.sum_eq_zero fun p hp => ?_
    refine coeff_eq_zero_of_lt_order ?_
    rw [(hterm p hp).1]
    have := hle p hp
    omega
  obtain ⟨p₀, hp₀, hp₀M⟩ := Finset.exists_mem_eq_sup (range (d + 1)) ⟨0, by simp⟩
    (fun p => a p + b (d - p))
  have hcM : S.coeff (-(M : ℤ)) =
      ∑ p ∈ (range (d + 1)).filter (fun p => a p + b (d - p) = M),
        (F p * G (d - p)).coeff (-(M : ℤ)) := by
    rw [hS, coeff_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp => ?_
    by_cases h : a p + b (d - p) = M
    · simp [h]
    · simp only [h, ite_false]
      refine coeff_eq_zero_of_lt_order ?_
      rw [(hterm p hp).1]
      have := hle p hp
      omega
  have hpos : 0 < (-1 : κ) ^ M * S.coeff (-(M : ℤ)) := by
    rw [hcM, Finset.mul_sum]
    refine Finset.sum_pos (fun p hp => ?_) ⟨p₀, Finset.mem_filter.mpr ⟨hp₀, hp₀M.symm⟩⟩
    have hp' := Finset.mem_filter.mp hp
    have h1 := hterm p hp'.1
    rw [hp'.2] at h1
    have : (F p * G (d - p)).coeff (-(M : ℤ)) = (F p * G (d - p)).leadingCoeff := by
      rw [leadingCoeff_eq, h1.1]
    rw [this]; exact h1.2
  have hne : S.coeff (-(M : ℤ)) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hpos; exact lt_irrefl _ hpos
  have hS0 : S ≠ 0 := fun h0 => hne (by rw [h0]; simp)
  refine ⟨hS0, le_antisymm (order_le_of_coeff_ne_zero hne) ?_⟩
  by_contra hlt
  push Not at hlt
  have := hcoeff _ hlt
  rw [← leadingCoeff_eq] at this
  exact leadingCoeff_ne_zero.mpr hS0 this

/-- **`hmax` of `Ribbon.lem_threshold` from the expansions at the pole coordinate.**  If the
coefficients `F_p`, `G_q` of the two readings have pole order `poleOrd q x p`, `poleOrd q' x' q` and
leading sign `(-1)^{poleOrd}`, the pole order of the coefficient of `z^d` of the product is the
maximum over the splits of the sums of the pole orders. -/
theorem hmax_of_poleSign (q q' : ℕ) (x x' : ℕ → ℕ) (F G : ℕ → LaurentSeries κ)
    (hF : ∀ p, PoleSign (F p) (SkewRestorationClock.Operators.poleOrd q x p))
    (hG : ∀ p, PoleSign (G p) (SkewRestorationClock.Operators.poleOrd q' x' p)) (d : ℕ) :
    (-(∑ p ∈ range (d + 1), F p * G (d - p)).order).toNat =
      (range (d + 1)).sup fun p => SkewRestorationClock.Operators.poleOrd q x p +
        SkewRestorationClock.Operators.poleOrd q' x' (d - p) := by
  have := (pole_order_sum_mul F G _ _ hF hG d).2
  rw [this]
  simp

end SkewRestorationClock.Ribbon
