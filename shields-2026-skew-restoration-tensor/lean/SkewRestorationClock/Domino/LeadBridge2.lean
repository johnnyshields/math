/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/LeadBridge2.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.LeadBridge1

/-!
# The transform of the periodic part of the leading level

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`sec:lifts`, `lem:signed`; `sec:shifts`, `eq:split-leading`).

`ftz_alpha`: for `α(r) = p⁻¹ Σ_{v ∈ G} F(v) ζ^{-r v}` (`sumIn`), the transform of the list
`c ↦ α(c - h)` is `ζ^{u h} F(u)` for `u ∈ G` and `0` otherwise.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open PowerSeries

variable {K' : Type*} [Field K'] {p : ℕ} [NeZero p] {ζ : K'}

theorem sum_chr_eps (hζ : IsPrimitiveRoot ζ p) (h : ℕ) (u v : ZMod p) :
    ∑ c : ZMod p, eps ζ (-((c.val : ℤ) - h)) v * ζ ^ (u.val * c.val) =
      if u = v then (p : K') * ζ ^ (h * v.val) else 0 := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hp.ne'
  rw [sum_zmod_eq_sum_range]
  have hterm : ∀ n ∈ Finset.range p, eps ζ (-(((n : ZMod p).val : ℤ) - h)) v *
      ζ ^ (u.val * (n : ZMod p).val) = ζ ^ ((h : ℤ) * v.val) * ζ ^ (((u.val : ℤ) - v.val) * (n : ℤ)) := by
    intro n hn
    have hv : ((n : ZMod p)).val = n := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hn)]
    rw [hv]
    unfold eps
    rw [← zpow_natCast ζ (u.val * n), ← zpow_add₀ hζ0, ← zpow_add₀ hζ0]
    congr 1
    push_cast; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, geom_zpow hζ]
  by_cases huv : u = v
  · subst huv
    rw [sub_self, if_pos (dvd_zero _), if_pos rfl, ← zpow_natCast, mul_comm]
    congr 2
  · have : ¬ (p : ℤ) ∣ (u.val : ℤ) - v.val := by
      intro hd
      apply huv
      have h1 := Int.eq_zero_of_abs_lt_dvd hd (by
        have := ZMod.val_lt u; have := ZMod.val_lt v
        rw [abs_lt]; constructor <;> omega)
      have : u.val = v.val := by omega
      exact ZMod.val_injective p this
    rw [if_neg this, if_neg huv, mul_zero]

open Classical in
theorem ftz_alpha (hζ : IsPrimitiveRoot ζ p) (hpK : (p : K') ≠ 0) (F : ZMod p → K')
    (G : AddSubgroup (ZMod p)) (h : ℕ) (u : ZMod p) :
    ∑ c : ZMod p, ((p : K')⁻¹ * sumIn ζ F G ((c.val : ℤ) - h)) * ζ ^ (u.val * c.val) =
      ζ ^ (h * u.val) * (if u ∈ G then F u else 0) := by
  classical
  unfold sumIn
  have : ∀ c : ZMod p, ((p : K')⁻¹ * ∑ v : ZMod p, if v ∈ G then F v * eps ζ (-((c.val : ℤ) - h)) v else 0) *
      ζ ^ (u.val * c.val) =
      (p : K')⁻¹ * ∑ v : ZMod p, (if v ∈ G then F v * (eps ζ (-((c.val : ℤ) - h)) v * ζ ^ (u.val * c.val)) else 0) := by
    intro c
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ G <;> simp [hv, mul_assoc]
  rw [Finset.sum_congr rfl fun c _ => this c, ← Finset.mul_sum, Finset.sum_comm]
  have hv : ∀ v : ZMod p, ∑ c : ZMod p, (if v ∈ G then F v * (eps ζ (-((c.val : ℤ) - h)) v *
      ζ ^ (u.val * c.val)) else 0) = if v ∈ G then F v * (if u = v then (p : K') * ζ ^ (h * v.val) else 0) else 0 := by
    intro v
    by_cases hvG : v ∈ G
    · simp only [hvG, if_true]
      rw [← Finset.mul_sum, sum_chr_eps hζ h u v]
    · simp [hvG]
  rw [Finset.sum_congr rfl fun v _ => hv v]
  rw [Finset.sum_eq_single u]
  · by_cases huG : u ∈ G
    · rw [if_pos huG, if_pos rfl, if_pos huG]
      have hp0 : (p : K') ≠ 0 := hpK
      field_simp
    · rw [if_neg huG, if_neg huG, mul_zero, mul_zero]
  · intro v _ hvu
    by_cases hvG : v ∈ G
    · rw [if_pos hvG, if_neg (Ne.symm hvu), mul_zero]
    · rw [if_neg hvG]
  · intro h; exact absurd (Finset.mem_univ u) h

end SkewRestorationClock.Domino
