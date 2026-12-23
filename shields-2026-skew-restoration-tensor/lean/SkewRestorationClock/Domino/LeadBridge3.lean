/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/LeadBridge3.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.LeadBridge2

/-!
# Periods of lists from their transforms

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`sec:lifts`, `lem:signed`, `lem:leading`): "The blue input list has least period `q`."

* `ftz_sub`, `ftz_injective`: the transform is injective on lists on `ℤ/pℤ`.
* `per_of_ftz`: if the transform of a `p`-periodic list is supported where `ζ^{u t} = 1`, the list
  has period `t`.
* `ftz_of_per`: conversely a period `t` forces `ζ^{u t} = 1` on the support.
* `sum_range_period`: the sum of a `q`-periodic list over `p = q m` terms is `m` times a period sum.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open PowerSeries

variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {p : ℕ} [NeZero p] {ζ : K'}

theorem ftz_sub (Fz Gz : ZMod p → K) (u : ZMod p) :
    ftz ζ (fun a => Fz a - Gz a) u = ftz ζ Fz u - ftz ζ Gz u := by
  unfold ftz
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sub]; ring

theorem ftz_injective (hζ : IsPrimitiveRoot ζ p) (hpK : (p : K') ≠ 0) {Fz Gz : ZMod p → K}
    (h : ∀ u, ftz ζ Fz u = ftz ζ Gz u) : Fz = Gz := by
  funext a
  have := ftz_eq_zero hζ hpK (fun a => Fz a - Gz a) (fun u => by rw [ftz_sub, h u, sub_self]) a
  exact sub_eq_zero.mp this

theorem chr_eq_one_iff (hζ : IsPrimitiveRoot ζ p) (x : ZMod p) : chr ζ x = 1 ↔ x = 0 := by
  unfold chr
  rw [hζ.pow_eq_one_iff_dvd]
  constructor
  · intro h
    have : x.val = 0 := by
      rcases h with ⟨k, hk⟩
      have := ZMod.val_lt x
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [h0] at hk; omega
      · have : p ≤ x.val := by rw [hk]; nlinarith
        omega
    exact (ZMod.val_eq_zero x).mp this
  · rintro rfl; simp

theorem per_iff {f : ℤ → K} (hf : ∀ y, f (y + p) = f y) (t : ℤ) :
    (∀ y, f (y + t) = f y) ↔
      ∀ a : ZMod p, f (((a + (t : ZMod p)).val : ℕ) : ℤ) = f ((a.val : ℕ) : ℤ) := by
  have hcast : ∀ a : ZMod p, (((a.val : ℕ) : ℤ) : ZMod p) = a := fun a => by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  constructor
  · intro h a
    have := h ((a.val : ℕ) : ℤ)
    rw [per_zmod hf (((a.val : ℕ) : ℤ) + t)] at this
    rw [show ((((a.val : ℕ) : ℤ) + t : ℤ) : ZMod p) = a + (t : ZMod p) by
      push_cast; rw [ZMod.natCast_zmod_val]] at this
    exact this
  · intro h y
    rw [per_zmod hf (y + t), per_zmod hf y]
    have := h (y : ZMod p)
    rw [show (((y + t : ℤ) : ZMod p)) = (y : ZMod p) + (t : ZMod p) by push_cast; ring]
    exact this

theorem per_of_ftz (hζ : IsPrimitiveRoot ζ p) (hpK : (p : K') ≠ 0) {f : ℤ → K}
    (hf : ∀ y, f (y + p) = f y) (t : ℤ)
    (h : ∀ u, ftz ζ (fun a : ZMod p => f ((a.val : ℕ) : ℤ)) u ≠ 0 → u * (t : ZMod p) = 0) :
    ∀ y, f (y + t) = f y := by
  rw [per_iff hf]
  intro a
  have key : (fun a : ZMod p => f (((a + (t : ZMod p)).val : ℕ) : ℤ)) =
      fun a : ZMod p => f ((a.val : ℕ) : ℤ) := by
    refine ftz_injective hζ hpK (fun u => ?_)
    have hs := ftz_shift hζ.pow_eq_one (fun a : ZMod p => f ((a.val : ℕ) : ℤ)) (t : ZMod p) u
    change ftz ζ (fun a : ZMod p => (fun a => f ((a.val : ℕ) : ℤ)) (a + (t : ZMod p))) u = _
    rw [hs]
    by_cases h0 : ftz ζ (fun a : ZMod p => f ((a.val : ℕ) : ℤ)) u = 0
    · rw [h0, mul_zero]
    · rw [h u h0, neg_zero, chr_zero, one_mul]
  exact congrFun key a

theorem ftz_of_per (hζ : IsPrimitiveRoot ζ p) {f : ℤ → K} (hf : ∀ y, f (y + p) = f y) (t : ℤ)
    (hft : ∀ y, f (y + t) = f y) (u : ZMod p)
    (hu : ftz ζ (fun a : ZMod p => f ((a.val : ℕ) : ℤ)) u ≠ 0) : u * (t : ZMod p) = 0 := by
  have key := (per_iff hf t).mp hft
  have hs := ftz_shift hζ.pow_eq_one (fun a : ZMod p => f ((a.val : ℕ) : ℤ)) (t : ZMod p) u
  have e : (fun a : ZMod p => (fun a => f ((a.val : ℕ) : ℤ)) (a + (t : ZMod p))) =
      fun a : ZMod p => f ((a.val : ℕ) : ℤ) := funext key
  rw [e] at hs
  have h1 : (chr ζ (-(u * (t : ZMod p))) - 1) * ftz ζ (fun a : ZMod p => f ((a.val : ℕ) : ℤ)) u = 0 := by
    linear_combination (-1 : K') * hs
  have h2 := (mul_eq_zero.mp h1).resolve_right hu
  have h3 : chr ζ (-(u * (t : ZMod p))) = 1 := sub_eq_zero.mp h2
  have := (chr_eq_one_iff hζ _).mp h3
  simpa using this

theorem sum_range_period {M : Type*} [AddCommMonoid M] (f : ℕ → M) (q m : ℕ)
    (hf : ∀ n, f (n + q) = f n) : ∑ n ∈ Finset.range (q * m), f n = m • ∑ d ∈ Finset.range q, f d := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, succ_nsmul]
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    have : ∀ k, f (q * k + d) = f d := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk => rw [show q * (k + 1) + d = (q * k + d) + q by ring, hf, ihk]
    exact this m

end SkewRestorationClock.Domino
