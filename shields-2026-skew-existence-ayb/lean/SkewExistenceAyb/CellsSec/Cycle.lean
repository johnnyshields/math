/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# The leading cycle and the largest pitch

The divisibility `g ∣ f` between the least period `g` of the leading cycle and the largest pitch
`f`, in the paragraph on the largest pitch of `sec:centers` and in the proof of
`lem:narrow-reference`.  The increments `B (x + f) = B x` supplied by the raw rows are
hypotheses; these statements are the cycle arithmetic that turns them into the divisibility.
-/

namespace SkewExistenceAyb.CellsSec

open Finset

variable {G K : Type*} [AddCommGroup G]

/-- `B` has no nonzero period: the leading cycle has least period equal to the order of its
group. -/
def Primitive (B : G → K) : Prop := ∀ s, (∀ x, B (x + s) = B x) → s = 0

/-- **The centered omission.**  If `B` is odd about zero and the step by `s` preserves `B` except
possibly at `0` and `-s`, then it preserves `B` everywhere: the two omitted increments agree by
oddness and vanish by summing around the cycle. -/
theorem step_of_centered [Finite G] [Field K] [CharZero K] (B : G → K) (hodd : ∀ x, B (-x) = -B x)
    (s : G) (h : ∀ x, x ≠ 0 → x ≠ -s → B (x + s) = B x) : ∀ x, B (x + s) = B x := by
  classical
  have := Fintype.ofFinite G
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  have h0 : B 0 = 0 := by
    have := hodd 0
    rw [neg_zero] at this
    exact CharZero.eq_neg_self_iff.mp this
  have hne : (0 : G) ≠ -s := fun e => hs (neg_eq_zero.mp e.symm)
  have hsum : ∑ x, (B (x + s) - B x) = 0 := by
    have e : ∑ x, B (x + s) = ∑ x, B x := Equiv.sum_comp (Equiv.addRight s) B
    rw [sum_sub_distrib, e, sub_self]
  have hsplit : ∑ x, (B (x + s) - B x) = ∑ x ∈ {0, -s}, (B (x + s) - B x) := by
    refine (sum_subset (subset_univ _) fun x _ hx => ?_).symm
    simp only [mem_insert, mem_singleton, not_or] at hx
    rw [h x hx.1 hx.2, sub_self]
  rw [hsplit, sum_pair hne, zero_add, neg_add_cancel, h0, hodd, sub_zero, zero_sub,
    neg_neg] at hsum
  have hBs : B s = 0 := by
    have : (2 : K) * B s = 0 := by rw [two_mul]; exact hsum
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  intro x
  by_cases hx0 : x = 0
  · subst hx0; rw [zero_add, hBs, h0]
  by_cases hx1 : x = -s
  · subst hx1; rw [neg_add_cancel, hodd, hBs, h0, neg_zero]
  exact h x hx0 hx1

/-- The centered case of `g ∣ f`: the image of `f` in the cycle is zero. -/
theorem eq_zero_of_centered [Finite G] [Field K] [CharZero K] {B : G → K} (hB : Primitive B)
    (hodd : ∀ x, B (-x) = -B x) {s : G}
    (h : ∀ x, x ≠ 0 → x ≠ -s → B (x + s) = B x) : s = 0 :=
  hB s (step_of_centered B hodd s h)

/-- **Reflection restores the remaining steps.**  Let `B` be odd about `κ`, `π` a homomorphism
and `s ∈ ker π`.  If the step by `s` preserves `B` off `ker π` and `κ ∉ ker π`, then it
preserves `B` everywhere. -/
theorem step_of_reflection {D : Type*} [AddCommGroup D] [AddGroup K] (B : G → K) (π : G →+ D)
    (κ s : G) (hodd : ∀ x, B (κ - x) = -B x) (hs : π s = 0) (hκ : π κ ≠ 0)
    (h : ∀ x, π x ≠ 0 → B (x + s) = B x) : ∀ x, B (x + s) = B x := by
  intro x
  by_cases hx : π x ≠ 0
  · exact h x hx
  rw [not_not] at hx
  have hy : π (κ - x - s) ≠ 0 := by
    rwa [map_sub, map_sub, hx, hs, sub_zero, sub_zero]
  have e := h _ hy
  rw [show κ - x - s + s = κ - x by abel, show κ - x - s = κ - (x + s) by abel, hodd,
    hodd] at e
  exact (neg_injective e).symm

/-- **The proper divisor.**  With a nonzero step `s ∈ ker π` preserving a primitive `B` off
`ker π`, the center `κ` lies in `ker π` and `B` does not vanish on `ker π`: there is a nonzero
sampled level. -/
theorem sampled_level {D : Type*} [AddCommGroup D] [AddGroup K] {B : G → K}
    (hB : Primitive B) (π : G →+ D) (κ s : G) (hodd : ∀ x, B (κ - x) = -B x) (hs : π s = 0)
    (hs0 : s ≠ 0) (h : ∀ x, π x ≠ 0 → B (x + s) = B x) :
    π κ = 0 ∧ ∃ z, π z = 0 ∧ B z ≠ 0 := by
  constructor
  · by_contra hκ
    exact hs0 (hB s (step_of_reflection B π κ s hodd hs hκ h))
  · by_contra hz
    push Not at hz
    refine hs0 (hB s fun x => ?_)
    by_cases hx : π x = 0
    · rw [hz x hx, hz (x + s) (by rw [map_add, hx, hs, add_zero])]
    · exact h x hx

/-- **The blank block of the leading cycle** (`sec:cells`, the lists before
`lem:physical-window`; `lem:narrow-reference`).  A primitive cycle modulo `g > 1`, odd about
`ρ - ε` and vanishing on the whole block `[-ε, ρ]`, has `g ≥ ρ + ε + 3`. -/
theorem blank_bound [Field K] [CharZero K] {g ρ ε : ℕ} (hg : 1 < g) {B : ZMod g → K}
    (hB : Primitive B) (hodd : ∀ x, B (((ρ : ℤ) - ε : ℤ) - x) = -B x)
    (hblank : ∀ j : ℤ, -(ε : ℤ) ≤ j → j ≤ ρ → B j = 0) : ρ + ε + 3 ≤ g := by
  have : NeZero g := ⟨by omega⟩
  have : Fact (1 < g) := ⟨hg⟩
  obtain ⟨x, hx⟩ : ∃ x, B x ≠ 0 := by
    by_contra h
    push Not at h
    exact one_ne_zero (hB 1 fun x => by rw [h, h])
  -- a nonzero value sits past the blank block
  have far : ∀ z : ZMod g, B z ≠ 0 → ρ + ε + 1 ≤ (z + (ε : ZMod g)).val := by
    intro z hz
    by_contra h
    refine hz ?_
    have e : (((z + (ε : ZMod g)).val : ℤ) - ε : ℤ) = z := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
    rw [← e]
    exact hblank _ (by omega) (by omega)
  by_contra hlt
  set y : ZMod g := (((ρ : ℤ) - ε : ℤ) : ZMod g) - x with hy
  have hBy : B y ≠ 0 := by rw [hy, hodd]; exact neg_ne_zero.mpr hx
  have h1 := far x hx
  have h2 := far y hBy
  have h3 := ZMod.val_lt (x + (ε : ZMod g))
  have h4 := ZMod.val_lt (y + (ε : ZMod g))
  have e : x = y := add_right_cancel (ZMod.val_injective g
    (show (x + (ε : ZMod g)).val = (y + (ε : ZMod g)).val by omega))
  have h5 : B x = -B x := by
    conv_lhs => rw [e, hy, hodd]
  exact hx (CharZero.eq_neg_self_iff.mp h5)

/-! ## Non-vacuity -/

/-- The odd list `0, 1, -1` on `ℤ/3`. -/
def oddThree : ZMod 3 → ℚ := ![0, 1, -1]

/-- `oddThree` is primitive and odd, so the hypotheses on the cycle are satisfiable. -/
theorem oddThree_spec : Primitive oddThree ∧ ∀ x, oddThree (-x) = -oddThree x := by
  unfold Primitive oddThree
  refine ⟨fun s h => ?_, fun x => ?_⟩
  · have h0 := h 0
    rw [zero_add] at h0
    fin_cases s
    · rfl
    · exact absurd h0 (by simp)
    · exact absurd h0 (by simp)
  · fin_cases x
    · change (0 : ℚ) = -0
      norm_num
    · change (-1 : ℚ) = -1
      rfl
    · change (1 : ℚ) = -(-1)
      norm_num

/-- The hypotheses of `blank_bound` hold, with equality, for `oddThree` at `ρ = ε = 0`. -/
theorem blank_witness : 0 + 0 + 3 ≤ 3 :=
  blank_bound (B := oddThree) (by norm_num) oddThree_spec.1
    (ρ := 0) (ε := 0) (fun x => by
      rw [show (((0 : ℕ) : ℤ) - (0 : ℕ) : ℤ) = 0 by norm_num, Int.cast_zero, zero_sub]
      exact oddThree_spec.2 x)
    (fun j h1 h2 => by
      have : j = 0 := by omega
      subst this
      rw [Int.cast_zero]
      rfl)

/-- A list on `ℤ/6`, odd about `3`, whose step by `3` preserves it off the multiples of `3`. -/
def sampledSix : ZMod 6 → ℚ := ![2, 1, -1, -2, 1, -1]

/-- The hypotheses of `sampled_level` are satisfiable: `π` the reduction `ℤ/6 → ℤ/3`, `κ = s =
3`. -/
theorem sampledSix_spec : ∃ π : ZMod 6 →+ ZMod 3, Primitive sampledSix ∧
    (∀ x, sampledSix (3 - x) = -sampledSix x) ∧ π 3 = 0 ∧ (3 : ZMod 6) ≠ 0 ∧
    ∀ x, π x ≠ 0 → sampledSix (x + 3) = sampledSix x := by
  refine ⟨(ZMod.castHom (by norm_num : 3 ∣ 6) (ZMod 3)).toAddMonoidHom, fun s h => ?_,
    fun x => ?_, by decide, by decide, fun x hx => ?_⟩
  · have h0 := h 0
    rw [zero_add] at h0
    fin_cases s
    · rfl
    all_goals
      revert h0
      unfold sampledSix
      intro h0
      norm_num at h0
  · fin_cases x
    · change (-2 : ℚ) = -2
      rfl
    · change (-1 : ℚ) = -1
      rfl
    · change (1 : ℚ) = -(-1)
      norm_num
    · change (2 : ℚ) = -(-2)
      norm_num
    · change (-1 : ℚ) = -1
      rfl
    · change (1 : ℚ) = -(-1)
      norm_num
  · fin_cases x
    · exact absurd rfl hx
    · rfl
    · rfl
    · exact absurd (by rfl) hx
    · rfl
    · rfl

end SkewExistenceAyb.CellsSec
