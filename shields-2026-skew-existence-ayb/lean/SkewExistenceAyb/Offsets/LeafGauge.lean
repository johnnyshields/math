/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# The gauges of a leaf at the least step

`lem:two-offsets`, `d = b` and `H = 0`: a leaf of width `b + c` has its gauges equal to one
through `c`.  The input is `eq:shorter-gauge` at the offsets `w ≤ c`, with a translation `a`
preserving the lists, and a leading list on `ℤ/b` of least period `b`, blank on `[-c, c]`.
-/

namespace SkewExistenceAyb.Offsets

open Finset

variable {b : ℕ} [NeZero b] {K : Type*} [Field K]

/-- **A moved nonzero value with room.**  A list of least period `b`, blank on `[-c, c]`, has for
each `0 < s ≤ c` a nonzero value moved by `s`, at a representative `j` with `c < j` and
`j + c < b`. -/
theorem exists_moved_value (B : ZMod b → K) {c s : ℕ} (b1 : 1 < b) (s0 : 0 < s) (sc : s ≤ c)
    (blank : ∀ i : ℤ, -(c : ℤ) ≤ i → i ≤ c → B i = 0)
    (least : ∀ p : ZMod b, (∀ i, B (p + i) = B i) → p = 0) :
    ∃ j : ℕ, c < j ∧ j + c < b ∧ B j ≠ 0 ∧ B ((j + s : ℕ) : ZMod b) ≠ B j := by
  have b0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have zero : B 0 = 0 := by simpa using blank 0 (by omega) (by omega)
  have sb : s < b := by
    by_contra h
    have : ∀ x : ZMod b, B x = 0 := fun x => by
      have := blank x.val (by omega) (by have := ZMod.val_lt x; omega)
      rwa [Int.cast_natCast, ZMod.natCast_zmod_val] at this
    have h1 : (1 : ZMod b) = 0 := least 1 fun i => by rw [this, this]
    have : Fact (1 < b) := ⟨b1⟩
    exact one_ne_zero h1
  have moved : ∃ x : ZMod b, B x ≠ 0 ∧ B (x + s) ≠ B x := by
    by_contra h
    push Not at h
    have inv : ∀ x : ZMod b, B x ≠ 0 → B (x + s) = B x := h
    have period : ∀ x : ZMod b, B (x + s) = B x := by
      intro x
      by_cases hx : B x = 0
      swap
      · exact inv x hx
      by_contra hne
      rw [hx] at hne
      set v := B (x + s) with hv
      set Z : Set (ZMod b) := {y | B y = v} with hZ
      have maps : Set.MapsTo (fun y => y + (s : ZMod b)) Z Z := fun y hy => by
        have hy' : B y ≠ 0 := by rw [show B y = v from hy]; exact hne
        exact (inv y hy').trans hy
      have onto : Set.SurjOn (fun y => y + (s : ZMod b)) Z Z :=
        (((Set.toFinite Z).injOn_iff_bijOn_of_mapsTo maps).1
          (add_left_injective (s : ZMod b)).injOn).surjOn
      obtain ⟨y, hy, e⟩ := onto (show x + (s : ZMod b) ∈ Z from rfl)
      have : y = x := add_left_injective (s : ZMod b) e
      rw [this] at hy
      exact hne (hy.symm.trans hx)
    have h0 : (s : ZMod b) = 0 := least s fun i => by rw [add_comm]; exact period i
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact absurd (Nat.le_of_dvd s0 h0) (not_le.2 sb)
  obtain ⟨x, hx, hm⟩ := moved
  have xb := ZMod.val_lt x
  have ex : ((x.val : ℕ) : ZMod b) = x := ZMod.natCast_zmod_val x
  have low : c < x.val := by
    by_contra h
    refine hx ?_
    have := blank x.val (by omega) (by omega)
    rwa [Int.cast_natCast, ex] at this
  have high : x.val + c < b := by
    by_contra h
    refine hx ?_
    have := blank ((x.val : ℤ) - b) (by omega) (by omega)
    rwa [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ex, ZMod.natCast_self,
      sub_zero] at this
  refine ⟨x.val, low, high, by rwa [ex], ?_⟩
  rwa [Nat.cast_add, ex]

/-- **The leaf gauges through `c`** (`lem:two-offsets`, `d = b`, `H = 0`).  `gauge` is
`eq:shorter-gauge` at the offsets `w ≤ c`, `per` the alignment of the lists under the translation
`a`, and `ν` the ratio of the two units, with `ν 0 = 1`. -/
theorem leaf_gauge (f : ℕ → ZMod b → K) (ν : ℕ → K) (a : ZMod b) {c : ℕ} (b1 : 1 < b)
    (ν0 : ν 0 = 1)
    (blank : ∀ i : ℤ, -(c : ℤ) ≤ i → i ≤ c → f 0 i = 0)
    (least : ∀ p : ZMod b, (∀ i, f 0 (p + i) = f 0 i) → p = 0)
    (per : ∀ w ≤ c, ∀ x, f w (a + x) = f w x)
    (gauge : ∀ w ≤ c, ∀ j : ℕ, 1 ≤ j → j ≤ b →
      ∑ s ∈ range (w + 1),
        ν s * (f (w - s) (a + ((j + w : ℕ) : ZMod b)) - f (w - s) ((j + w - s : ℕ) : ZMod b))
          = 0) :
    ∀ s, 0 < s → s ≤ c → ν s = 0 := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro s0 sc
    obtain ⟨j, j1, j2, -, hm⟩ := exists_moved_value (f 0) b1 s0 sc blank least
    have eq := gauge s sc j (by omega) (by omega)
    rw [sum_range_succ, sum_eq_single 0] at eq
    rotate_left
    · intro i hi i0
      have hi' := mem_range.1 hi
      rw [ih i hi' (Nat.pos_of_ne_zero i0) (by omega), zero_mul]
    · exact fun h => absurd (mem_range.2 s0) h
    simp only [ν0, one_mul, Nat.sub_zero, Nat.sub_self, Nat.add_sub_cancel] at eq
    rw [per s sc, sub_self, zero_add, per 0 (by omega)] at eq
    exact (mul_eq_zero.1 eq).resolve_right (sub_ne_zero.2 hm)

/-- **Non-vacuity**: `b = 5`, `c = 1`, a nonzero odd list, `ν = δ₀`. -/
theorem leaf_gauge_witness :
    ∃ (f : ℕ → ZMod 5 → ℚ) (ν : ℕ → ℚ), ν 0 = 1 ∧
      (∀ i : ℤ, -((1 : ℕ) : ℤ) ≤ i → i ≤ (1 : ℕ) → f 0 i = 0) ∧
      (∀ p : ZMod 5, (∀ i, f 0 (p + i) = f 0 i) → p = 0) ∧
      (∀ w ≤ 1, ∀ x, f w (0 + x) = f w x) ∧
      (∀ w ≤ 1, ∀ j : ℕ, 1 ≤ j → j ≤ 5 →
        ∑ s ∈ range (w + 1),
          ν s * (f (w - s) (0 + ((j + w : ℕ) : ZMod 5)) - f (w - s) ((j + w - s : ℕ) : ZMod 5))
            = 0) ∧ f 0 2 ≠ 0 := by
  refine ⟨fun u x => if u = 0 then (![0, 0, 1, -1, 0] : Fin 5 → ℚ) x else 0,
    fun s => if s = 0 then 1 else 0, rfl, ?_, ?_, fun w _ x => by rw [zero_add], ?_, ?_⟩
  · intro i h1 h2
    have : i = -1 ∨ i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl | rfl <;> decide +kernel
  · have : ∀ p : Fin 5, (∀ i : Fin 5, (![0, 0, 1, -1, 0] : Fin 5 → ℚ) (p + i)
        = (![0, 0, 1, -1, 0] : Fin 5 → ℚ) i) → p = 0 := by decide +kernel
    exact this
  · intro w hw j _ _
    refine sum_eq_zero fun s hs => ?_
    by_cases h : s = 0
    · subst h
      simp
    · simp [h]
  · change (![0, 0, 1, -1, 0] : Fin 5 → ℚ) 2 ≠ 0
    decide +kernel

end SkewExistenceAyb.Offsets
