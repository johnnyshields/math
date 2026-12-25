/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Tests.Full

/-!
# The aligned differences at reach at least `b`

* `nested_intervals_short`: below reach `b` the confinement is `eq:nested-intervals`.
* `aligned_invisible`: a difference supported on starts `b ∣ y` and reaches `T = c` mod `b`,
  `T > c`, satisfies `eq:nested-upper-law` at every test, its turned form and the zero-shift line,
  for arbitrary values.  So these identities alone do not give `eq:nested-intervals` there.
-/

namespace SkewExistenceAyb.Tests

open SkewExistenceAyb SkewExistenceAyb.Columns SkewExistenceAyb.Slab SkewGluing Finset

variable {l b c d : ℕ}

/-- A function on the aligned starts and reaches above `c`, zero elsewhere. -/
def aligned (l b c : ℕ) {K : Type*} [Zero K] (v : ℕ → ℕ → K) (T y : ℕ) : K :=
  if (y : ZMod b) = 0 ∧ (T : ZMod b) = c ∧ c < T ∧ 0 < y ∧ y + b + T < l then v T y else 0

private lemma aligned_supp {K : Type*} [Zero K] {v : ℕ → ℕ → K} {T y : ℕ}
    (h : aligned l b c v T y ≠ 0) :
    (y : ZMod b) = 0 ∧ (T : ZMod b) = c ∧ 0 < y := by
  unfold aligned at h
  split_ifs at h with k
  · exact ⟨k.1, k.2.1, k.2.2.2.1⟩
  · exact absurd rfl h

/-- **Invisibility of the aligned differences.**  For lists reflected about `c` and every choice
of values on the aligned set, the identity holds at every test, the turned difference is again
of this form, and the zero-shift line holds. -/
theorem aligned_invisible [NeZero b] {F : ℕ → ZMod b → HField}
    (refl : ∀ (i : ℕ) (w : ZMod b), F i ((c : ZMod b) + i - w) = -F i w)
    (hlc : (l : ZMod b) = c) {hdb : d ∣ b} (B : ZMod d → HField) (v : ℕ → ℕ → HField) :
    (∀ T x (r : ZMod b), Short.lawSum l F (aligned l b c v) T x r = 0) ∧
      (∀ T x (r : ZMod b), Short.lawSum l F (Short.flip l b (aligned l b c v)) T x r = 0) ∧
      (∀ T y : ℕ, (B y - B ((c : ZMod d) - T - y)) * aligned l b c v T y = 0) := by
  have law : ∀ (w : ℕ → ℕ → HField) T x (r : ZMod b),
      Short.lawSum l F (aligned l b c w) T x r = 0 := by
    intro w T x r
    unfold Short.lawSum
    refine sum_eq_zero fun u _ => ?_
    have h1 : (F u ((x : ZMod b) + r) - F u (r + u)) * aligned l b c w (T + u) (x - u) = 0 := by
      by_cases h : aligned l b c w (T + u) (x - u) = 0
      · rw [h, mul_zero]
      obtain ⟨a1, -, a3⟩ := aligned_supp h
      rw [Nat.cast_sub (by omega), sub_eq_zero] at a1
      rw [a1, add_comm r, sub_self, zero_mul]
    have h2 : (F u ((x : ZMod b) + T + u) + F u (r + u))
        * aligned l b c w (T + u) (x + upShift r) = 0 := by
      by_cases h : aligned l b c w (T + u) (x + upShift r) = 0
      · rw [h, mul_zero]
      obtain ⟨a1, a2, -⟩ := aligned_supp h
      rw [Nat.cast_add, cast_upShift] at a1
      rw [Nat.cast_add] at a2
      have e : (x : ZMod b) + T + u = (c : ZMod b) + u - (r + u) := by
        linear_combination a1 + a2
      rw [e, refl, neg_add_cancel, zero_mul]
    rw [h1, h2, add_zero]
  have turn : Short.flip l b (aligned l b c v)
      = aligned l b c (fun T y => Short.flip l b (aligned l b c v) T y) := by
    funext T y
    by_cases h : Short.flip l b (aligned l b c v) T y = 0
    · rw [h]
      unfold aligned
      split_ifs
      exacts [h.symm, rfl]
    have hv := Short.flip_supp h
    have h' := h
    rw [Short.flip_valid hv] at h'
    obtain ⟨a1, a2, -⟩ := aligned_supp h'
    have cT : c < T := by
      unfold aligned at h'
      split_ifs at h' with k
      · exact k.2.2.1
      · exact absurd rfl h'
    have e := Short.cast_flip (n := b) dvd_rfl hlc hv
    rw [a1, a2] at e
    have y0 : (y : ZMod b) = 0 := by linear_combination e
    unfold Short.Valid at hv
    exact (ite_eq_left ⟨y0, a2, cT, hv.1, hv.2⟩).symm
  refine ⟨law v, fun T x r => ?_, fun T y => ?_⟩
  · rw [turn]
    exact law _ T x r
  by_cases h : aligned l b c v T y = 0
  · rw [h, mul_zero]
  obtain ⟨a1, a2, -⟩ := aligned_supp h
  have y0 : (y : ZMod d) = 0 := by
    have := congrArg (ZMod.castHom hdb (ZMod d)) a1
    rwa [map_natCast, map_zero] at this
  have Tc : (T : ZMod d) = c := by
    have := congrArg (ZMod.castHom hdb (ZMod d)) a2
    rwa [map_natCast, map_natCast] at this
  rw [y0, Tc, sub_self, sub_zero, sub_self, zero_mul]

/-- **Below reach `b` the confinement is `eq:nested-intervals`.**  If the chain of grids reaches
`b`, the alternative left at the last grid does not occur at a reach below `b`. -/
theorem nested_intervals_short {F : ℕ → ZMod b → HField} {T y : ℕ} (hcb : c < b) (hTb : T < b)
    (hT : c < T)
    (h : (∃ (D' : ℕ) (_ : D' ∣ b), Grid c d F D' ∧ D' ∣ b ∧ T = c % D' ∧ (y : ZMod D') = 0) ∨
      (c % b < T ∧ b ∣ b ∧ (y : ZMod b) = 0 ∧ (T : ZMod b) = c)) :
    ∃ (D' : ℕ) (_ : D' ∣ b), Grid c d F D' ∧ T = c % D' ∧ (y : ZMod D') = 0 := by
  rcases h with ⟨D', h1, h2, -, h3, h4⟩ | ⟨-, -, -, h5⟩
  · exact ⟨D', h1, h2, h3, h4⟩
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h5
  rw [Nat.mod_eq_of_lt hTb, Nat.mod_eq_of_lt hcb] at this
  omega

end SkewExistenceAyb.Tests
