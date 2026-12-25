/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Reach.Alignment

/-!
# The class sum for a leaf of width `b + c` (`lem:two-caps`)

The gauge of a leaf is one through `c`: at the first contrary offset `w` the tests of
`eq:cap-gauge` are summed over a class modulo `d` of starts at which the leading list is nonzero
and is moved by `w`.  No start of an active class is lost, since a lost one falls in the blanks.
-/

namespace SkewExistenceAyb.CapLeaf

open Finset

variable {b d : ℕ} {K : Type*} [Field K]

/-- A sum of `g` over a class modulo `d` of `ℤ / b` is invariant under a translation by a
multiple of `d`. -/
private theorem sum_class_shift (db : d ∣ b) (g : ZMod b → K) (A y : ℕ) (hA : d ∣ A) :
    ∑ k ∈ range (b / d), g (((A + y + k * d : ℕ)) : ZMod b)
      = ∑ k ∈ range (b / d), g (((y + k * d : ℕ)) : ZMod b) := by
  set G : ZMod b → K := fun x => ∑ k ∈ range (b / d), g (x + (k : ZMod b) * d) with hG
  have per : Function.Periodic G (d : ZMod b) := by
    intro x
    have wrap : ((b / d : ℕ) : ZMod b) * d = 0 := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel db, ZMod.natCast_self]
    have e1 := sum_range_succ' (fun k : ℕ => g (x + (k : ZMod b) * d)) (b / d)
    have e2 := sum_range_succ (fun k : ℕ => g (x + (k : ZMod b) * d)) (b / d)
    rw [e2, wrap, Nat.cast_zero, zero_mul] at e1
    refine Eq.trans (sum_congr rfl fun k _ => ?_) (add_right_cancel e1).symm
    congr 1
    push_cast
    ring
  have e : ∀ z : ℕ, G (z : ZMod b) = ∑ k ∈ range (b / d), g (((z + k * d : ℕ)) : ZMod b) :=
    fun z => sum_congr rfl fun k _ => by rw [Nat.cast_add, Nat.cast_mul]
  rw [← e, ← e]
  obtain ⟨m, rfl⟩ := hA
  rw [Nat.cast_add, Nat.cast_mul, add_comm, mul_comm (d : ZMod b)]
  exact per.nat_mul m _

/-- **The gauges of a leaf through `c`.**  `B` is the leading list on `ℤ / d`, odd about `a`,
blank on `[-(c - a), -1]` and of least period `d`; `g w` is the list of grade `w` on `ℤ / b`, and
`A` the start of the leaf.  `test` is `eq:cap-gauge` at the first contrary offset `w`, at the
starts `z < b` with `z + w < b + a`, without `z = a` at `w = b - a`.  Then `ν` vanishes at the
offsets `1, …, c`. -/
theorem leaf_vanish [CharZero K] {c a A : ℕ} (B : ZMod d → K) (g : ℕ → ZMod b → K) (ν : ℕ → K)
    (db : d ∣ b) (b0 : 0 < b) (cd : c < d) (ac : a ≤ c) (hA : d ∣ A)
    (odd : ∀ x, B (a - x) = -B x)
    (blank : ∀ k : ℕ, 1 ≤ k → k ≤ c - a → B (-(k : ZMod d)) = 0)
    (least : ∀ t : ZMod d, (∀ x, B (x + t) = B x) → t = 0)
    (test : ∀ w, 0 < w → w ≤ c → (∀ s, 0 < s → s < w → ν s = 0) → ∀ z < b, z + w < b + a →
      (w + a = b → z ≠ a) →
      g w ((A + z + w : ℕ) : ZMod b) - g w ((z + w : ℕ) : ZMod b)
        + ν w * (B ((z + w : ℕ) : ZMod d) - B (z : ZMod d)) = 0) :
    ∀ s, 0 < s → s ≤ c → ν s = 0 := by
  have : NeZero d := ⟨by omega⟩
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro w0 wc
    have dle : d ≤ b := Nat.le_of_dvd b0 db
    have wd : (w : ZMod d) ≠ 0 := fun h => by
      have := Nat.le_of_dvd w0 ((ZMod.natCast_eq_zero_iff _ _).1 h)
      omega
    -- a start other than `a` at which `B` is nonzero and moved
    obtain ⟨x, xa, Bx, moved⟩ : ∃ x : ZMod d, x ≠ a ∧ B x ≠ 0 ∧ B (x + w) ≠ B x := by
      by_contra none
      push Not at none
      exact wd (least _ (periodic_of_one_exception B _ (w : ZMod d) (a : ZMod d) odd none))
    set r := x.val with hr
    have rd : r < d := ZMod.val_lt x
    have rx : (r : ZMod d) = x := ZMod.natCast_zmod_val x
    have nb : b / d * d = b := Nat.div_mul_cancel db
    have n0 : 0 < b / d := Nat.div_pos dle (by omega)
    have cls : ∀ z : ℕ, ((z + r : ℕ) : ZMod d) = (z : ZMod d) + x := fun z => by
      rw [Nat.cast_add, rx]
    have one : ∀ k ∈ range (b / d),
        g w ((A + r + k * d + w : ℕ) : ZMod b) - g w ((r + k * d + w : ℕ) : ZMod b)
          + ν w * (B (x + w) - B x) = 0 := by
      intro k hk
      rw [mem_range] at hk
      have zb : r + k * d < b := by
        have := Nat.mul_le_mul_right d (show k + 1 ≤ b / d by omega)
        rw [add_mul, one_mul, nb] at this
        omega
      have zd : ((r + k * d : ℕ) : ZMod d) = x := by
        rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, rx]
      -- the start is not lost
      have fit : r + k * d + w < b + a := by
        by_contra lost
        have key := blank (b - (r + k * d)) (by omega) (by omega)
        rw [Nat.cast_sub zb.le, (ZMod.natCast_eq_zero_iff _ _).2 db, zero_sub, neg_neg, zd] at key
        exact Bx key
      have off : w + a = b → r + k * d ≠ a := by
        intro e h
        have bd : b / d = 1 := by
          have : b / d < 2 := by
            by_contra h2
            have := Nat.mul_le_mul_right d (show 2 ≤ b / d by omega)
            omega
          omega
        have k0 : k = 0 := by omega
        rw [k0, zero_mul, add_zero] at h
        exact xa (by rw [← rx, h])
      have := test w w0 wc (fun s s0 sw => ih s sw s0 (by omega)) _ zb fit off
      rw [Nat.cast_add (r + k * d) w, Nat.cast_add (R := ZMod d), zd,
        ← Nat.cast_add (r + k * d) w] at this
      rwa [show A + (r + k * d) + w = A + r + k * d + w by omega] at this
    have total := sum_eq_zero one
    rw [sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at total
    have shift := sum_class_shift db (g w) A (r + w) hA
    have e1 : ∑ k ∈ range (b / d), g w ((A + r + k * d + w : ℕ) : ZMod b)
        = ∑ k ∈ range (b / d), g w ((r + k * d + w : ℕ) : ZMod b) := by
      refine (sum_congr rfl fun k _ => ?_).trans (shift.trans (sum_congr rfl fun k _ => ?_))
      · congr 2; omega
      · congr 2; omega
    rw [e1, sub_self, zero_add] at total
    rcases mul_eq_zero.1 total with h | h
    · exact absurd h (Nat.cast_ne_zero.2 n0.ne')
    · exact (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 moved)

/-- **Non-vacuity**: `b = d = 3`, `c = 2`, `a = 1`, a nonzero odd list and `ν = δ₀`. -/
theorem leaf_vanish_witness :
    ∃ (B : ZMod 3 → ℚ) (ν : ℕ → ℚ), ν 0 = 1 ∧ B 0 ≠ 0 ∧ (∀ x, B (1 - x) = -B x) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 2 - 1 → B (-(k : ZMod 3)) = 0) ∧
      (∀ t : ZMod 3, (∀ x, B (x + t) = B x) → t = 0) ∧
      ∀ w, 0 < w → w ≤ 2 → ∀ z < 3, z + w < 3 + 1 → (w + 1 = 3 → z ≠ 1) →
        (0 : ℚ) - 0 + ν w * (B ((z + w : ℕ) : ZMod 3) - B (z : ZMod 3)) = 0 := by
  refine ⟨(![1, -1, 0] : Fin 3 → ℚ), fun s => if s = 0 then 1 else 0, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · change (![1, -1, 0] : Fin 3 → ℚ) 0 ≠ 0
    decide +kernel
  · have : ∀ x : Fin 3, (![1, -1, 0] : Fin 3 → ℚ) (1 - x) = -(![1, -1, 0] : Fin 3 → ℚ) x := by
      decide +kernel
    exact this
  · intro k k1 k2
    obtain rfl : k = 1 := by omega
    change (![1, -1, 0] : Fin 3 → ℚ) (-1) = 0
    decide +kernel
  · have : ∀ t : Fin 3, (∀ x : Fin 3, (![1, -1, 0] : Fin 3 → ℚ) (x + t)
        = (![1, -1, 0] : Fin 3 → ℚ) x) → t = 0 := by decide +kernel
    exact this
  · intro w w0 _ z _ _ _
    have : w ≠ 0 := by omega
    simp [this]

end SkewExistenceAyb.CapLeaf
