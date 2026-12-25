/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The two equal omitted increments on a cycle

`F` is a list on the cycle of length `d`, odd about `a / 2` (`F (a - x) = -F x`), of least
period `d`.

* `split_exists`: every `i ≠ a` is a sum `x + (i - x)` of two parts off `a` with
  `F x + F (i - x) ≠ 0`.
* `moving_exists`: a shift `s ≠ 0` moves `F` somewhere off the three residues `a`, `-s`,
  `a - s`, unless `s = a` and `F 0 ≠ 0`.
-/

namespace SkewExistenceAyb.FirstGrid

open Finset

variable {K : Type*} [Field K] {d : ℕ} [NeZero d]

/-- The data of the leading cycle. -/
structure OddCycle (F : ZMod d → K) (a : ZMod d) : Prop where
  odd : ∀ x, F (a - x) = -F x
  least : ∀ c, (∀ x, F (x + c) = F x) → c = 0

/-- Increments summed over a coset of `⟨c⟩` vanish; if at most two of them, equal, survive, both
vanish. -/
private theorem coset_zero [NeZero (2 : K)] (F : ZMod d → K) (c y z : ZMod d) (δ : K)
    (rest : ∀ x, x - y ∈ AddSubgroup.zmultiples c → x ≠ y → x ≠ z → F (x + c) - F x = 0)
    (hy : F (y + c) - F y = δ) (hz : F (z + c) - F z = δ) : δ = 0 := by
  classical
  set S := univ.filter (fun x => x - y ∈ AddSubgroup.zmultiples c) with hS
  have mem : ∀ x, x ∈ S ↔ x - y ∈ AddSubgroup.zmultiples c := fun x => by simp [hS]
  have total : ∑ x ∈ S, (F (x + c) - F x) = 0 := by
    rw [sum_sub_distrib, sub_eq_zero]
    refine sum_equiv (Equiv.addRight c) (fun x => ?_) fun _ _ => rfl
    rw [mem, mem, Equiv.coe_addRight, show x + c - y = x - y + c by abel]
    exact ⟨fun h => add_mem h (AddSubgroup.mem_zmultiples c),
      fun h => by simpa using sub_mem h (AddSubgroup.mem_zmultiples c)⟩
  have ys : y ∈ S := (mem y).2 (by rw [sub_self]; exact zero_mem _)
  by_cases two : z ∈ S ∧ z ≠ y
  · have sub : {y, z} ⊆ S := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact ys
      · rw [mem_singleton.1 hx]
        exact two.1
    rw [← sum_subset sub fun x xS out => ?_, sum_pair two.2.symm, hy, hz, ← two_mul] at total
    · exact (mul_eq_zero.1 total).resolve_left two_ne_zero
    · simp only [mem_insert, mem_singleton, not_or] at out
      exact rest x ((mem x).1 xS) out.1 out.2
  · rw [sum_eq_single y (fun x xS xy => ?_) fun h => absurd ys h, hy] at total
    · exact total
    · refine rest x ((mem x).1 xS) xy fun xz => ?_
      exact two ⟨xz ▸ xS, fun e => xy (xz.trans e)⟩

/-- **The two private parts** (`subsec:first-grid`). -/
theorem split_exists [NeZero (2 : K)] {F : ZMod d → K} {a i : ZMod d} (h : OddCycle F a)
    (ne : i ≠ a) : ∃ x, x ≠ a ∧ i - x ≠ a ∧ F x + F (i - x) ≠ 0 := by
  by_contra none
  set c := a - i with hc
  have rest : ∀ x, x ≠ a → x ≠ -c → F (x + c) - F x = 0 := by
    intro x xa xc
    have e : F x + F (i - x) = 0 := by
      by_contra ne'
      refine none ⟨x, xa, fun q => xc ?_, ne'⟩
      rw [hc, ← q]
      ring
    have o := h.odd (x + c)
    rw [show a - (x + c) = i - x by rw [hc]; ring] at o
    linear_combination -e + o
  have equal : F (a + c) - F a = F (-c + c) - F (-c) := by
    have o1 := h.odd (-c)
    have o2 := h.odd 0
    rw [sub_neg_eq_add] at o1
    rw [sub_zero] at o2
    rw [neg_add_cancel, o1, o2]
    ring
  have at_a : F (a + c) - F a = 0 :=
    coset_zero F c a (-c) _ (fun x _ xa xc => rest x xa xc) rfl equal.symm
  have at_c : F (-c + c) - F (-c) = 0 := equal ▸ at_a
  have period : ∀ x, F (x + c) = F x := fun x => by
    rw [← sub_eq_zero]
    by_cases xa : x = a
    · rw [xa]; exact at_a
    by_cases xc : x = -c
    · rw [xc]; exact at_c
    exact rest x xa xc
  have c0 := h.least c period
  rw [hc, sub_eq_zero] at c0
  exact ne c0.symm

/-- **A moving class** (`subsec:tied-first`). -/
theorem moving_exists [NeZero (2 : K)] {F : ZMod d → K} {a s : ZMod d} (h : OddCycle F a)
    (a0 : a ≠ 0) (s0 : s ≠ 0) (blank : s ≠ a ∨ F 0 = 0) :
    ∃ x, x ≠ a ∧ x ≠ -s ∧ x ≠ a - s ∧ F x ≠ F (x + s) := by
  by_contra none
  have rest : ∀ x, x ≠ a → x ≠ -s → x ≠ a - s → F (x + s) - F x = 0 := by
    intro x h1 h2 h3
    rw [sub_eq_zero]
    by_contra ne
    exact none ⟨x, h1, h2, h3, Ne.symm ne⟩
  have o0 := h.odd 0
  rw [sub_zero] at o0
  have equal : F (-s + s) - F (-s) = F (a + s) - F a := by
    have o1 := h.odd (-s)
    rw [sub_neg_eq_add] at o1
    rw [neg_add_cancel, o1, o0]
    ring
  -- the increments at `0` and at `a - s`
  have zero : F (0 + s) - F 0 = 0 ∧ F (a - s + s) - F (a - s) = 0 := by
    have same : F (a - s + s) - F (a - s) = F (0 + s) - F 0 := by
      rw [sub_add_cancel, zero_add, h.odd, o0]
      ring
    rw [same, and_self]
    by_cases sa : s = a
    · have F0 : F 0 = 0 := blank.resolve_left fun ne => ne sa
      rw [zero_add, sa, o0, F0, neg_zero, sub_zero]
    · refine rest 0 (Ne.symm a0) (fun e => s0 ?_) fun e => sa ?_
      · exact neg_eq_zero.1 e.symm
      · exact (sub_eq_zero.1 e.symm).symm
  have at_a : F (a + s) - F a = 0 := by
    by_cases mem : -s - a ∈ AddSubgroup.zmultiples s
    · refine coset_zero F s a (-s) _ (fun x _ xa xs => ?_) rfl equal
      by_cases xas : x = a - s
      · rw [xas]; exact zero.2
      exact rest x xa xs xas
    · rw [← equal]
      refine coset_zero F s (-s) (-s) _ (fun x xm xs _ => ?_) rfl rfl
      have out : x - a ∉ AddSubgroup.zmultiples s := fun c => mem (by
        have := sub_mem c xm
        rwa [show x - a - (x - -s) = -s - a by ring] at this)
      refine rest x (fun e => out ?_) xs fun e => out ?_
      · rw [e, sub_self]
        exact zero_mem _
      · rw [e, show a - s - a = -s by ring]
        exact neg_mem (AddSubgroup.mem_zmultiples s)
  refine s0 (h.least s fun x => ?_)
  rw [← sub_eq_zero]
  by_cases xa : x = a
  · rw [xa]; exact at_a
  by_cases xs : x = -s
  · rw [xs, equal]; exact at_a
  by_cases xas : x = a - s
  · rw [xas]; exact zero.2
  exact rest x xa xs xas

end SkewExistenceAyb.FirstGrid
