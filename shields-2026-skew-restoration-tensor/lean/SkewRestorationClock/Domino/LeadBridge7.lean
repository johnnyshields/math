/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/LeadBridge7.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.LeadBridge6

/-!
# The leading lists of every lift context

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`sec:lifts`, `lem:signed`; `sec:shifts`, `eq:generate`).

`gcd_mem_closure`: the greatest common divisor of a finite set of naturals lies in the additive
subgroup of `ℤ` that it generates.  `leadingListsOfCtx : LeadingListsOfCtx`: `LeadLists` for every
lift context, from `lem:leading` (`leadLists_core`), the chosen active shift and `eq:generate`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators PowerSeries

theorem gcd_mem_closure (S : Finset ℕ) :
    ((S.gcd id : ℕ) : ℤ) ∈ AddSubgroup.closure (((↑) : ℕ → ℤ) '' (S : Set ℕ)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.gcd_insert]
    show (((Nat.gcd (id a) (s.gcd id) : ℕ)) : ℤ) ∈ _
    have hB := Int.gcd_eq_gcd_ab (a : ℤ) ((s.gcd id : ℕ) : ℤ)
    have e : ((Nat.gcd (id a) (s.gcd id) : ℕ) : ℤ) = Int.gcd (a : ℤ) ((s.gcd id : ℕ) : ℤ) := by
      simp [Int.gcd_natCast_natCast]
    rw [e, hB]
    have h1 : ((a : ℕ) : ℤ) ∈ AddSubgroup.closure (((↑) : ℕ → ℤ) '' ((insert a s : Finset ℕ) : Set ℕ)) :=
      AddSubgroup.subset_closure ⟨a, by simp, rfl⟩
    have h2 : ((s.gcd id : ℕ) : ℤ) ∈ AddSubgroup.closure
        (((↑) : ℕ → ℤ) '' ((insert a s : Finset ℕ) : Set ℕ)) :=
      (AddSubgroup.closure_mono (Set.image_mono (by intro x hx; simp at hx ⊢; right; exact hx))) ih
    have z1 := AddSubgroup.zsmul_mem _ h1 (Int.gcdA (a : ℤ) ((s.gcd id : ℕ) : ℤ))
    have z2 := AddSubgroup.zsmul_mem _ h2 (Int.gcdB (a : ℤ) ((s.gcd id : ℕ) : ℤ))
    rw [zsmul_eq_mul] at z1 z2
    have := AddSubgroup.add_mem _ z1 z2
    simp only [Int.cast_id] at this
    convert this using 1
    ring

end SkewRestorationClock.Domino
