/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.Mixed

/-!
# `subsec:cutoff-selection`: the period of `V₀` from all the counted pairs

`V₀` has as period the gcd of `P` with every site `y` of a score whose mirror is nonzero, on the
regular and on the mixed lists.  With the scores below `R` this is `L`.
-/

namespace SkewExistenceAyb.History

variable {K : Type*} [Field K] [CharZero K]

omit [Field K] [CharZero K] in
/-- The gcd of `P` and finitely many periods is a period. -/
theorem periodic_gcd {f : ℤ → K} {P : ℕ} (hP : Function.Periodic f (P : ℤ)) (S : Finset ℕ)
    (hS : ∀ y ∈ S, Function.Periodic f (y : ℤ)) :
    Function.Periodic f ((S.gcd id).gcd P : ℤ) := by
  have two : ∀ a b : ℕ, Function.Periodic f (a : ℤ) → Function.Periodic f (b : ℤ) →
      Function.Periodic f (a.gcd b : ℤ) := fun a b ha hb => by
    rw [Nat.gcd_eq_gcd_ab]
    have u := ha.int_mul (a.gcdA b)
    have v := hb.int_mul (a.gcdB b)
    simp only [Int.cast_id] at u v
    rw [mul_comm] at u v
    exact u.add_period v
  classical
  have all : Function.Periodic f ((S.gcd id : ℕ) : ℤ) := by
    induction S using Finset.induction_on with
    | empty => simp [Function.Periodic]
    | insert y S _ ih =>
      rw [Finset.gcd_insert]
      exact two _ _ (hS y (Finset.mem_insert_self _ _))
        (ih fun z hz => hS z (Finset.mem_insert_of_mem hz))
  exact two _ _ all hP

/-- **`L` on the regular lists.** -/
theorem linked_V0_period_gcd {a q P R W : ℕ} {H B l : ℤ} {A : ℕ → ℕ → K} {V : ℕ → ℤ → K}
    (h : LinkedLists a q P R W H B l A V) (S : Finset ℕ)
    (sites : ∀ y ∈ S, ∃ j ≤ W, A j (a + j - y) ≠ 0) :
    Function.Periodic (tableExt V H P 0) ((S.gcd id).gcd P : ℤ) :=
  periodic_gcd (tableExt_periodic V H P 0) S fun y hy => by
    obtain ⟨j, jW, mirror⟩ := sites y hy
    exact linked_V0_period h j jW y mirror

/-- **`L` on the mixed lists.** -/
theorem mixed_V0_period_gcd {a q P R W H l : ℕ} {A : ℕ → ℕ → K} {V : ℕ → ℤ → K}
    (h : MixedLists a q P R W H l A V) (S : Finset ℕ)
    (sites : ∀ y ∈ S, ∃ j ≤ W, A j (a + j - y) ≠ 0) :
    Function.Periodic (mixedExt V H P 0) ((S.gcd id).gcd P : ℤ) :=
  periodic_gcd (mixedExt_periodic V H P 0) S fun y hy => by
    obtain ⟨j, jW, mirror⟩ := sites y hy
    exact mixed_V0_period h j jW y mirror

end SkewExistenceAyb.History
