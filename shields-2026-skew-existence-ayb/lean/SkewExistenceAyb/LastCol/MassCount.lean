/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# The sharp mass bound of `subsec:one-increase`

`ρ + 2 ≤ |P| ≤ |(U ∪ I)[A,c]| ≤ |U[A,c]| + 1 ≤ ρ + 2`, so the union suffix is `P` and the suffix
of `U` is `P` with one label removed.  Only the counting is here: the copy of `P` on the union
suffix, from the two signals of `eq:column-unit`, is the hypothesis `copy`.
-/

namespace SkewExistenceAyb.LastCol

open Finset

/-- **The label removed**: `U` and `V` are the labels of `U[A,c]` and `(U ∪ I)[A,c]`, `P` those of
the initial fragment. -/
theorem suffix_eq_erase {α : Type*} [DecidableEq α] {U V P : Finset α} {ρ : ℕ} (sub : U ⊆ V)
    (copy : P ⊆ V) (gain : V.card ≤ U.card + 1) (short : U.card ≤ ρ + 1) (full : ρ + 2 ≤ P.card) :
    V = P ∧ ∃ ξ ∈ P, U = P.erase ξ := by
  have h := card_le_card copy
  have e : P = V := eq_of_subset_of_card_le copy (by omega)
  subst e
  obtain ⟨ξ, hξ, hU⟩ := exists_of_ssubset
    (sub.ssubset_of_ne fun h => by rw [h] at short; omega)
  refine ⟨rfl, ξ, hξ, eq_of_subset_of_card_le (fun x hx => ?_) ?_⟩
  · exact mem_erase.2 ⟨fun h => hU (h ▸ hx), sub hx⟩
  · rw [card_erase_of_mem hξ]
    omega

/-- The hypotheses of `suffix_eq_erase` hold together. -/
example : ∃ U V P : Finset ℕ, U ⊆ V ∧ P ⊆ V ∧ V.card ≤ U.card + 1 ∧ U.card ≤ 0 + 1 ∧
    0 + 2 ≤ P.card := ⟨{0}, {0, 1}, {0, 1}, by decide, by decide, by decide, by decide, by decide⟩

end SkewExistenceAyb.LastCol
