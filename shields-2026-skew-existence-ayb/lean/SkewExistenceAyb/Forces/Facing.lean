/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Forces.InputSeparation

/-!
# Identities between masks of facing boards

A mask of excess one is determined by its head-one input.  So an identity between a terminal mask
and a turned initial mask, `Z_i = (P'_i)^*`, is an identity between the two inputs.

* `masks_eq_of_inputs`: equal head-one inputs, equal masks.
* `eq_turn_of_inputs`: `Z = (P')^*` from equality of the input of `Z^*` with that of `P'`.

The equality of the two inputs on the facing boards is not proved.
-/

namespace SkewExistenceAyb.Forces

open Finset Matrix SkewGluing SkewExistenceAyb.LastColumn

variable {n : ℕ}

/-- **A mask of excess one is determined by its head-one input.** -/
theorem masks_eq_of_inputs {S₁ P₁ S₂ P₂ : Finset (Fin (n + 1))} {v : Fin (n + 1) → HField}
    (t₁ : S₁.card = P₁.card + 1) (t₂ : S₂.card = P₂.card + 1) (h₁ : v ∈ homog S₁ P₁)
    (h₂ : v ∈ homog S₂ P₂) (head : v 0 = 1) : S₁ = S₂ ∧ P₁ = P₂ := by
  have all := masks_agree_below t₁ t₂ h₁ h₂ head head (n + 1) (fun _ _ => rfl)
  exact ⟨Finset.ext fun x => (all x x.isLt).1, Finset.ext fun x => (all x x.isLt).2⟩

/-- **`Z = (P')^*` from the inputs.**  `Z = (SZ, PZ)` has deficiency one, `P' = (S, P)` excess
one; if one head-one series vector is homogeneous both on `Z^*` and on `P'`, then `Z` is the turn
of `P'`. -/
theorem eq_turn_of_inputs {SZ PZ S P : Finset (Fin (n + 1))} {v : Fin (n + 1) → HField}
    (deficiency : PZ.card = SZ.card + 1) (excess : S.card = P.card + 1)
    (onTurn : v ∈ homog (turnSet PZ) (turnSet SZ)) (on : v ∈ homog S P) (head : v 0 = 1) :
    SZ = turnSet P ∧ PZ = turnSet S := by
  obtain ⟨a, b⟩ := masks_eq_of_inputs (turn_excess deficiency) excess onTurn on head
  exact ⟨by rw [← b, turn_turn], by rw [← a, turn_turn]⟩

end SkewExistenceAyb.Forces
