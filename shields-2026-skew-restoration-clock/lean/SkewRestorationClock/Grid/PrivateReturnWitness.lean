/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.PrivateReturn

/-!
# A witness for the hypotheses of `lem:private-return`

The instance `p = 2`, `w = 1`, `H = 1`, the empty selection of the degree-three square over `ℚ`
(zero padded inverse), mate and trial equal, `R = R' = 1`, and the single large interval
`large a l := a = 1 ∧ l = 0`, window `[2, 3]`.  Every hypothesis of `lem_private_return` holds; it
shows the named bundle is satisfiable, and gives the two formulas and the agreement of the first
head rows in a case with a nontrivial pitch.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewRestorationClock.Operators PowerSeries Matrix

theorem witness_isCut_zero (d : ℕ) : IsCut (0 : Matrix (Fin 4) (Fin 4) ℚ) d := by
  intro k l _ _
  simp [Operators.ext]

/-- **The hypotheses of `lem_private_return` are satisfiable.** -/
theorem witness_private_return :
    PrivateReturn (1 : ℚ⟦X⟧) 1 1 1 1 1 1 (0 : Matrix (Fin 4) (Fin 4) ℚ)
      (0 : Matrix (Fin 4) (Fin 4) ℚ) 2 1 (fun a l => a = 1 ∧ l = 0) :=
  lem_private_return (CH := ∅) (IH := ∅) (CT := ∅) (IT := ∅)
    (UH := (1 : ℚ⟦X⟧)) (UT := 1) (R := 1) (UH' := 1) (UT' := 1) (R' := 1)
    (m := 3) (H := (1 : ℚ⟦X⟧)) (LH := 0) (LT := 0)
    (by exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ hc => absurd hc (Finset.notMem_empty _),
      fun _ hi => absurd hi (Finset.notMem_empty _)⟩)
    (by exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ hc => absurd hc (Finset.notMem_empty _),
      fun _ hi => absurd hi (Finset.notMem_empty _)⟩)
    (fun _ _ _ => ⟨witness_isCut_zero _, witness_isCut_zero _⟩)
    (fun _ _ _ => ⟨witness_isCut_zero _, witness_isCut_zero _⟩)
    (fun _ _ _ _ => ⟨rfl, rfl⟩) (by simp) (by simp) (by simp) (by simp)
    (fun _ _ _ i j _ => ⟨rfl, rfl⟩)

end SkewRestorationClock.Grid
