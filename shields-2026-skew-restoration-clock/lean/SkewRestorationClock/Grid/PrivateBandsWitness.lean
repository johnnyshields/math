/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.PrivateBands
import SkewRestorationClock.Grid.PrivateReturnWitness

/-!
# A witness for the hypotheses of `privateRowsColumnsZero_of_strip` and `localRowsAgree_of_strip`

The instance `p = 2`, `w = 1`, `M = 1`, `m = 3`, `H = 1`, the zero padded inverse of the empty
selection over `ℚ` for mate and trial, all series `1`, and the single large interval
`large a l := a = 0 ∧ l = 1` (window `[0, 3]`).  Every hypothesis holds (the `StripBounds` of the
zero matrices included), so the bundles are satisfiable with a nontrivial pitch.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewRestorationClock.Operators PowerSeries Matrix

theorem witness_projOpOf_zero : projOpOf (0 : Matrix (Fin 4) (Fin 4) ℚ) (1 : ℚ⟦X⟧) 1 = 0 := by
  simp [projOpOf]

theorem witness_kOp_zero : kOp (0 : Matrix (Fin 4) (Fin 4) ℚ) (1 : ℚ⟦X⟧) 1 = 0 := by
  simp [kOp]

theorem witness_stripBounds :
    StripBounds (projOpOf (0 : Matrix (Fin 4) (Fin 4) ℚ) (1 : ℚ⟦X⟧) 1)
      (kOp (0 : Matrix (Fin 4) (Fin 4) ℚ) 1 1) 2 1 1 where
  rowP k l _ _ _ := by
    rw [witness_projOpOf_zero]; simp [Operators.ext]
  rowK k l _ _ _ := by
    rw [witness_kOp_zero]; simp [Operators.ext]
  colK k l _ _ _ := by
    rw [witness_kOp_zero]; simp [Operators.ext]

theorem witness_privateRowsColumnsZero :
    PrivateRowsColumnsZero (projOpOf (0 : Matrix (Fin 4) (Fin 4) ℚ) (1 : ℚ⟦X⟧) 1)
      (kOp (0 : Matrix (Fin 4) (Fin 4) ℚ) 1 1) 2 1 1 := by
  have hPR : PrivateReturn (1 : ℚ⟦X⟧) 1 1 1 1 1 1 (0 : Matrix (Fin 4) (Fin 4) ℚ) 0 2 1
      (fun a l => a = 0 ∧ l = 1) :=
    lem_private_return (CH := ∅) (IH := ∅) (CT := ∅) (IT := ∅) (m := 3) (H := (1 : ℚ⟦X⟧))
      (LH := 0) (LT := 0) (UH := (1 : ℚ⟦X⟧)) (UT := 1) (R := 1) (UH' := 1) (UT' := 1) (R' := 1)
      (by exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl,
        fun _ hc => absurd hc (Finset.notMem_empty _),
        fun _ hi => absurd hi (Finset.notMem_empty _)⟩)
      (by exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl,
        fun _ hc => absurd hc (Finset.notMem_empty _),
        fun _ hi => absurd hi (Finset.notMem_empty _)⟩)
      (fun _ _ _ => ⟨witness_isCut_zero _, witness_isCut_zero _⟩)
      (fun _ _ _ => ⟨witness_isCut_zero _, witness_isCut_zero _⟩)
      (fun _ _ _ _ => ⟨rfl, rfl⟩) (by simp) (by simp) (by simp) (by simp)
      (fun _ _ _ i j _ => ⟨rfl, rfl⟩)
  refine privateRowsColumnsZero_of_strip (t := 1) (large := fun a l => a = 0 ∧ l = 1) (R := 1)
    (R' := 1) (LH := 0) (LT := 0) (UH := 1) (UT := 1) (UH' := 1) (UT' := 1) (H := 1)
    rfl (by norm_num) hPR witness_stripBounds
    (fun _ _ _ => ⟨witness_isCut_zero _, witness_isCut_zero _⟩) ?_
    (fun a l h => ⟨by omega, by omega⟩) ?_ ?_
  · intro i hi hcov
    exact absurd ⟨0, 1, ⟨rfl, rfl⟩, by omega, by omega⟩ hcov
  · rw [inv_one]; exact (griddedBelow_iff (by norm_num)).2 ⟨1, by simp [AgreeBelow.refl]⟩
  · rw [inv_one]; exact (griddedBelow_iff (by norm_num)).2 ⟨1, by simp [AgreeBelow.refl]⟩

end SkewRestorationClock.Grid
