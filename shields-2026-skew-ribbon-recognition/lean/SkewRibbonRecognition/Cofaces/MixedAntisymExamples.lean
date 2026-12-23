/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Cofaces.MixedAntisym

/-!
# Consistency examples for the antisymmetrization

`q1Raw_of_antisym` is not vacuous, and its antisymmetry hypothesis is used: with `e₁ = -e₀` the
hypotheses are satisfiable by a nonzero array, and with `e₁ = e₀` they are satisfiable with a
nonzero baseline while the conclusion fails.

Sorry-free.
-/

namespace SkewRibbonRecognition

/-- Non-vacuity: `M = 3`, the all-ones array, `ρ = 1`, `c = 1`, `e₀ = 1`, `e₁ = -1`, `T = 0`. -/
example : Q1Raw 3 (fun _ _ => (1 : ℚ)) (fun _ => 1) (fun _ => -1) 1 1 := by
  refine q1Raw_of_antisym 3 _ _ _ 1 (fun _ => 1) ⟨fun _ => by simp, fun _ => by simp⟩
    (by norm_num) 1 1 0 0 ?_ ?_ rfl
  · show Q1Val 3 _ _ _ 1 1 = 0
    unfold Q1Val
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
    split_ifs <;> simp
  · show Q1Val 3 _ _ _ 1 1 = 0
    unfold Q1Val
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
    split_ifs <;> simp

/-- The hypotheses are satisfiable by a nonzero array. -/
example : Q1Val 3 (fun _ _ => (1 : ℚ)) (fun _ => 1) (fun _ => -1) 1 1 = 0 := by
  unfold Q1Val
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
  split_ifs <;> simp

/-- Negative control: with `e₁ = +e₀` the two instance equations hold with the same nonzero
baseline `T = 2`, and `Q1Raw` fails. -/
example : Q1Val 3 (fun _ _ => (1 : ℚ)) (fun _ => 1) (fun _ => 1) 1 1 = 2 ∧
    ¬ Q1Raw 3 (fun _ _ => (1 : ℚ)) (fun _ => 1) (fun _ => 1) 1 1 := by
  have h : Q1Val 3 (fun _ _ => (1 : ℚ)) (fun _ => 1) (fun _ => 1) 1 1 = 2 := by
    unfold Q1Val
    simp [Finset.sum_range_succ, show Finset.Icc 1 3 = {1, 2, 3} by decide]
    norm_num
  refine ⟨h, fun hq => ?_⟩
  have := (Q1Raw_iff_val _ _ _ _ _ _).mp hq
  rw [h] at this
  norm_num at this

end SkewRibbonRecognition
