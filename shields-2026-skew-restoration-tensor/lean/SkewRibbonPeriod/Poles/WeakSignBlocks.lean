-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Poles/WeakSignBlocks.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Poles/WeakSignBlocks.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Poles/WeakSignBlocks.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Poles.WeakSignBasic

/-!
# Block and corner decompositions of weak Jacobi--Trudi determinants

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `lem:weak-sign`), the two reductions of its sign induction: a negative-zero
lower-left block splits the determinant and adds the exponent `η`, and a connected board has its
top-right entry as the unique largest label.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Matrix

section Split

variable {a b : ℕ} (X Y : Fin (a + b) → ℤ)

/-- Left block lists. -/
def leftL (X : Fin (a + b) → ℤ) : Fin a → ℤ := fun i => X (Fin.castAdd b i)

/-- Right block lists. -/
def rightL (X : Fin (a + b) → ℤ) : Fin b → ℤ := fun i => X (Fin.natAdd a i)

theorem etaSum_split (h : ∀ (i : Fin b) (j : Fin a), ¬ Y (Fin.castAdd b j) < X (Fin.natAdd a i)) :
    etaSum X Y = etaSum (leftL X) (leftL Y) + etaSum (rightL X) (rightL Y) := by
  unfold etaSum
  rw [Fin.sum_univ_add]
  simp_rw [Fin.sum_univ_add (f := fun j => if j ≤ _ ∧ Y j < X _ then 1 else 0)]
  have h1 : ∀ i : Fin a, ∑ j : Fin b, (if Fin.natAdd a j ≤ Fin.castAdd b i ∧
      Y (Fin.natAdd a j) < X (Fin.castAdd b i) then 1 else 0) = 0 := by
    intro i
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg]
    rintro ⟨h', -⟩
    rw [Fin.le_def] at h'
    simp at h'
    omega
  have h2 : ∀ i : Fin b, ∑ j : Fin a, (if Fin.castAdd b j ≤ Fin.natAdd a i ∧
      Y (Fin.castAdd b j) < X (Fin.natAdd a i) then 1 else 0) = 0 := by
    intro i
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg]
    rintro ⟨-, h'⟩
    exact h i j h'
  simp only [h1, h2, add_zero, zero_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    refine if_congr ?_ rfl rfl
    refine and_congr_left' ?_
    rw [Fin.le_def, Fin.le_def]
    simp
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    refine if_congr ?_ rfl rfl
    exact and_congr_left' (Fin.natAdd_le_natAdd_iff a)

theorem det_wMat_split (T : ℝ) (B : ℕ)
    (h : ∀ (i : Fin b) (j : Fin a), X (Fin.natAdd a i) < Y (Fin.castAdd b j)) :
    (wMat T B X Y).det =
      (wMat T B (leftL X) (leftL Y)).det * (wMat T B (rightL X) (rightL Y)).det := by
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv]
  have : (wMat T B X Y).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (wMat T B (leftL X) (leftL Y))
        (Matrix.of fun (i : Fin a) (j : Fin b) => hR T B (X (Fin.castAdd b i) - Y (Fin.natAdd a j)))
        0 (wMat T B (rightL X) (rightL Y)) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [wMat, leftL, rightL]
    exact hR_of_neg (by have := h i j; omega)
  rw [this, Matrix.det_fromBlocks_zero₂₁]

end Split

end SkewRibbonPeriod
