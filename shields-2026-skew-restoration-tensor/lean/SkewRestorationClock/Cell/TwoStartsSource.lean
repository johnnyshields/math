/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/TwoStartsSource.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.CaseInputs

/-!
# The source side of the variation in `lem:two-starts`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:two-starts`): "In the source the positive rows at start and end are initial by
`lem:strip` and the neutral inclusion.  Hence the projected expression is constant along the
variation: ... the others use fixed projected rows and fixed initial data."

`hS_of_source_fixed`: if the source heads are `A_σ + e g_σ` with the initial head `A_σ` and the rows
`g_σ` fixed by the derivation, the sum over the two readings of the edge expressions
`edV` of the source heads, evaluated at a fixed driver `u` and a fixed input `x`, is fixed, so its
derivative lies in `𝕂 e`: this is the field `hS` of `startVariation_of_blocks`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open PowerSeries Matrix SkewRestorationClock.Operators

variable {K : Type*} [Field K] {w : ℕ} {D : Derivation ℤ K K}

theorem fixedM_add_row {A : Matrix (Fin (w + 1)) (Fin (w + 1)) K} {g : Fin (w + 1) → K}
    (hA : FixedM D A) (hg : FixedV D g) :
    FixedM D (A + Matrix.vecMulVec (e0 w) g) := by
  intro i j
  simp only [Matrix.add_apply, Matrix.vecMulVec_apply, map_add, hA i j, zero_add,
    Derivation.leibniz, hg j, smul_eq_mul, mul_zero]
  have : D (e0 w i) = 0 := by
    unfold e0; by_cases h : i = 0
    · subst h; simp [Derivation.map_one_eq_zero]
    · simp [Pi.single_apply, h]
  simp [this]

theorem fixedV_edV {B' B B1 : Matrix (Fin (w + 1)) (Fin (w + 1)) K} {u x : Fin (w + 1) → K}
    (h' : FixedM D B') (h : FixedM D B) (h1 : FixedM D B1) (hu : FixedV D u) (hx : FixedV D x) :
    FixedV D (edV B' B B1 u x) := by
  unfold edV
  have hBx : FixedV D (B *ᵥ x) := FixedV.mulVec h hx
  have hB1u : FixedV D (B1 *ᵥ u) := FixedV.mulVec h1 hu
  refine FixedV.sub (FixedV.add (FixedV.mulVec h' (hu.rm (hx.sub hBx))) (hB1u.rm hBx))
    (FixedV.mulVec h' (hB1u.rm hx))

/-- **`hS` of `startVariation_of_blocks` for fixed source heads.** -/
theorem hS_of_source_fixed (A : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (g1 g2 : ℤˣ → Fin (w + 1) → K) (hA : ∀ σ, FixedM D (A σ)) (hg1 : ∀ σ, FixedV D (g1 σ))
    (hg2 : ∀ σ, FixedV D (g2 σ)) {u : Fin (w + 1) → K} (hu : FixedV D u)
    (x : Fin (w + 1) → K) (hx : FixedV D x) :
    InKe w (dv D (edV (A 1 + Matrix.vecMulVec (e0 w) (g2 1))
        (A 1 + Matrix.vecMulVec (e0 w) (g1 1)) (A 1 + Matrix.vecMulVec (e0 w) (g1 1)) u x +
      edV (A (-1) + Matrix.vecMulVec (e0 w) (g2 (-1)))
        (A (-1) + Matrix.vecMulVec (e0 w) (g1 (-1)))
        (A (-1) + Matrix.vecMulVec (e0 w) (g1 (-1))) u x)) := by
  have f : ∀ σ, FixedV D (edV (A σ + Matrix.vecMulVec (e0 w) (g2 σ))
      (A σ + Matrix.vecMulVec (e0 w) (g1 σ)) (A σ + Matrix.vecMulVec (e0 w) (g1 σ)) u x) :=
    fun σ => fixedV_edV (fixedM_add_row (hA σ) (hg2 σ)) (fixedM_add_row (hA σ) (hg1 σ))
      (fixedM_add_row (hA σ) (hg1 σ)) hu hx
  rw [((f 1).add (f (-1))).dv_eq]
  exact ⟨0, by simp⟩

end SkewRestorationClock.Cell
