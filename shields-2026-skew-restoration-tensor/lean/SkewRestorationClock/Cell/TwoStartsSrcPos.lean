/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/TwoStartsSrcPos.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.TwoStartsSource

/-!
# The source edge sum of `lem:two-starts` from the positive rows alone

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:two-starts`): "In the source the positive rows at start and end are initial [...]
Hence the projected expression is constant along the variation: [...] the others use fixed projected
rows and fixed initial data."

Only the rows `i ≥ 1` of the source heads enter the projected edge expression.
`edV_row_shift`: if the heads `P` (the sender and the multiplier) and `Q` (the receiver) of an
edge expression agree off the first row with a matrix `N`, then `edV Q P P u x` and `edV N N N u x`
differ by a multiple of `e`, for every driver `u` and input `x`: the first rows of `P` and `Q`
cancel identically.  `inKe_dv_edV_sum_of_rows`: if two reads have such heads over matrices `N_σ`
fixed by a derivation, then the derivative of the sum over the two reads of the edge expressions, at
a fixed driver and a fixed input, lies in `𝕂 e`; the first rows of the source heads are not
required to be fixed.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open PowerSeries Matrix SkewRestorationClock.Operators

variable {K : Type*} [Field K] {w : ℕ} {D : Derivation ℤ K K}

/-- Two matrices that agree off the first row differ by `e ⊗ g`. -/
theorem exists_row_shift {P N : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    (h : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j, P i j = N i j) :
    ∃ g : Fin (w + 1) → K, P = N + Matrix.vecMulVec (e0 w) g := by
  refine ⟨fun j => P 0 j - N 0 j, ?_⟩
  ext i j
  by_cases hi : i = 0
  · subst hi; simp [Matrix.vecMulVec_apply, e0]
  · simp [Matrix.vecMulVec_apply, e0, hi, h i hi j]

/-- **The first rows of the heads of an edge expression cancel.**  For `P = N + e ⊗ g` and
`Q = N + e ⊗ h` the edge expression `edV Q P P u x` differs from `edV N N N u x` by a multiple of
`e`. -/
theorem edV_row_shift (N : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (g h u x : Fin (w + 1) → K) :
    ∃ c : K, edV (N + Matrix.vecMulVec (e0 w) h) (N + Matrix.vecMulVec (e0 w) g)
        (N + Matrix.vecMulVec (e0 w) g) u x = edV N N N u x + c • e0 w := by
  have hP : ∀ v : Fin (w + 1) → K,
      (N + Matrix.vecMulVec (e0 w) g) *ᵥ v = N *ᵥ v + (g ⬝ᵥ v) • e0 w := fun v => by
    rw [Matrix.add_mulVec, vecMulVec_mulVec']
  have hQ : ∀ v : Fin (w + 1) → K,
      (N + Matrix.vecMulVec (e0 w) h) *ᵥ v = N *ᵥ v + (h ⬝ᵥ v) • e0 w := fun v => by
    rw [Matrix.add_mulVec, vecMulVec_mulVec']
  refine ⟨h ⬝ᵥ (rm u (x - (N + Matrix.vecMulVec (e0 w) g) *ᵥ x)) -
    h ⬝ᵥ (rm ((N + Matrix.vecMulVec (e0 w) g) *ᵥ u) x) + (g ⬝ᵥ u) * (g ⬝ᵥ x), ?_⟩
  unfold edV
  rw [hQ, hQ, hP u, hP x]
  simp only [rm_add_left, rm_add_right, rm_sub_right, rm_smul_left, rm_smul_right, rm_e0_left,
    rm_e0_right, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub]
  module

/-- **`hS` of `startVariation_of_cells` from the positive rows of the source heads.**  Let the two
reads have heads `P₁, P₂` (at the first window of the edge) and `Q₁, Q₂` (at the second) that agree
off the first row with matrices `N₁, N₂` fixed by the derivation.  Then the derivative of the sum
over the two reads of `edV Q P P u x`, at a fixed driver and a fixed input, lies in `𝕂 e`. -/
theorem inKe_dv_edV_sum_of_rows {N₁ N₂ P₁ P₂ Q₁ Q₂ : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    (hN₁ : FixedM D N₁) (hN₂ : FixedM D N₂)
    (hP₁ : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j, P₁ i j = N₁ i j)
    (hP₂ : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j, P₂ i j = N₂ i j)
    (hQ₁ : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j, Q₁ i j = N₁ i j)
    (hQ₂ : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j, Q₂ i j = N₂ i j)
    {u x : Fin (w + 1) → K} (hu : FixedV D u) (hx : FixedV D x) :
    InKe w (dv D (edV Q₁ P₁ P₁ u x + edV Q₂ P₂ P₂ u x)) := by
  have key : ∀ {N P Q : Matrix (Fin (w + 1)) (Fin (w + 1)) K},
      (∀ i : Fin (w + 1), i ≠ 0 → ∀ j, P i j = N i j) →
      (∀ i : Fin (w + 1), i ≠ 0 → ∀ j, Q i j = N i j) →
      ∃ c : K, edV Q P P u x = edV N N N u x + c • e0 w := fun hP hQ => by
    obtain ⟨g, hg⟩ := exists_row_shift hP
    obtain ⟨h, hh⟩ := exists_row_shift hQ
    rw [hg, hh]
    exact edV_row_shift _ g h u x
  obtain ⟨c1, e1⟩ := key hP₁ hQ₁
  obtain ⟨c2, e2⟩ := key hP₂ hQ₂
  have f1 : FixedV D (edV N₁ N₁ N₁ u x) := fixedV_edV hN₁ hN₁ hN₁ hu hx
  have f2 : FixedV D (edV N₂ N₂ N₂ u x) := fixedV_edV hN₂ hN₂ hN₂ hu hx
  rw [e1, e2]
  have : edV N₁ N₁ N₁ u x + c1 • e0 w + (edV N₂ N₂ N₂ u x + c2 • e0 w) =
      (edV N₁ N₁ N₁ u x + edV N₂ N₂ N₂ u x) + (c1 + c2) • e0 w := by
    module
  rw [this, dv_add, (f1.add f2).dv_eq, zero_add, dv_smul, fixedV_e0.dv_eq, smul_zero, add_zero]
  exact ⟨D (c1 + c2), rfl⟩

end SkewRestorationClock.Cell
