/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Tied2NeighborsA
import SkewRestorationClock.Operators.HeadsSplitInternal

/-!
# The reflection `δ_{M-i} = -δ_i` of a split of heads

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:neighbors`): "`X_{M-i} = -X_i^*`, `δ_{M-i} = -δ_i`".

For `HeadSplit.ofHeads` (so for the split of `internalSplit`) with `B_{M-i}^+ = (B_i^-)^*`, the corners
satisfy `λ^+_{M-i} = μ_i - λ^+_i` and `μ_{M-i} = μ_i`, hence `δ_{M-i} = -δ_i`
(`ofHeads_delta_refl`).  The boundary indices `0`, `M` are covered by `Bp' 0 = A`, `Bp' M = A`, `μ' = 0`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix

variable {K : Type*} [Field K] {w : ℕ}

/-- **`δ_{M-i} = -δ_i` for the split of a family of heads closed under the star duality.** -/
theorem ofHeads_delta_refl {W : K⟦X⟧} (hW : constantCoeff W ≠ 0) (M : ℕ)
    (A : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (Bp Bm : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) K) (μ : ℕ → K)
    (hpair : ∀ i, Bp i + Bm i = A + adj (gram w W) A + μ i • E0 w W)
    (hs : ∀ i, i ≤ M → Bp (M - i) = adj (gram w W) (Bm i)) :
    ∀ i, i ≤ M → (HeadSplit.ofHeads hW M A Bp Bm μ hpair).delta (M - i) =
      -(HeadSplit.ofHeads hW M A Bp Bm μ hpair).delta i := by
  classical
  intro i hi
  have hGu := isUnit_det_gram (w := w) hW
  have hsym := gram_symm (w := w) W
  have hB : ∀ j, Bm j = A + adj (gram w W) A + μ j • E0 w W - Bp j := fun j => by
    rw [← hpair j]; abel
  have hcB : ∀ j, corner (Bm j) = corner A + corner A + μ j * constantCoeff W - corner (Bp j) := fun j => by
    have e := corner_E0 (w := w) W
    have ca := corner_adj hW A
    unfold corner at e ca ⊢
    rw [hB j]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, e, ca]
  -- the star duality at `i` and `M - i`
  have h1 : corner (Bp (M - i)) = corner (Bm i) := by rw [hs i hi, corner_adj hW]
  have h2 : corner (Bp i) = corner (Bm (M - i)) := by
    have := hs (M - i) (by omega)
    rw [show M - (M - i) = i by omega] at this
    rw [this, corner_adj hW]
  have hμ : μ (M - i) * constantCoeff W = μ i * constantCoeff W := by
    have a := hcB i
    have b := hcB (M - i)
    linear_combination a - b + h1 - h2
  have hμ' : μ (M - i) = μ i := mul_right_cancel₀ hW hμ
  unfold HeadSplit.delta
  simp only [HeadSplit.ofHeads]
  rw [corner_sub, corner_sub, h1, hcB i, hμ']
  field_simp
  ring

end SkewRestorationClock.Operators
