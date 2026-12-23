/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.PrivateRawForm
import SkewRestorationBash.Exit.ProperDetFactor
import SkewRestorationBash.OrdinaryBalancedPrivate
import SkewRestorationBash.OrdinaryBalancedPrivateCorners

/-!
# The offset-`B` entries of a window change over one determinant

For two private windows of one read, with the greatest displacement of their difference at most
`B`, every entry on the offset-`B` diagonal of the normalized difference is the physical image of a
difference of two numerators over the common proper determinant of the read.  The numerators are
weighted homogeneous of weight `properWeight - B`, and vanish when that weight is negative.

Sorry-free.
-/

open scoped Matrix
open MvPolynomial

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

variable {N : ℕ}

/-- **An offset-`B` entry of the difference of two windows, over the proper determinant.** -/
theorem window_entry_form (R : NoTailRead N) {w' a b B : ℕ}
    (ha : a + (w' + 1) ≤ N + 1) (hb : b + (w' + 1) ≤ N + 1)
    (a₀ : HasPhysicalSquareCutBefore R.diagram a)
    (a₁ : HasPhysicalSquareCutBefore R.diagram (a + (w' + 1)))
    (b₀ : HasPhysicalSquareCutBefore R.diagram b)
    (b₁ : HasPhysicalSquareCutBefore R.diagram (b + (w' + 1)))
    (hcut : BalancedPrivateUpperCut B (noTailWindow R b (w' + 1) - noTailWindow R a (w' + 1)))
    (i k : Fin (w' + 1)) (hik : k.val = i.val + B) :
    ∃ Num : Lambda,
      (noTailWindow R b (w' + 1) - noTailWindow R a (w' + 1)) i k =
        positiveRawEmbedding (originalMap Num / originalMap (properJT R).det) ∧
      (∀ d : ℕ, (d : ℤ) = properWeight R - B → IsWeightedHomogeneous rawWeight Num d) ∧
      (properWeight R - B < 0 → Num = 0) := by
  obtain ⟨-, hd⟩ := ordinary_balanced_actual_raw_diagonal R ha hb a₀ a₁ b₀ b₁ hcut
  rw [hd i k hik]
  obtain ⟨N₁, h₁, w₁, z₁⟩ := private_raw_entry_form R (strideWindow ha i) (strideWindow ha k)
  obtain ⟨N₂, h₂, w₂, z₂⟩ := private_raw_entry_form R (strideWindow hb i) (strideWindow hb k)
  have e1 : (((strideWindow ha k : Fin (N + 1)) : ℕ) : ℤ) - (((strideWindow ha i : Fin (N + 1)) : ℕ) : ℤ)
      = B := by
    change ((a + k.val : ℕ) : ℤ) - ((a + i.val : ℕ) : ℤ) = B
    push_cast; omega
  have e2 : (((strideWindow hb k : Fin (N + 1)) : ℕ) : ℤ) - (((strideWindow hb i : Fin (N + 1)) : ℕ) : ℤ)
      = B := by
    change ((b + k.val : ℕ) : ℤ) - ((b + i.val : ℕ) : ℤ) = B
    push_cast; omega
  refine ⟨N₂ - N₁, ?_, ?_, ?_⟩
  · simp only [Matrix.sub_apply, Matrix.submatrix_apply]
    rw [h₂, h₁, ← map_sub, ← sub_div, ← map_sub]
  · intro d hd'
    have hd1 := w₁ d (by rw [e1]; exact hd')
    have hd2 := w₂ d (by rw [e2]; exact hd')
    exact hd2.sub hd1
  · intro hneg
    rw [z₁ (by rw [e1]; exact hneg), z₂ (by rw [e2]; exact hneg), sub_self]

end SkewRestorationBash
