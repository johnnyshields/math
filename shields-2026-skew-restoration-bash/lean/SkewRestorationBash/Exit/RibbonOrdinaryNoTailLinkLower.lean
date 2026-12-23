/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailLinkSplit
import SkewRestorationBash.OrdinaryNoTailsPanelAffine
import SkewRestorationBash.OrdinaryNoTailsGauge

/-!
# Lower-field entries of the window matrix and gauge conjugation

Every entry of the window raw matrix except the corner is the image of a lower-field letter,
and conjugation by the image of a lower-field gauge is the image of conjugation by that gauge.
-/

open scoped Matrix
open Polynomial

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

section Lower

variable {w : ℕ}
local notation "Low" => markedCapLowerField w

/-- Every entry of the window raw matrix other than the top corner is the image of a
lower-field letter. -/
theorem link_entry_map (i j : Fin (w + 1)) (h : i.val ≠ w ∨ j.val ≠ 0) :
    noTailLowerEmbedding w
        (Shields.toeplitzLower (livePhysicalLowerLetters w) (w + 1) i j) =
      physicalRawMatrix (w + 1) i j := by
  have het : (noTailTopEval w).comp Polynomial.C = noTailLowerEmbedding w := by
    ext x
    change positiveRawEmbedding (markedCapRawEval w (Polynomial.C x)) =
      positiveRawEmbedding ((algebraMap Low PhysicalCoframeField) x)
    exact congrArg positiveRawEmbedding (Polynomial.aeval_C (physicalCoframeLetters w) x)
  rw [← no_tail_full_eval w, Matrix.map_apply, ← het]
  change noTailTopEval w (C (Shields.toeplitzLower (livePhysicalLowerLetters w) (w + 1) i j)) =
    noTailTopEval w (affineHeadRaw w (livePhysicalLowerLetters w) i j)
  have hi := i.isLt
  have hne : i.val - j.val ≠ w := by omega
  by_cases hij : j.val ≤ i.val
  · simp only [Shields.toeplitzLower_apply, affineHeadRaw,
      ite_eq_left hij, ite_eq_right hne]
  · simp only [Shields.toeplitzLower_apply, affineHeadRaw,
      ite_eq_right hij, map_zero]

end Lower

section Gauge

variable {ι L K : Type*} [DecidableEq ι] [Fintype ι] [Field L] [Field K]

/-- Conjugation by the image of a gauge is the image of the conjugation. -/
theorem normalizedInverse_map (f : L →+* K) (G : (Matrix ι ι L)ˣ) (X : Matrix ι ι L) :
    normalizedInverse (Units.map f.mapMatrix.toMonoidHom G) (X.map f) =
      (normalizedInverse G X).map f := by
  change (↑(Units.map f.mapMatrix.toMonoidHom G)⁻¹ : Matrix ι ι K) * X.map f *
      (↑(Units.map f.mapMatrix.toMonoidHom G) : Matrix ι ι K) =
    ((↑G⁻¹ : Matrix ι ι L) * X * (↑G : Matrix ι ι L)).map f
  rw [Matrix.map_mul, Matrix.map_mul]
  rfl

/-- Conjugation is additive. -/
theorem normalizedInverse_add {R : Type*} [CommRing R] (G : (Matrix ι ι R)ˣ)
    (X Y : Matrix ι ι R) :
    normalizedInverse G (X + Y) = normalizedInverse G X + normalizedInverse G Y := by
  simp only [normalizedInverse, Matrix.mul_add, Matrix.add_mul]

/-- Conjugation commutes with scalars. -/
theorem normalizedInverse_smul {R : Type*} [CommRing R] (G : (Matrix ι ι R)ˣ) (x : R)
    (X : Matrix ι ι R) :
    normalizedInverse G (x • X) = x • normalizedInverse G X := by
  simp only [normalizedInverse, Matrix.mul_smul, Matrix.smul_mul]

end Gauge

end SkewRestorationBash
