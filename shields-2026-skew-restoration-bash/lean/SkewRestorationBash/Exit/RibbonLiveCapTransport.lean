/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonLiveCapCleared
import SkewRestorationBash.OrdinaryNoTailsPanelAffine

/-!
# Transport of a cleared residue between the derivative field and the physical field

A cleared live residue for a matrix over the positive derivative field, with the matrix in the
image of the physical coframe field, is a cleared live residue for the preimage over the
physical field with the pole evaluation `markedCapRawEval`.
-/

open scoped Matrix
open Polynomial

namespace SkewRestorationBash

open SkewAreaInduction

/-- Pull a cleared residue back along the injective positive embedding. -/
theorem hasClearedLiveMatrix_of_positive {w : ℕ} (α : markedCapLowerField w)
    (Q : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
    (V : Matrix (Fin (w + 1)) (Fin (w + 1)) (markedCapLowerField w))
    (h : HasClearedLiveMatrix (noTailTopEval w) α (Q.map positiveRawEmbedding) V) :
    HasClearedLiveMatrix (markedCapRawEval w) α Q V := by
  obtain ⟨N, d, hd, hN, hV⟩ := h
  refine ⟨N, d, hd, ?_, hV⟩
  have hinj : Function.Injective positiveRawEmbedding := positiveRawEmbedding.injective
  ext i j
  apply hinj
  have := congrFun (congrFun hN i) j
  simpa [noTailTopEval, Matrix.map_apply, Matrix.smul_apply, map_mul] using this

/-- Push a cleared residue forward along the positive embedding. -/
theorem hasClearedLiveMatrix_map_positive {w : ℕ} (α : markedCapLowerField w)
    (Q : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
    (V : Matrix (Fin (w + 1)) (Fin (w + 1)) (markedCapLowerField w))
    (h : HasClearedLiveMatrix (markedCapRawEval w) α Q V) :
    HasClearedLiveMatrix (noTailTopEval w) α (Q.map positiveRawEmbedding) V := by
  obtain ⟨N, d, hd, hN, hV⟩ := h
  refine ⟨N, d, hd, ?_, hV⟩
  ext i j
  have := congrArg positiveRawEmbedding (congrFun (congrFun hN i) j)
  simpa [noTailTopEval, Matrix.map_apply, Matrix.smul_apply, map_mul] using this

end SkewRestorationBash
