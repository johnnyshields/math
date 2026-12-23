/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymRoot

/-!
# The calibrated root is unique

The evaluation `noTailTopEval w` is injective for positive width, so two roots `α`, `α'` with the
same value of `noTailTopEval w (X - C α)` are equal.
-/

open scoped Polynomial

namespace SkewRestorationBash

open Polynomial

/-- Two selected roots with the same monic value are equal. -/
theorem root_unique {w : ℕ} (hw : 0 < w) {α α' : markedCapLowerField w} {v : _}
    (h : noTailTopEval w (X - C α) = v) (h' : noTailTopEval w (X - C α') = v) : α = α' := by
  have he : Function.Injective (noTailTopEval w) :=
    positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hw)
  have := he (h.trans h'.symm)
  have hC : (C α : (markedCapLowerField w)[X]) = C α' := by
    have := congrArg (fun p => X - p) this
    simpa using this
  exact C_injective hC

end SkewRestorationBash
