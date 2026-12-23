/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.LiveCapAssembly

/-!
# Residue of a nonmatching head at the live pole (`lem:ordinary-live-cap`)

The producer of `LiveCapResidueBranch` quantifies over three things.
* `HasClearedLiveMatrix e α Q V`: a cleared numerator and a denominator regular at the root `α`
  whose specialization is `V`.
* `regular_head_cleared_live_matrix`: a head whose determinant is nonzero at `α` has residue `0`.
* `nonspanning_head_cleared_live_matrix`: a nonspanning head has residue `0` when its determinant
  is nonzero.

A nonmatching head is a head of one of these two kinds, and the zero-residue branch `hZ` of
`LiveCapResidueBranch.one` is exactly their common conclusion.
-/

open scoped BigOperators Matrix Polynomial

namespace SkewRestorationBash

open Polynomial

variable {L K : Type*} [Field L] [Field K] {w : ℕ}

/-- A nonmatching head of the live pole has zero cleared residue: either its determinant stays
nonzero at the selected root, or it is nonspanning with a nonvanishing determinant. -/
theorem nonmatching_head_zero_residue {I : Type*} [Fintype I] [DecidableEq I]
    (e : L[X] →+* K) (he : Function.Injective e) (α : L) (a : ℕ → L)
    (rows cols : I ↪ Fin (w + 1)) (g : (PowerSeries L[X])ˣ)
    (h : ((((affineHeadRaw w a).submatrix rows cols).det).eval α ≠ 0) ∨
      ((0 ∉ Set.range cols ∨ Fin.last w ∉ Set.range rows ∨
        ∃ c, 0 < c ∧ c ≤ w ∧
          HasSquareCutBefore (fun i => (rows i).val) (fun j => (cols j).val) c) ∧
        e ((affineHeadRaw w a).submatrix rows cols).det ≠ 0)) :
    HasClearedLiveMatrix e α (normalizedInverse (liveGauge w e g)
      (embeddedNegativeInverse rows cols
        (((affineHeadRaw w a).submatrix rows cols).map e)⁻¹)) 0 := by
  rcases h with hreg | ⟨hnon, hdet⟩
  · exact regular_head_cleared_live_matrix e he α (affineHeadRaw w a) rows cols g hreg
  · exact nonspanning_head_cleared_live_matrix e he α a rows cols g hnon hdet

end SkewRestorationBash
