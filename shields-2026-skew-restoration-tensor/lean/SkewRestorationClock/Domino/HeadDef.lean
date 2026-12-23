/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/HeadDef.lean (neutral strip)
import SkewRestorationClock.Domino.PeriodSumAny

/-!
# The head data of a strip

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`lem:lift-horizon`): "On the last head their support lists are contained in the neutral ones."

`HeadData w S`: the finite proper data of the strip `S` on the head `[2p, 2p + w]` of its
`2p + w + 1` positions: the selected columns there have phase in the neutral list, the finite rows
`2p + i`, `i < w`, of the neutral rows are present, and the neutral lists have the same number of
members at positions `≤ w`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset

variable {p : ℕ}

/-- The number of elements of `S` that are at most `x`. -/
def cnt (S : Finset (Fin p)) (x : ℕ) : ℕ := (S.filter fun c : Fin p => (c : ℕ) ≤ x).card

/-- The head lists with the rows below `w` only (the row `2p + w` of the proper square is deleted). -/
def HeadData (w : ℕ) : AnyStrip LambdaField p jtSeries → Prop
  | .inp S => 2 * p + w ≤ S.m ∧
      (∀ k : Fin (S.m + 1), 2 * p ≤ (k : ℕ) → (k : ℕ) ≤ 2 * p + w → k ∈ S.Cf →
        ∃ c ∈ S.C, (c : ℕ) = k % p) ∧
      (∀ i ∈ S.I, (i : ℕ) < w → ∃ k ∈ S.If, (k : ℕ) = 2 * p + i) ∧ cnt S.I w = cnt S.C w
  | .out S => 2 * p + w ≤ S.m ∧
      (∀ k : Fin (S.m + 1), 2 * p ≤ (k : ℕ) → (k : ℕ) ≤ 2 * p + w → k ∈ S.Cf →
        ∃ c ∈ S.C, (c : ℕ) = k % p) ∧
      (∀ i ∈ S.I, (i : ℕ) < w → ∃ k ∈ S.If, (k : ℕ) = 2 * p + i) ∧ cnt S.I w = cnt S.C w

end SkewRestorationClock.Domino
