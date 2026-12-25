/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.Ends
import SkewExistenceAyb.Boundary.Coframe

/-!
# `subsec:upper-chain`: the comparisons needed for the upper tests

The three actual comparisons on a board `A` of span `N` at the step `b` and positive width `c`,
with all their conditions.  These are definitions.
-/

namespace SkewExistenceAyb.History

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb

/-- A positive item `[a, a + l]` of `A` contained in no other. -/
def MaximalItem (A : Diagram) (a l : ℕ) : Prop :=
  ∀ a' l' D, ItemOf A a' l' D → a' ≤ a → a + l ≤ a' + l' → a' = a ∧ l' = l

/-- A weak head `[a, a + c]` of `A` contained in the initial head: cut on both sides, the initial
head is cut, and its boundary sets contain those of the weak head. -/
structure WeakHead (A : Diagram) (c a : ℕ) : Prop where
  before : IsCut A (a - 1)
  after : IsCut A (a + c)
  initial : IsCut A c
  outputs : ∀ k ≤ c, a + k ∈ boundaryY A → k ∈ boundaryY A
  inputs : ∀ k, 1 ≤ k → k ≤ c → k ∈ boundaryX A → a + k ∈ boundaryX A

/-- The pieces following the head agree with the initial ones, through their real closures, at
every opening before offset `b`: each is an item at `a + i` exactly when it is one at `i`, with the
same width and intrinsic word.  A following piece needs a cut before its opening; the openings
`i ≤ c` lie in the head itself, which is compared by `WeakHead`, where the weak head is contained
in the initial head and need not equal it. -/
def FollowingAgree (A : Diagram) (b c a : ℕ) : Prop :=
  ∀ i w D, c < i → i < b → (ItemOf A (a + i) w D ↔ ItemOf A i w D)

/-- A weak interval through `b + c` at `a` admits one added bit giving a positive prefix `W` of
final excess one, whose input agrees with the initial one below `b`. -/
def OneAddedBit (A : Diagram) (hA : IsConnectedSkew A) (b c a : ℕ) : Prop :=
  ∃ (W : Diagram) (hW : IsConnectedSkew W) (j : ℕ), span W = b + c + 1 ∧ j ≤ b + c ∧
    (∀ k ≤ b + c, k ∈ boundaryY W ↔ a + k ∈ boundaryY A ∨ k = j) ∧
    ∀ k < b, uA hW k = uA hA k

/-- The weak placement at `a`: either alternative of the third comparison. -/
def WeakPlacement (A : Diagram) (hA : IsConnectedSkew A) (b c a : ℕ) : Prop :=
  (WeakHead A c a ∧ FollowingAgree A b c a) ∨ OneAddedBit A hA b c a

/-- **The comparisons needed for the upper tests** on the board `A`. -/
inductive UpperComparison (A : Diagram) (hA : IsConnectedSkew A) (N b c : ℕ) : Prop where
  /-- A maximal proper item of width at least `2 b + c`, margins at least `b`, `M ≥ 5`. -/
  | longer (a l : ℕ) (D : Diagram) : CalibratedItem A hA b a l D → MaximalItem A a l →
      2 * b + c ≤ l → b ≤ a → a + l + b ≤ N → 5 * b + c ≤ N → UpperComparison A hA N b c
  /-- A maximal proper item of width `b + c` with `b ∣ a, N - a - l`, margins at least `b`, one at
  least `2 b`, both gauges one below `b`, `M ≥ 4`. -/
  | leaf (a : ℕ) (D : Diagram) : CalibratedItem A hA b a (b + c) D → MaximalItem A a (b + c) →
      b ∣ a → b ∣ N - (a + (b + c)) → b ≤ a → a + (b + c) + b ≤ N →
      (2 * b ≤ a ∨ a + (b + c) + 2 * b ≤ N) → 4 * b + c ≤ N → UpperComparison A hA N b c
  /-- Weak placements on the heading at `a` and on the true turn at `a'`, multiples of `b`, with
  `b ≤ a, a'` and `3 b + c ≤ N - a' - a`. -/
  | copies (a a' : ℕ) : b ∣ a → b ∣ a' → b ≤ a → b ≤ a' → a + a' + 3 * b + c ≤ N →
      WeakPlacement A hA b c a → WeakPlacement (rotate A) (isConnectedSkew_rotate hA) b c a' →
      UpperComparison A hA N b c

end SkewExistenceAyb.History
