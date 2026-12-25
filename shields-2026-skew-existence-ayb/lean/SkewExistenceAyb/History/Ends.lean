/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.LocalBlock

/-!
# `prop:short-history`: the end objects

The three end objects of `subsec:cutoff-geometry` at the step `b` and physical width `c`, on a
connected word `A`: a calibrated longer interval, a calibrated single leaf, or two weak end copies
with their following pieces.  These are definitions; that one of them exists is not proved here.
-/

namespace SkewExistenceAyb.History

open SkewGluing

/-- A positive item `[a, a + l]` of `A`, with intrinsic word `D`, both of whose gauges are one
through `b - 1`. -/
structure CalibratedItem (A : Diagram) (hA : IsConnectedSkew A) (b a l : ℕ) (D : Diagram) :
    Prop where
  item : ItemOf A a l D
  nu_one : ∀ n, 0 < n → n < b → PowerSeries.coeff n (item.nu hA) = 0
  mu_one : ∀ n, 0 < n → n < b → PowerSeries.coeff n (item.mu hA) = 0

/-- **A calibrated longer interval** at `a`: width at least `2 b + c`. -/
def HasLongerInterval (A : Diagram) (hA : IsConnectedSkew A) (b c a : ℕ) : Prop :=
  ∃ l D, 2 * b + c ≤ l ∧ CalibratedItem A hA b a l D

/-- **A calibrated single leaf** at `a`: width `b + c`, with cuts after `c` and before `b`. -/
def HasSingleLeaf (A : Diagram) (hA : IsConnectedSkew A) (b c a : ℕ) : Prop :=
  (∃ D, CalibratedItem A hA b a (b + c) D) ∧ IsCut A (a + c) ∧ IsCut A (a + b - 1)

/-- **A weak end copy** at `a` with its following piece: cuts before the head `[a, a + c]`, after
it, and before `a + b`. -/
structure WeakCopy (A : Diagram) (b c a : ℕ) : Prop where
  before : IsCut A (a - 1)
  after : IsCut A (a + c)
  following : IsCut A (a + b - 1)

/-- **The end alternatives** at the two origins `Q` and `Z = m - Q`. -/
inductive EndAlternative (A : Diagram) (hA : IsConnectedSkew A) (b c Q Z : ℕ) : Prop where
  | longer : HasLongerInterval A hA b c Q → EndAlternative A hA b c Q Z
  | leaf : HasSingleLeaf A hA b c Q → EndAlternative A hA b c Q Z
  | copies : WeakCopy A b c Q → WeakCopy A b c Z → EndAlternative A hA b c Q Z

end SkewExistenceAyb.History
