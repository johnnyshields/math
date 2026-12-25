/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CutDomains.Levels

/-!
# Translation by `b` inside a childless item, leading list of least period `b`

The descent of `lem:two-cuts` runs on the outer word and holds in every domain.  In an item word
with no item wider than `b + c` the smallest-domain entries are the entries of its own
comparison, so the entries of that comparison translate by `b`, with no condition on the span of
the item.

* `entries_translate_of_childless`.
-/

namespace SkewExistenceAyb.Tests

open SkewExistenceAyb SkewExistenceAyb.Columns SkewExistenceAyb.Placements
  SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Boxes SkewExistenceAyb.CutDomains SkewGluing
  SkewRestorationClock.Words Function

variable {N b c A C : ℕ} {F G : Diagram} {B : ZMod b → HField} {h : Coequal F G N}
  {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0}

/-- **The individual entries of a childless domain translate by `b`**: at reaches below `b` with
both endpoints private, and at reaches from `b` on with one. -/
theorem entries_translate_of_childless (H : CutHeading h hreach b c A C B)
    {D D' : Diagram} {l a : ℕ} {k : Coequal D D' l}
    {kr : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent k.xM i j = 0}
    (S : Sub h hreach b c B k kr a)
    (narrow : ∀ s w, IsPositiveItem (wordX D) (wordY D) s (s + w) → s + w < l → w ≤ b + c)
    {y r : ℕ} (r0 : 0 < r) (fit : y + b + r ≤ l)
    (short : r < b → (y : ZMod b) ≠ 0 ∧ (y : ZMod b) + r ≠ c)
    (long : b ≤ r → (y : ZMod b) ≠ 0 ∨ (y : ZMod b) + r ≠ c) :
    SkewExistenceAyb.ent (cM k.left k.span_left) y (l - (y + r))
      = SkewExistenceAyb.ent (cM k.left k.span_left) (y + b) (l - (y + b + r)) := by
  have root : ∀ x j : ℕ, domEntry (b + c) D k.left x j
      = SkewExistenceAyb.ent (cM k.left k.span_left) x (l - j) := fun x j =>
    domEntry_root k.left k.span_left fun s w W => by
      have := narrow s w W.1 (k.span_left ▸ W.2.1)
      have := W.2.2.1
      omega
  rw [← root, ← root]
  exact reach_translate H S r0 fit short long

end SkewExistenceAyb.Tests
