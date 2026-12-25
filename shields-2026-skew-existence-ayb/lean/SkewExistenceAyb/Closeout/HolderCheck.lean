/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Layers.HolderPaper
import SkewExistenceAyb.Layers.SideWitness
import SkewExistenceAyb.Closeout.SubstitutedWitness

/-!
# Items 2 and 3 of `lem:holder-price` on one instance

`holder_item2` and `holder_item3` applied to the coequal pair of span `12` of
`Layers/SideWitness.lean`, with `T = 1`, `b = H = 2`.
-/

namespace SkewExistenceAyb.Closeout

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb SkewExistenceAyb.Layers
open PowerSeries (coeff)

theorem holder_items_apply :
    ∃ (F : Diagram) (h : Coequal F (rotate F) 12),
      (∀ E (J : ItemOf F 4 2 E), uA J.connected 1 = uA h.left 1) ∧
      (∀ i j, 0 < i → i < 2 → 0 < j → j ≤ 12 - 4 →
        ent (cM h.left h.span_left) (4 + i) (12 - (4 + j))
          = ent (cM h.left h.span_left) i (12 - j)) := by
  obtain ⟨F, D, h, I, ew, active, first, below, visible, s₁, s₂, miss⟩ := paper_instance
  have subs : ∀ r ≤ 12, ∀ c ≤ 12, ent h.xM r c
      = SkewExistenceAyb.Slab.subst 1 (ent h.xM) r c := fun r _ c _ => (subst_one _ r c).symm
  have two := holder_item2 (b := 2) (T := 1) h I (map_one _) le_rfl ew active first (ent h.xM)
    below subs s₁ s₂ 2 rfl miss
  have three := holder_item3 (b := 2) (T := 1) h I (map_one _) one_lt_two le_rfl ew active first
    (ent h.xM) below subs visible
  exact ⟨F, h, (two 1 one_pos one_lt_two).2.1, fun i j i0 ib j0 jn => (three.2.1 i j i0 ib j0 jn).1⟩

end SkewExistenceAyb.Closeout
