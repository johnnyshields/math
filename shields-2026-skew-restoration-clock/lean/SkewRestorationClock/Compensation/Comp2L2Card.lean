/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Windows.BordersWinL2Pitch

/-!
# The component of two blocks has exactly two varying residues

At the component `[3, 11]` of `l2Mate` (`p = 3`, `w = 2`, `l = 2`) the set of labeled residues
modulo `3` that vary on the words of the component has exactly two elements, the cardinality
asserted by `PitchConclusion` (`l2_varies_eq_two`); `l2_varies_le_two` of `BordersWinL2Pitch` is the
bound that `coveredHeadAt_of_component_varies` takes.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Cell

theorem l2_varies_eq_two : (diagramVariesSet (compProfile l2Mate_comp).cells 3).card = 2 := by
  have hspan : span (compProfile l2Mate_comp).cells = 8 := by
    rw [Prof.span_cells]; exact (span_compProfile l2Mate_comp)
  have e : diagramVariesSet (compProfile l2Mate_comp).cells 3 = variesSet 8 3 l2Xf l2Yf := by
    unfold diagramVariesSet variesSet
    rw [hspan]
    refine Finset.filter_congr fun a _ => varies_congr (fun k hk => (l2_comp_words k hk).1)
      (fun k hk => (l2_comp_words k hk).2) a.1 a.2
  rw [e]
  decide +kernel

end SkewRestorationClock.Windows
