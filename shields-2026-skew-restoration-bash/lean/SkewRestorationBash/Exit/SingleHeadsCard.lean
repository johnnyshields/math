/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleSetting
import SkewRestorationBash.Exit.MultiplePacked

/-!
# At most one current head per reading

Interior components with the same least content are equal, so a parent has at most one current
head at a grid.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

theorem currentHeads_subsingleton {ω : MarkedInner} {H : Diagram} {j : ℕ}
    (hI : IsSkew (SkewRibbonPeriod.interior H)) :
    (currentHeads ω H j : Set Diagram).Subsingleton := fun Y hY Y' hY' => by
  have h1 := mem_currentHeads.mp hY
  have h2 := mem_currentHeads.mp hY'
  exact component_eq_of_minContent_eq hI h1.1 h2.1 (h1.2.trans h2.2.symm)

theorem currentHeads_card_le_one {ω : MarkedInner} {H : Diagram} {j : ℕ}
    (hI : IsSkew (SkewRibbonPeriod.interior H)) : (currentHeads ω H j).card ≤ 1 :=
  Finset.card_le_one.mpr fun Y hY Y' hY' => currentHeads_subsingleton hI hY hY'

end SkewRestorationBash
