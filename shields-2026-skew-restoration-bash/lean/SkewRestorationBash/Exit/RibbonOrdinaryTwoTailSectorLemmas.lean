/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryCapLabels
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSector

/-!
# Consequences of the nonspanning two-tail sector

A nonspanning native zero board forces the lower phase strictly above the upper phase: the
internal cut of the zero board lies at a content \(k\) with \(t\le k<s\).
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- In the nonspanning two-tail sector, \(t<s\). -/
theorem twoTailSector_t_lt_s {χ : Chart} {F : Diagram} (hχ : χ.IsSourceMinimal F)
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSector χ.ω s t) : t < s := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hp : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  obtain ⟨hs, ht⟩ := ordinary_source_contact_flags hω hHH hp hph hTT.1 hTT.2.1 hχ.1.1
  obtain ⟨k, -, -, htk, hks, -⟩ := ordinary_nonspanning_zero_cut hω.nonemptyMark.2.1 hs ht hTT.2.2
  omega

end SkewRestorationBash
