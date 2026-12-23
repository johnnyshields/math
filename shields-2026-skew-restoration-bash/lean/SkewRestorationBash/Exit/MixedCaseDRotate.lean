/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonMixedTurn
import SkewRestorationBash.Exit.MixedOccupancyCount
import SkewRestorationBash.Exit.OneTailNonAsymmetricCases

/-!
# The all-east mixed (d) reading is the mixed (c) reading of the rotated chart

Whole rotation exchanges the attachment cases `c` and `d` and preserves source minimality, the
ribbon shape of the outer, the nonemptiness of the mark and the span of the outer.  A source-minimal
chart of case `d` therefore rotates to a source-minimal chart of case `c` whose parent is the
rotated parent, and every statement proved for the case-`c` source of the all-east chain applies to
it.  The all-east condition transfers because the turned coarse bit at \(j\) is the forward bit at
\(M-j\) (`turned_bit_eq_forward`).

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner SkewAreaInduction

/-- Source minimality is invariant under translation of the source. -/
theorem isSourceMinimal_of_translate {χ : Chart} {P : Diagram} {v : ℤ × ℤ}
    (hχ : χ.IsSourceMinimal (translate v P)) : χ.IsSourceMinimal P :=
  ⟨hχ.1, (Chart.isChartOf_translate_iff χ P v).mp hχ.2.1, fun χ' h' hc' =>
    hχ.2.2 χ' h' ((Chart.isChartOf_translate_iff χ' P v).mpr hc')⟩

/-- **The rotated chart of a source-minimal chart is source-minimal at its own parent.** -/
theorem isSourceMinimal_rotate_parent {χ : Chart} (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) :
    χ.rotate.IsSourceMinimal (χ.rotate.ω.compose χ.rotate.D) := by
  have h := isSourceMinimal_rotate hχ
  obtain ⟨t, ht⟩ := h.2.1
  rw [ht] at h
  exact isSourceMinimal_of_translate h

/-- **A case-(d) source rotates to a case-(c) source with the all-east hypotheses of the mixed
chain.**  The rotated chart is source-minimal at its own parent, has a ribbon outer, a nonempty
mark of case `c`, and every interior coarse bit of its outer is false when the original source is
all-east in both directions. -/
theorem mixed_d_rotate_package {χ : Chart} (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hW : χ.ω.W.Nonempty) (hd : χ.ω.case = .d)
    (hAE : OneTailAllEast χ) :
    χ.rotate.IsSourceMinimal (χ.rotate.ω.compose χ.rotate.D) ∧
      SkewRibbonPeriod.interior χ.rotate.D = ∅ ∧ χ.rotate.ω.W.Nonempty ∧
      χ.rotate.ω.case = .c ∧ span χ.rotate.D = span χ.D ∧
      ∀ j : ℕ, 0 < j → j < span χ.rotate.D → ordinarySourceLiveBit χ.rotate.D j = false := by
  refine ⟨isSourceMinimal_rotate_parent hχ, interior_rotate_eq_empty hχ.1.1 hI,
    rotate_W_nonempty hW, (by change χ.ω.case.rotate = .c; rw [hd]; rfl), span_rotate, fun j hj hjM => ?_⟩
  have hM : span χ.rotate.D = span χ.D := span_rotate
  exact (hAE j hj (by omega)).2

end SkewRestorationBash
