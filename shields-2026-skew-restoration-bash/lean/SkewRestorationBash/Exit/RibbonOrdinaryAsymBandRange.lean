/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonLiveWindowNative
import SkewRestorationBash.Exit.RibbonOrdinaryAsymEmbedRange

/-!
# Windows with the same relative flags have the same band

Two cut windows of one whole proper board whose retained rows and columns sit at the same
relative positions have equal bands of the normalized inverse.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing MarkedInner
open SkewCoframeRigidity.Coframe (CohField)

variable {n : ℕ}

/-- Equal relative row and column flag sets give equal window bands. -/
theorem band_eq_of_window_flags (D : Diagram) (hD : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    {t t' d : ℕ} (ht : t + d ≤ n + 1) (ht' : t' + d ≤ n + 1)
    (hl : HasPhysicalSquareCutBefore D t) (hr : HasPhysicalSquareCutBefore D (t + d))
    (hl' : HasPhysicalSquareCutBefore D t') (hr' : HasPhysicalSquareCutBefore D (t' + d))
    (hrows : ∀ x : Fin d, strideWindow ht x ∈ Set.range (wholeProperRows (cellProfile D).2 hD) ↔
      strideWindow ht' x ∈ Set.range (wholeProperRows (cellProfile D).2 hD))
    (hcols : ∀ x : Fin d, strideWindow ht x ∈ Set.range (wholeProperCols (cellProfile D).2 hD) ↔
      strideWindow ht' x ∈ Set.range (wholeProperCols (cellProfile D).2 hD)) :
    (emptyRibbonPhysicalQ D hD).submatrix (strideWindow ht) (strideWindow ht) =
      (emptyRibbonPhysicalQ D hD).submatrix (strideWindow ht') (strideWindow ht') := by
  obtain ⟨hg, s, r, c, V, hAV, hVA, hR, hC, hQ, -, -⟩ := link_window_data' D hD ht hl hr
  obtain ⟨hg', s', r', c', V', hAV', hVA', hR', hC', hQ', -, -⟩ := link_window_data' D hD ht' hl' hr'
  rw [hQ, hQ']
  have e : embeddedNegativeInverse r c V = embeddedNegativeInverse r' c' V' := by
    refine embedded_eq_of_range (physicalRawMatrix d) r c V r' c' V'
      (Set.ext fun x => ?_) (Set.ext fun x => ?_) hAV hVA'
    · rw [hR x, hR' x]; exact hrows x
    · rw [hC x, hC' x]; exact hcols x
  rw [e]

end SkewRestorationBash
