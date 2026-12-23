/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleLineInner

/-!
# The several-component exit split by packing

A source-interior with several components, one of them a noncell, has the actual coarse outer `D`
of span `M` and the components of its interior, of spans `t_i`.  The source is packed when
`M - ∑ t_i = r + 1`, and nonpacked otherwise (the length accounting gives `M - ∑ t_i ≥ r + 1`
always).  The packed case has no free head to assign (`rs:packed-intervals`); the nonpacked case
obtains the cuts first (`rs:many-result`).  Line marks are settled by the elementary producers.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- The chart's outer is packed: its span exceeds the total span of the interior components by
exactly one more than their number. -/
def MultiplePacked (D : Diagram) : Prop :=
  span D =
    (CornerGluing.edgeComponents (CornerGluing.diagramInterior D)).card + 1 +
      ∑ C ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior D), span C

/-- The several-component chart obligation for the marks that are not lines, restricted to a class
of outers. -/
def MultipleExitOn (n : ℕ) (P : Diagram → Prop) : Prop :=
  ∀ (F H : Diagram) (χ : Chart), χ.IsSourceMinimal F → ¬ LineInner χ.ω →
    IsConnectedSkew H → cellSchur F = cellSchur H → F.card = n →
    hasInteriorTopology χ.D .multipleNoncell → P χ.D →
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H

/-- The several-component exit from its packed and nonpacked halves. -/
theorem topologyChartExitAt_multipleNoncell_of_packing {n : ℕ}
    (hpacked : MultipleExitOn n MultiplePacked)
    (hnonpacked : MultipleExitOn n (fun D => ¬ MultiplePacked D)) :
    TopologyChartExitAt n .multipleNoncell := by
  refine topologyChartExitAt_multipleNoncell_of_not_line ?_
  intro F H χ hχ hline hH hs hn hk
  by_cases hp : MultiplePacked χ.D
  · exact hpacked F H χ hχ hline hH hs hn hk hp
  · exact hnonpacked F H χ hχ hline hH hs hn hk hp

end SkewRestorationBash
