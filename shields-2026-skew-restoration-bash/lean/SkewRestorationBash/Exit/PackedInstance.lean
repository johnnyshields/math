/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.ComponentsCompute
import SkewRestorationBash.Exit.MultipleSplit
import SkewRestorationBash.Exit.MultipleSweep

/-!
# A concrete packed multiple-noncell chart

The smallest legal singleton ordinary mark with period `p = 3`, width `w = 1` (so a gap window of
length `p - w - 1 = 1`) and a nonrow inner, and the smallest outer `D` whose interior has two edge
components, one of them noncell, in the packed geometry `span D = r + 1 + ∑ span C`.  The parent
`H = D ∘_ω E` has `30` cells and span `19 = 6 · 3 + 1`; its interior has exactly two high children
of spans `7 = 2p + w` and `4 = p + w`.  Every claim is decided by the kernel or follows from
`edgeComponents_eq_of_parts`.
-/

namespace SkewRestorationBash

open SkewGluing
open CornerGluing (diagramInterior)

/-- The mark: `E` has four cells, period `3`, width `1`, case a. -/
def packedMark : MarkedInner where
  E := {(-1, 1), (-1, 2), (0, 0), (0, 1)}
  W := {(0, 0)}
  v := (-1, 2)
  case := .a

theorem packedMark_legal : packedMark.IsLegal := by decide

/-- The outer diagram: nine cells, span `6`, rows of lengths `2, 4, 3`. -/
def packedD : Diagram :=
  {(-2, 2), (-2, 3), (-1, 0), (-1, 1), (-1, 2), (-1, 3), (0, 0), (0, 1), (0, 2)}

/-- The parent `H = D ∘_ω E`. -/
def packedH : Diagram := packedMark.compose packedD

theorem packedD_connected : IsConnectedSkew packedD := by decide

theorem packedD_span : span packedD = 6 := by decide +kernel

theorem packedD_card : packedD.card = 9 := by decide +kernel

theorem packedH_eq : packedH = {(-8, 9), (-8, 10), (-7, 7), (-7, 8), (-7, 9), (-6, 6), (-6, 7),
    (-6, 8), (-6, 9), (-5, 6), (-5, 7), (-5, 8), (-4, 4), (-4, 5), (-4, 6), (-3, 2), (-3, 3),
    (-3, 4), (-3, 5), (-3, 6), (-2, 1), (-2, 2), (-2, 3), (-2, 4), (-2, 5), (-1, 1), (-1, 2),
    (-1, 3), (0, 0), (0, 1)} := by
  unfold packedH; decide +kernel

theorem packedH_connected : IsConnectedSkew packedH := by
  rw [packedH_eq]; decide

theorem packedH_span : span packedH = 19 := by rw [packedH_eq]; decide +kernel

theorem packedH_card : packedH.card = 30 := by rw [packedH_eq]; decide +kernel

/-- The two interior components of `D`: a domino and a cell. -/
def packedD_A : Diagram := {(-1, 0), (-1, 1)}
def packedD_B : Diagram := {(-2, 2)}

theorem packedD_interior : diagramInterior packedD = packedD_A ∪ packedD_B := by
  unfold packedD packedD_A packedD_B diagramInterior; decide +kernel

theorem packedD_components :
    CornerGluing.edgeComponents (diagramInterior packedD) = {packedD_A, packedD_B} :=
  edgeComponents_eq_of_parts (a := (-1, 0)) (b := (-2, 2)) (la := [(-1, 1)]) (lb := [])
    (by unfold packedD_A; decide +kernel) (by unfold packedD_B; decide +kernel)
    packedD_interior (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

theorem packedD_A_card : packedD_A.card = 2 := by decide +kernel
theorem packedD_B_card : packedD_B.card = 1 := by decide +kernel
theorem packedD_A_span : span packedD_A = 2 := by decide +kernel
theorem packedD_B_span : span packedD_B = 1 := by decide +kernel
theorem packedD_AB_ne : packedD_A ≠ packedD_B := by decide +kernel

theorem packedD_components' :
    SkewGluing.edgeComponents (diagramInterior packedD) = {packedD_A, packedD_B} :=
  packedD_components

/-- The outer is packed: `span D = r + 1 + ∑ span C` with `r = 2` components of spans `2, 1`. -/
theorem packedD_packed : MultiplePacked packedD := by
  unfold MultiplePacked
  rw [packedD_components, Finset.card_pair packedD_AB_ne, Finset.sum_pair packedD_AB_ne,
    packedD_A_span, packedD_B_span, packedD_span]
  norm_num

/-- The interior of `D` has two components, one of them noncell. -/
theorem packedD_topology : hasInteriorTopology packedD .multipleNoncell := by
  unfold hasInteriorTopology
  have e : SkewRibbonPeriod.interior packedD = diagramInterior packedD := rfl
  rw [e, packedD_components']
  refine ⟨by rw [Finset.card_pair packedD_AB_ne], packedD_A, by simp, ?_⟩
  rw [packedD_A_card]

/-- The mark is not a line, and has positive width, period `3` and width `1`. -/
theorem packedMark_not_line : ¬ LineInner packedMark := by
  rintro (⟨r, hr⟩ | ⟨c, hc⟩)
  · have h1 := hr (-1, 1) (by decide +kernel)
    have h2 := hr (0, 0) (by decide +kernel)
    simp only at h1 h2
    omega
  · have h1 := hc (-1, 2) (by decide +kernel)
    have h2 := hc (0, 0) (by decide +kernel)
    simp only at h1 h2
    omega

theorem packedMark_period : packedMark.period = 3 := by decide +kernel

theorem packedMark_width : packedMark.width = 1 := by decide +kernel

/-- The concrete chart `D ∘_ω E`. -/
def packedChart : Chart := ⟨packedD, packedMark⟩

theorem packedChart_parent : packedChart.parent = packedH := rfl

theorem packedChart_properLegal : packedChart.IsProperLegal := by
  refine ⟨packedD_connected, ?_, ?_, packedMark_legal⟩
  · change 2 ≤ packedD.card; rw [packedD_card]; norm_num
  · change 2 ≤ packedMark.E.card
    unfold packedMark; decide +kernel

theorem packedChart_isChartOf : packedChart.IsChartOf packedH := ⟨0, by
  rw [translate_zero]; rfl⟩

/-- **Every hypothesis of the exit, except the inductive package and source minimality, holds on
the concrete chart.**  The chart is proper legal, the parent `H = packedH` is connected skew with
`F = H` (so `cellSchur F = cellSchur H`) of `30 = 29 + 1` cells, the interior topology is
multiple-noncell, the outer is packed, the mark is not a line and has positive width. -/
theorem packed_exit_hypotheses :
    packedChart.IsProperLegal ∧ packedChart.IsChartOf packedH ∧ packedH.card = 29 + 1 ∧
      IsConnectedSkew packedH ∧ cellSchur packedH = cellSchur packedH ∧
      hasInteriorTopology packedChart.D .multipleNoncell ∧ MultiplePacked packedChart.D ∧
      ¬ LineInner packedChart.ω ∧ 0 < packedChart.ω.width :=
  ⟨packedChart_properLegal, packedChart_isChartOf, packedH_card, packedH_connected, rfl,
    packedD_topology, packedD_packed, packedMark_not_line, by
      change 0 < packedMark.width; rw [packedMark_width]; norm_num⟩

end SkewRestorationBash
