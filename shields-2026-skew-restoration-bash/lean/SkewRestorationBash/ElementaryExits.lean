/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewGluing.FoldSupplied.Areas
import SkewGluing.Lines.Mates
import SkewGluing.MinimalFibers.Score
import SkewGluing.NecessityReduction.Statements
import SkewRibbonPeriod.Main.WholeLowCorner
import SkewRibbonPeriod.Reduction.Classification.RibbonClassificationProof

/-!
# Elementary exits for specified-mate restoration

Formalizes the elementary exits of `shields-2026-skew-restoration-bash.tex`,
`rs:word-test`. Each exit constructs a proper legal chart of the specified diagram
and gives strict occupied-area bounds for its two factors, without assuming the mate
is rooted or invoking the current-area key. The unit-corner exit uses the proved
ribbon fiber theorem to obtain the chart; it does not choose a particular horizontal
empty-overlap factorization.
-/

namespace SkewRestorationBash

open SkewGluing

/-- A translated or half-turned mate carries the given chart or its whole rotation. -/
theorem exists_strict_chart_of_rotation_mate {F H : Diagram} {χ : Chart}
    (hχ : χ.IsProperLegal) (hF : χ.IsChartOf F) (hrot : RotationMates F H) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧
      ψ.D.card < H.card ∧ ψ.ω.E.card < H.card := by
  obtain ⟨v, hv⟩ := hF
  rcases hrot with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hchart : χ.IsChartOf H := ⟨t + v, by rw [ht, hv, translate_translate]⟩
    exact ⟨χ, hχ, hchart, hχ.outer_card_lt_of_chartOf hchart, hχ.inner_card_lt_of_chartOf hchart⟩
  · have hlegal := hχ.rotate
    have hchart : χ.rotate.IsChartOf H :=
      ⟨t + -v, by rw [ht, hv, rotate_translate_eq, Chart.parent_rotate hχ, translate_translate]⟩
    exact ⟨χ.rotate, hlegal, hchart, hlegal.outer_card_lt_of_chartOf hchart,
      hlegal.inner_card_lt_of_chartOf hchart⟩

/-- A mate of a proper line-inner chart has the same marked inner and a coequal outer of the
same occupied area. The row and column chart producers do not require a chart of the mate. -/
theorem exists_strict_chart_of_line_inner_mate {F H : Diagram} {χ : Chart}
    (hχ : χ.IsProperLegal) (hF : χ.IsChartOf F) (hline : LineInner χ.ω)
    (hH : IsSkew H) (hSchur : cellSchur F = cellSchur H) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.ω = χ.ω ∧
      cellSchur ψ.D = cellSchur χ.D ∧ ψ.D.card = χ.D.card ∧
      ψ.D.card < H.card ∧ ψ.ω.E.card < H.card := by
  obtain ⟨t, ht⟩ := hF
  have hparent : cellSchur H = cellSchur χ.parent := by
    rw [← hSchur, ht, cellSchur_translate]
  obtain ⟨ψ, hlegal, hmark, houter, hchart⟩ := hχ.exists_chart_of_line hline hH hparent
  exact ⟨ψ, hlegal, hchart, hmark, houter,
    card_eq_of_cellSchur_eq hχ.1 hlegal.1.1 houter,
    hlegal.outer_card_lt_of_chartOf hchart, hlegal.inner_card_lt_of_chartOf hchart⟩

/-- A proper chart of a line parent itself also charts any specified Schur mate of that parent. -/
theorem exists_strict_chart_of_line_parent_mate {F H : Diagram} {χ : Chart}
    (hχ : χ.IsProperLegal) (hchart : χ.IsChartOf F) (hF : IsConnectedSkew F)
    (hline : IsRowDiagram F ∨ IsColumnDiagram F) (hH : IsSkew H)
    (hSchur : cellSchur F = cellSchur H) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧
      ψ.D.card < H.card ∧ ψ.ω.E.card < H.card :=
  exists_strict_chart_of_rotation_mate hχ hchart
    (Or.inl (eq_translate_of_cellSchur_eq_of_isLine hF hline hH hSchur.symm))

/-- The occupied interior of the whole diagram is empty when its Schur function is one. -/
private theorem empty_interior_of_unit_corner {F : Diagram} (hF : IsSkew F)
    (hunit : cellSchur (SkewRibbonPeriod.interior F) = 1) :
    SkewRibbonPeriod.interior F = ∅ := by
  have hdegree := isWeightedHomogeneous_cellSchur (SkewRibbonPeriod.isSkew_interior hF)
  rw [hunit] at hdegree
  exact Finset.card_eq_zero.mp
    (hdegree.inj_right one_ne_zero (MvPolynomial.isWeightedHomogeneous_one ℚ degWeight))

/-- The whole unit corner yields a strict chart on the specified mate by ribbon Schur
classification. The source chart need not already be source-minimal.

**Differs from the paper's route.**  The paper selects the horizontal empty-overlap chart; this proof classifies the ribbon
Schur function of the interior instead. -/
theorem exists_strict_chart_of_unit_corner_mate {F H : Diagram} {χ : Chart}
    (hχ : χ.IsProperLegal) (hchart : χ.IsChartOf F)
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hSchur : cellSchur F = cellSchur H)
    (hunit : cellSchur (SkewRibbonPeriod.interior F) = 1) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧
      ψ.D.card < H.card ∧ ψ.ω.E.card < H.card := by
  obtain ⟨θ, hθ⟩ := exists_isSourceMinimal_of_rooted (show HasProperChart F from ⟨χ, hχ, hchart⟩)
  have hfiber : H ∈ fiberClass cellSchur θ.ω (cellSchur θ.D) :=
    SkewRibbonPeriod.ribbonClassification F hF (empty_interior_of_unit_corner hF.1 hunit)
      θ hθ H ⟨hH, hSchur.symm⟩
  obtain ⟨ψ, hlegal, hψ, _, _⟩ :=
    exists_chart_of_mem_fiberClass hθ.1.2.2.2 hθ.1.2.2.1 hfiber
  exact ⟨ψ, hlegal, hψ, hlegal.outer_card_lt_of_chartOf hψ, hlegal.inner_card_lt_of_chartOf hψ⟩

end SkewRestorationBash
