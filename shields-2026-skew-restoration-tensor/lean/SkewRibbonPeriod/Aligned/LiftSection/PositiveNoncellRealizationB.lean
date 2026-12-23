-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveNoncellRealizationB.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveNoncellRealizationB.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveNoncellRealizationB.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.PositiveCaseBInvolution
import SkewRibbonPeriod.Aligned.LiftSection.PositiveInnerCalibration
import SkewRibbonPeriod.Aligned.LiftSection.PositiveAntiMap
import SkewRibbonPeriod.Aligned.LiftSection.PositiveQuotientAssemble
import SkewRibbonPeriod.Empty.CoincidentRowFrame
import SkewRibbonPeriod.Core.CoreUniform

/-!
# The case-(b) positive branch follows from the case-(a) branch

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`): a positive coincident fine mark is of case (a) or (b).
Antitransposing the whole comparison (the outer of each chart is kept, the inner is
antitransposed, `F ↦ AT F`, `H ↦ AT H`) turns a case-(b) comparison into a case-(a) one with the
same `P`, with `L` replaced by `ι L` and the source `E` by `AT E`: `Φ_{η^{AT}} = ι ∘ Φ_η`
(`compositionMap_anti_ord`), `s_{AT E} = ι s_E`.  The hypotheses of `AlignedSetting`, `FullImageHyp`
and `FullImageData` are carried over, and `CanonicalRealization P` is a statement about `P`
alone.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor MvPolynomial

/-- A chart of the antitranspose of the same score, with the inner antitransposed. -/
theorem exists_chart_anti_inner {κ : Chart} {X : Diagram} (hκ : κ.IsProperLegal)
    (hX : κ.IsChartOf X) :
    ∃ κ' : Chart, κ'.IsProperLegal ∧ κ'.IsChartOf (antitranspose X) ∧ κ'.score = κ.score ∧
      κ'.ω.E = antitranspose κ.ω.E := by
  by_cases hW : κ.ω.W.Nonempty
  · obtain ⟨h1, h2⟩ := chart_anti hκ hW hX
    refine ⟨_, h1, h2, ?_, rfl⟩
    change toLex (κ.ω.anti.width, span κ.ω.anti.E) = toLex (κ.ω.width, span κ.ω.E)
    rw [MarkedInner.width_anti, MarkedInner.anti_E, span_antitranspose]
  have hW0 : κ.ω.W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hW
  have e := hκ.eq_emptyMarkH hW0
  obtain ⟨hD, hc, hE, hω⟩ := hκ
  have hEc : IsConnectedSkew κ.ω.E := hω.1.1
  refine ⟨⟨antitranspose κ.D, emptyMarkH (antitranspose κ.ω.E)⟩,
    ⟨isConnectedSkew_antitranspose hD, by rw [card_antitranspose]; exact hc,
      by change 2 ≤ (antitranspose κ.ω.E).card; rw [card_antitranspose]; exact hE,
      emptyMarkH_isLegal (isConnectedSkew_antitranspose hEc)⟩, ?_, ?_, rfl⟩
  · obtain ⟨t, rfl⟩ := hX
    refine ⟨atVec t, ?_⟩
    rw [antitranspose_translate]
    congr 1
    change antitranspose (κ.ω.compose κ.D) = _
    conv_lhs => rw [e]
    exact antitranspose_compose_emptyMarkH hEc hD
  · have hw : κ.ω.width = 0 := by simp [MarkedInner.width, span, contents, hW0]
    change toLex ((emptyMarkH (antitranspose κ.ω.E)).width,
      span (emptyMarkH (antitranspose κ.ω.E)).E) = toLex (κ.ω.width, span κ.ω.E)
    rw [hw, MarkedInner.width_eq_zero_of_eq_empty rfl]
    change toLex (0, span (antitranspose κ.ω.E)) = _
    rw [span_antitranspose]

/-- A proper chart with a line inner of a diagram gives one of its antitranspose. -/
theorem hasProperLineInnerChart_anti {G : Diagram} (h : HasProperLineInnerChart G) :
    HasProperLineInnerChart (antitranspose G) := by
  obtain ⟨κ, hκ, hG, hl⟩ := h
  obtain ⟨κ', k1, k2, -, k4⟩ := exists_chart_anti_inner hκ hG
  refine ⟨κ', k1, k2, ?_⟩
  rw [k4]
  rcases hl with hr | hc
  · exact Or.inr (isColumnDiagram_antitranspose hr)
  · exact Or.inl (isRowDiagram_antitranspose hc)

/-- **The case-(b) positive branch from the case-(a) one**, by antitransposing the whole
comparison. -/
theorem positiveNoncellRealization_of_A (hA : PositiveNoncellRealizationA) :
    PositiveNoncellRealization := by
  intro n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu
  obtain ⟨hJ, hline, hn, hmin⟩ := hset
  have hyp0 := hyp
  obtain ⟨hχ, hχ', hF, hH, hs, hD0, hD2, hk, hp, hw, hu', hbk, huq⟩ := hyp
  obtain ⟨hl, s, hph⟩ := coincident_of_not_distinct hχ'.2.2.2 (by rw [hu']; exact hu) hdist
  rcases case_of_coincident hl hph with hca | hcb
  · exact hA n F H χ χ' k b u P L R ⟨hJ, hline, hn, hmin⟩ hyp0 hR hdata hdist hnc hu hca
  have hWχ : χ.ω.W.Nonempty := by
    by_contra hcon
    have := MarkedInner.width_eq_zero_of_eq_empty (Finset.not_nonempty_iff_eq_empty.mp hcon)
    have hq : 0 < χ'.period.toNat := by omega
    omega
  have hord : ¬ χ'.ω.case.IsMixed := by rw [hcb]; simp [AttachCase.IsMixed]
  have hperiod : χ'.at.period = χ'.period := Chart.at_period χ'
  have hχa : χ.at.IsProperLegal := hχ.at hWχ
  have hχa' : χ'.at.IsProperLegal := hχ'.at hl.2
  have hscore : ∀ {κ : Chart}, κ.at.score = κ.score := fun {κ} => by
    change toLex (κ.ω.anti.width, span κ.ω.anti.E) = toLex (κ.ω.width, span κ.ω.E)
    rw [MarkedInner.width_anti, MarkedInner.anti_E, span_antitranspose]
  have hat_mem : ∀ {κ : Chart}, κ.at.D = κ.D := fun {κ} => rfl
  have hyp' : FullImageHyp (antitranspose F) (antitranspose H) χ.at χ'.at k b u := by
    refine ⟨hχa, hχa', FoldSupplied.at_chartOf hχ hF, FoldSupplied.at_chartOf hχ' hH,
      by rw [cellSchur_antitranspose, cellSchur_antitranspose, hs], hD0, hD2, hk,
      by rw [Chart.at_period, Chart.at_period]; exact hp,
      by rw [hperiod]; change (χ.ω.anti).width = _; rw [MarkedInner.width_anti]; exact hw,
      by change (χ'.ω.anti).width = u; rw [MarkedInner.width_anti]; exact hu', hbk,
      by rw [hperiod]; exact huq⟩
  have hset' : AlignedSetting n (antitranspose F) (antitranspose H) χ'.at := by
    refine ⟨hJ, fun G hG hlG => ?_, by rw [card_antitranspose]; exact hn, ?_⟩
    · obtain ⟨hGc, hGs⟩ := hG
      have hG' : connectedClass (cellSchur F) (antitranspose G) :=
        ⟨isConnectedSkew_antitranspose hGc, by
          rw [cellSchur_antitranspose, hGs, cellSchur_antitranspose, schurInvolution_involutive]⟩
      exact hline _ hG' (hasProperLineInnerChart_anti hlG)
    · exact isSourceMinimal_anti_of hmin hχa' (FoldSupplied.at_chartOf hχ' hH) hscore
  obtain ⟨hP1, hP2, hP3, hP4, hP5, hL0, hL1, hL2, hcomp⟩ := hdata
  have hdata' : FullImageData χ.at χ'.at u P (schurInvolution L) R := by
    refine ⟨hP1, hP2, hP3, hP4, hP5, schurInvolution_ne_zero' hL0,
      isPrimitiveIntegral_schurInvolution hL1, ?_, ?_⟩
    · rw [hperiod]; exact isBelow_schurInvolution hL2
    · change compositionMap χ'.ω.anti P = schurInvolution L * cellSchur (antitranspose χ.ω.E)
      rw [compositionMap_anti_ord hord, cellSchur_antitranspose]
      change schurInvolution (compositionMap χ'.ω P) = _
      rw [hcomp, map_mul]
  have hdist' : ¬ DistinctPhases χ'.at.ω := by
    rintro ⟨s', t', hph', hne⟩
    obtain ⟨e1, e2⟩ := IsPhases.unique hl.anti hph' (hl.isPhases_anti hph)
    exact hne (e1.trans e2.symm)
  have hcase : χ'.at.ω.case = .a := by
    change χ'.ω.anti.case = .a
    rw [MarkedInner.anti_case, hcb]; rfl
  exact hA n _ _ χ.at χ'.at k b u P _ R hset' hyp' hR hdata' hdist' hnc hu hcase

end SkewRibbonPeriod
