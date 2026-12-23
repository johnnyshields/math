-- TODO-COPIED: skew-area-induction/lean/SkewAreaInduction/DiscretePeriodDispatch.lean (closure of the rooted-key invariance theorem the paper consumes)
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewAreaInduction/DiscretePeriodDispatch.lean (dependency closure of the cell admission)
import SkewPeriodComparison.ConditionalCoverage
import SkewAreaInduction.RibbonInnerGap

/-!
# Strict comparison with a nonempty discrete outer interior

The nondividing part of `prop:discrete-strict`, at the two supplied legal charts.
-/

namespace SkewAreaInduction

open SkewGluing
open SkewPeriodComparison.ConditionalCoverage
open SkewPeriodComparison.PositiveOrdinary (SuppliedMinimum)

private theorem singleton_components_of_discrete {D : Diagram}
    (h : HasDiscreteInterior D) : CornerGluing.HasDiscreteInterior D := by
  classical
  intro T hT
  obtain ⟨x, hx, rfl⟩ := CornerGluing.mem_edgeComponents.mp hT
  have he : (CornerGluing.diagramInterior D).filter
      (fun y => CornerGluing.DiagReach (CornerGluing.diagramInterior D) x y) = {x} := by
    ext y
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hr⟩
      rcases hr.cases_head with he | ⟨z, ⟨_, hz, hadj⟩, _⟩
      · exact he.symm
      · exact (h x hx z hz hadj).elim
    · rintro rfl
      exact ⟨hx, Relation.ReflTransGen.refl⟩
  rw [he, Finset.card_singleton]

private theorem row_overlap_ne_one_of_positive_gaps {D : Diagram} (hD : IsConnectedSkew D)
    (hg : ∀ j : Fin (cellProfile D).1, 0 < (cellProfile D).2.g j) :
    ∀ r, GluingCore.rowOverlap D r ≠ 1 := by
  intro r h
  change SkewGluing.rowOverlap D r = 1 at h
  have hcols : (rowCols D r ∩ rowCols D (r + 1)).Nonempty := by
    apply Finset.card_pos.mp
    change 0 < rowOverlap D r
    omega
  obtain ⟨b, hb⟩ := hcols
  have h₀ : r ∈ rowSet D := mem_rowSet.mpr ⟨b, (Finset.mem_inter.mp hb).1⟩
  have h₁ : r + 1 ∈ rowSet D := mem_rowSet.mpr ⟨b, (Finset.mem_inter.mp hb).2⟩
  obtain ⟨v, hv⟩ := hD.exists_translate_cells
  rw [hv, rowSet_translate_cells] at h₀ h₁
  have hlo := (Finset.mem_Icc.mp h₀).1
  have hhi := (Finset.mem_Icc.mp h₁).2
  let j : Fin (cellProfile D).1 := ⟨(r - v.1).toNat, by omega⟩
  have hr : v.1 + ((j : ℕ) : ℤ) = r := by
    change v.1 + ((r - v.1).toNat : ℤ) = r
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr hlo)]
    omega
  have hov := rowOverlap_translate_cells (cellProfile D).2 v j
  rw [← hv, hr, h] at hov
  have hp := hg j
  omega

/-- Strict nondividing periods are impossible over a supplied outer with nonempty discrete
interior, given restoration and rooted-key invariance strictly below the parent area. -/
theorem strict_discrete_parent {χ ψ : SkewGluing.Chart}
    (hχ : χ.IsProperLegal) (hψ : ψ.IsProperLegal)
    (hχmin : SuppliedMinimum χ.ω χ.D) (hψmin : SuppliedMinimum ψ.ω ψ.D)
    (hnχ : ¬ GluingCore.LineInner (SkewRibbonPeriod.toCornerMark χ.ω).toGluing)
    (hnψ : ¬ GluingCore.LineInner (SkewRibbonPeriod.toCornerMark ψ.ω).toGluing)
    (hs : cellSchur χ.parent = cellSchur ψ.parent)
    (hdis : HasDiscreteInterior χ.D)
    (hne : (CornerGluing.diagramInterior χ.D).Nonempty)
    (hlt : ψ.period < χ.period) (hnd : ¬ ψ.period ∣ χ.period)
    (hLower : SkewPeriodComparison.EmptySourceMixed.LowerLanding χ.parent.card) : False := by
  classical
  have hdisc := singleton_components_of_discrete hdis
  let I := CornerGluing.edgeComponents (CornerGluing.diagramInterior ψ.D)
  have span_eq_of_schur_eq (A : Diagram) (hA : A ∈ I) (B : Diagram) (hB : B ∈ I)
      (he : cellSchur A = cellSchur B) : span A = span B :=
    span_eq_of_cellSchur_eq
      (CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hψ.1.1) hA)
      (CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hψ.1.1) hB) he
  have older (hCase : cellSchur χ.ω.E = cellSchur ψ.ω.E ∨
      ((∀ A ∈ I, ∀ B ∈ I, span A = span B) ∧
        ((∀ r, GluingCore.rowOverlap ψ.D r ≠ 1) ∨ (χ.ω.case.IsMixed ∧ ψ.ω.case.IsMixed)))) :
      False :=
    older_cases (ω := χ.ω) (η := ψ.ω) (D := χ.D) (C := ψ.D)
      hχ hψ hχmin hψmin hnχ hnψ hs hdisc hne hlt hCase hLower
  by_cases hInner : cellSchur χ.ω.E = cellSchur ψ.ω.E
  · exact older (Or.inl hInner)
  by_cases hmχ : χ.ω.case.IsMixed
  · by_cases hmψ : ψ.ω.case.IsMixed
    · by_cases hUniform : ∀ A ∈ I, ∀ B ∈ I, span A = span B
      · exact older (Or.inr ⟨hUniform, Or.inr ⟨hmχ, hmψ⟩⟩)
      · push Not at hUniform
        obtain ⟨A, hA, B, hB, hAB⟩ := hUniform
        exact mixed_heterogeneous_impossible (ω := χ.ω) (η := ψ.ω) (D := χ.D) (C := ψ.D)
          hχ hψ hχmin hψmin hmχ hmψ hnψ hs hdisc hne hlt hnd hInner
          ⟨A, hA, B, hB, fun he => hAB (span_eq_of_schur_eq A hA B hB he)⟩
    · have hψ' : ψ.IsProperReadoutLegal := ⟨hψ.1, hψ.2.1, hψ.2.2.1, hψ.2.2.2.readoutLegal⟩
      exact mixed_source_ordinary_actual (ω := χ.ω) (η := ψ.ω) (D := χ.D) (C := ψ.D)
        hχ hmχ hψ' hmψ hs hdisc hne hlt hnd
  · by_cases hmψ : ψ.ω.case.IsMixed
    · exact ordinary_source_mixed_candidate (ω := χ.ω) (η := ψ.ω) (D := χ.D) (C := ψ.D)
        hχ hψ hχmin hψmin hmχ hmψ hnψ hs hInner hdisc hne hlt hLower
    · by_cases hW : ψ.ω.W = ∅
      · exact empty_ordinary_parent (ω := χ.ω) (η := ψ.ω) (D := χ.D) (C := ψ.D)
          hχ hψ hχmin hψmin hmχ ⟨hψ.2.2.2, hW⟩ hnχ hnψ hs hdisc hne hlt hLower
      · have hu := hψ.2.2.2.width_pos_of_nonempty (Finset.nonempty_iff_ne_empty.mpr hW)
        by_cases hRibbon : SkewGluing.Plan.IsRibbon χ.ω.E
        · have hI : SkewRibbonPeriod.interior χ.ω.E = ∅ :=
            (SkewRibbonPeriod.interior_eq_empty_iff_card_eq_span hRibbon.1.1).mpr hRibbon.2
          obtain ⟨_, _, V, _, hSchur, _⟩ := ribbon_inner_inventory hχ hψ hs hdis hne hI hlt hnd
          have hg := ribbon_inner_no_zero_row_gap (F := χ.parent) (H := ψ.parent) hχ hψ
            ⟨0, (SkewGluing.translate_zero (D := χ.parent)).symm⟩
            ⟨0, (SkewGluing.translate_zero (D := ψ.parent)).symm⟩ hs hdis hne hI hlt hnd hu
          exact older (Or.inr ⟨fun A hA B hB =>
            span_eq_of_schur_eq A hA B hB ((hSchur A hA).trans (hSchur B hB).symm),
            Or.inl (row_overlap_ne_one_of_positive_gaps hψ.1 hg)⟩)
        · exact positive_ordinary_parent (ω := χ.ω) (η := ψ.ω) (D := χ.D) (C := ψ.D)
            hχ hψ hχmin hψmin hmχ hmψ hRibbon hs hdisc hne hlt hnd hu
            (fun G hG hArea => (hLower G hG hArea).2)

end SkewAreaInduction
