-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/ConditionalCoverage.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/ConditionalCoverage.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/ConditionalCoverage.lean (dependency closure of the cell admission)
import SkewPeriodComparison.BetaLanding
import SkewPeriodComparison.CornerSpacingResponses
import SkewPeriodComparison.DeterminantImport
import SkewPeriodComparison.EmptyMixedOrdinary
import SkewPeriodComparison.EmptyParentEntry
import SkewPeriodComparison.EmptySourceMixedAssembly
import SkewPeriodComparison.HallTailCorollaries
import SkewPeriodComparison.MixedResidueReduction
import SkewPeriodComparison.MixedRibbonObstruction
import SkewPeriodComparison.PositiveOrdinary
import SkewPeriodComparison.PrimitiveParallelFinish
import SkewCornerDescent.FullWindowRoot

/-!
# Conditional coverage on the actual charts

`prop:conditional-coverage`: the no-lower-call results in clause (1) are
`DeterminantImport.determinant_import`, `SkewCornerDescent.fullWindow_boundary_root`, and
`PrimitiveParallelFinish.primitive_lcm`. The ordinary conclusions of clause (5) are
`EmptyParentWide.wide_ordinary`, `NarrowSquareCapAssembly.narrow_square_cap_root`, and
`EmptyParentSkewAssembly.empty_ribbon_skew_assembly`. The dispatch below identifies which
comparisons use these geometric and Hall arguments, and when the lower hypotheses are called.
-/

namespace SkewPeriodComparison.ConditionalCoverage

open Finset MvPolynomial SkewGluing SkewGluing.Plan SkewMarkedFactor SkewRibbonPeriod
open OutsideHighRay ProbeHighRayRealization
open EmptySourceMixed (LowerLanding)
open PositiveOrdinary (SuppliedMinimum LowerRootedKeys)

private abbrev coreChart (D : Diagram) (ω : MarkedInner) : GluingCore.Chart :=
  ⟨D, (toCornerMark ω).toGluing⟩

private theorem core_compose (ω : MarkedInner) (D : Diagram) :
    (coreChart D ω).parent = ω.compose D :=
  ((toCornerMark ω).toGluing_compose D).trans (toCornerMark_compose ω D)

private theorem core_schur {D : Diagram} (hD : IsConnectedSkew D) :
    cellSchur D = GluingCore.cellSchur D :=
  (cellSchur_eq_corner hD).trans (CornerGluing.cellSchur_eq_gluing D hD.1)

private theorem parent_eq_core {ω η : MarkedInner} {D C : Diagram}
    (hω : (Chart.mk D ω).IsProperLegal) (hη : (Chart.mk C η).IsProperLegal)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C)) :
    GluingCore.cellSchur (coreChart D ω).parent = GluingCore.cellSchur (coreChart C η).parent := by
  rw [core_compose, core_compose]
  exact (core_schur (hω.2.2.2.isConnectedSkew_compose hω.1)).symm.trans
    (hPar.trans (core_schur (hη.2.2.2.isConnectedSkew_compose hη.1)))

private theorem inherited_function {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    {V : Diagram} (hV : IsConnectedSkew V)
    (hs : GluingCore.cellSchur ω.E = GluingCore.cellSchur (coreChart V η).parent) :
    cellSchur (η.compose V) = cellSchur ω.E := by
  rw [core_compose] at hs
  exact (core_schur (hη.isConnectedSkew_compose hV)).trans
    (hs.symm.trans (core_schur hω.1.1).symm)

private theorem discrete_ancestry {ω η : MarkedInner} {D C : Diagram}
    (hω : (Chart.mk D ω).IsProperLegal) (hη : (Chart.mk C η).IsProperLegal)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hdis : CornerGluing.HasDiscreteInterior D) (ht : (CornerGluing.diagramInterior D).Nonempty)
    (hlt : η.period < ω.period) :
    ∃ V ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C),
      IsConnectedSkew V ∧ cellSchur (η.compose V) = cellSchur ω.E := by
  classical
  let χ := coreChart D ω
  let ψ := coreChart C η
  have hχ : χ.IsProperLegal :=
    ⟨hω.1, hω.2.1, hω.2.2.1, (toCornerMark_isLegal hω.2.2.2).toGluing⟩
  have hψ : ψ.IsProperLegal :=
    ⟨hη.1, hη.2.1, hη.2.2.1, (toCornerMark_isLegal hη.2.2.2).toGluing⟩
  obtain ⟨x, hx⟩ := ht
  let S := (CornerGluing.diagramInterior D).filter
    fun y => GluingCore.DiagReach (CornerGluing.diagramInterior D) x y
  have hS : S ∈ GluingCore.edgeComponents (CornerGluing.diagramInterior D) :=
    GluingCore.mem_edgeComponents.mpr ⟨x, hx, rfl⟩
  have hSc := CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hω.1.1) hS
  obtain ⟨y, hy⟩ := card_eq_one.mp (hdis S hS)
  have he : GluingCore.cellSchur (χ.ω.compose S) = GluingCore.cellSchur ω.E := by
    rw [hy]
    exact hχ.2.2.2.cellSchur_singleton y (hy ▸ hSc)
  have hdiv := (hχ.child_factor (C := S) hS).2
  have hCorner := GluingCore.interior_cellSchur_eq_of_eq
    (hχ.2.2.2.isConnectedSkew_compose hχ.1) (hψ.2.2.2.isConnectedSkew_compose hψ.1)
    (parent_eq_core hω hη hPar)
  change GluingCore.cellSchur (CornerGluing.diagramInterior χ.parent) =
    GluingCore.cellSchur (CornerGluing.diagramInterior ψ.parent) at hCorner
  rw [he, hCorner] at hdiv
  have hq : ψ.period ≤ (GluingCore.span ω.E : ℤ) := by
    change η.period ≤ (span ω.E : ℤ)
    rw [hω.2.2.2.1.span_eq]
    exact hlt.le.trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨V, hVmem, hVeq⟩ := hψ.highSpan_child hχ.2.2.2.1.1 hq hdiv
  have hV := CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hη.1.1) hVmem
  exact ⟨V, hVmem, hV, inherited_function hω.2.2.2 hη.2.2.2 hV hVeq⟩

private theorem beta_span {ω η : MarkedInner} {V : Diagram} (hV : IsConnectedSkew V)
    (hIn : cellSchur (η.compose V) = cellSchur ω.E) (hβ : cellSchur ω.E ≠ cellSchur η.E) :
    2 ≤ span V := by
  have hp : 0 < span V := card_pos.mpr (hV.2.1.image content)
  by_contra! hs
  obtain ⟨z, hz⟩ := MarkedInner.eq_singleton_of_span_one hV (by omega)
  rw [hz, SkewMarkedFactor.cellSchur_compose_single] at hIn
  exact hβ hIn.symm

private theorem period_grid {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    (hlt : η.period < ω.period) (hnd : ¬ η.period ∣ ω.period) :
    ∃ a b d : ℕ, ω.period.toNat = a * d ∧ η.period.toNat = b * d ∧
      a.Coprime b ∧ 2 ≤ b ∧ b < a ∧ 0 < d := by
  have hp := hω.period_toNat_cast
  have hq := hη.period_toNat_cast
  have hpos := hη.period_pos
  apply gcd_data (by omega) (by omega)
  intro h
  exact hnd (by simpa only [hp, hq] using Int.natCast_dvd_natCast.mpr h)

private theorem source_sections {ω η : MarkedInner} {D C V : Diagram}
    (hω : (Chart.mk D ω).IsProperLegal) (hη : (Chart.mk C η).IsProperLegal)
    (hV : IsConnectedSkew V) (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hIn : cellSchur (η.compose V) = cellSchur ω.E) (hdis : CornerGluing.HasDiscreteInterior D)
    (ht : 0 < (CornerGluing.diagramInterior D).card)
    (hVmem : V ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C))
    {a b d : ℕ} (hb : 2 ≤ b) (hd : 0 < d) (hcop : a.Coprime b)
    (hp : ω.period.toNat = a * d) (hq : η.period.toNat = b * d) :
    ∃ (W : BandLattice) (B : ProbeOutsideBoard D (W.t + 1)),
      SectionGrid W B ∧ W.a = b ∧ W.m = 1 ∧ (CornerGluing.diagramInterior D).card = W.t ∧
      span D = 1 + b * (∑ i ∈ range (W.t + 1), W.k i) ∧
      span C = span V + a * (∑ i ∈ range (W.t + 1), W.k i) ∧
      (∀ A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C), span A = span V →
        ∀ x ∈ A, (span V : ℤ) < content x - minContent C ∧
          content x - minContent C + 1 < (span C : ℤ) - span V) := by
  have hωl := hω.2.2.2
  have hηl := hη.2.2.2
  have hp' : ω.period = (a : ℤ) * d := hωl.period_toNat_cast.symm.trans (by exact_mod_cast hp)
  have hq' : η.period = (b : ℤ) * d := hηl.period_toNat_cast.symm.trans (by exact_mod_cast hq)
  obtain ⟨⟨W, B, hG, hWa, hWm, hDt⟩, hBuffer⟩ :=
    CornerSpacingResponses.beta_grid_and_buffer hω hη hPar hIn hdis ht hVmem
      hb (by exact_mod_cast hd) hcop.isCoprime hp' hq'
  let K := ∑ i ∈ range (W.t + 1), W.k i
  have hDspan : span D = 1 + b * K :=
    (OrdinaryNarrowFinish.source_span_on_grid W B
      (OutsideDeterminant.heightTwo_of_discrete B.translation B.diagram_eq hdis) hG).trans
      (by simp only [BandLattice.span, BandLattice.sink, BandLattice.source, hWm, hWa, K])
  have hF := span_eq_of_cellSchur_eq (hωl.isConnectedSkew_compose hω.1)
    (hηl.isConnectedSkew_compose hη.1) hPar
  have hE := span_eq_of_cellSchur_eq (hηl.isConnectedSkew_compose hV) hωl.1.1 hIn
  have hD' := MarkedInner.span_compose hω.1 hωl
  have hC' := MarkedInner.span_compose hη.1 hηl
  have hV' := MarkedInner.span_compose hV hηl
  rw [hF, hC', hDspan] at hD'
  rw [hE, hωl.1.span_eq] at hV'
  have hclock : (b : ℤ) * ω.period = (a : ℤ) * η.period := by rw [hp', hq']; ring
  have hProduct : ((span C : ℤ) - (span V + a * K)) * η.period = 0 := by
    push_cast at hD' ⊢
    linear_combination hD' + hV' + (K : ℤ) * hclock
  have hCspan : span C = span V + a * K := by
    rcases mul_eq_zero.mp hProduct with h | h
    · exact_mod_cast (sub_eq_zero.mp h)
    · exact (hηl.period_pos.ne' h).elim
  exact ⟨W, B, hG, hWa, hWm, hDt, hDspan, hCspan, hBuffer⟩

/-- Clause (3), for the one-cell, uniform positive-gap, and two-mixed uniform branches.
The lower package supplies nondivisibility through beta landing and rooted keys on the
actual smaller probes. The one-cell branch is specified by its equal-inner function. -/
theorem older_cases {ω η : MarkedInner} {D C : Diagram}
    (hω : (Chart.mk D ω).IsProperLegal) (hη : (Chart.mk C η).IsProperLegal)
    (hminω : SuppliedMinimum ω D) (hminη : SuppliedMinimum η C)
    (hnlω : ¬ GluingCore.LineInner (coreChart D ω).ω)
    (hnlη : ¬ GluingCore.LineInner (coreChart C η).ω)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hdis : CornerGluing.HasDiscreteInterior D) (ht : (CornerGluing.diagramInterior D).Nonempty)
    (hlt : η.period < ω.period)
    (hCase : cellSchur ω.E = cellSchur η.E ∨
      ((∀ A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C),
          ∀ B ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C), span A = span B) ∧
        ((∀ r, GluingCore.rowOverlap C r ≠ 1) ∨ (ω.case.IsMixed ∧ η.case.IsMixed))))
    (hLower : LowerLanding (ω.compose D).card) : False := by
  have hl : LowerLanding (coreChart D ω).parent.card := by rwa [core_compose]
  have hnd : ¬ η.period ∣ ω.period :=
    (BetaLanding.beta_reduction_with_landing hminω hminη (parent_eq_core hω hη hPar)
      hlt hnlη hdis ht hl).1
  exact CornerSpacingResponses.older_probe_consumers_of_actual_charts hω hη hminω hminη
    hnlω hnlη hPar hdis (card_pos.mpr ht) hlt hnd hCase (fun G hG ha => (hLower G hG ha).2)

/-- Raw mixed probes in clause (3), before the lower comparison. Uniform ribbon inventory
already gives the endpoint, matching-grid, and strict area witnesses on the supplied marks;
the construction does not need to assume a zero gap separately. -/
theorem mixed_zero_gap_probes {ω η : MarkedInner} {D C : Diagram}
    (hω : (Chart.mk D ω).IsProperLegal) (hη : (Chart.mk C η).IsProperLegal)
    (hminω : SuppliedMinimum ω D) (hminη : SuppliedMinimum η C)
    (hnlω : ¬ GluingCore.LineInner (coreChart D ω).ω)
    (hnlη : ¬ GluingCore.LineInner (coreChart C η).ω)
    (hmω : ω.case.IsMixed) (hmη : η.case.IsMixed)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hdis : CornerGluing.HasDiscreteInterior D) (ht : (CornerGluing.diagramInterior D).Nonempty)
    (hlt : η.period < ω.period) (hnd : ¬ η.period ∣ ω.period)
    (hβ : cellSchur ω.E ≠ cellSchur η.E)
    (hUniform : ∀ A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C),
      ∀ B ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C), cellSchur A = cellSchur B)
    (hRibbons : ∀ A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C), IsRibbon A) :
    ∃ V ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C),
      cellSchur (η.compose V) = cellSchur ω.E ∧ 2 ≤ span V ∧
      ∃ a b : ℕ, 2 ≤ b ∧ b < a ∧ b * ω.period.toNat = a * η.period.toNat ∧
        ∃ (W : BandLattice) (B : ProbeOutsideBoard D (W.t + 1)),
          SectionGrid W B ∧ W.a = b ∧ W.m = 1 ∧ (CornerGluing.diagramInterior D).card = W.t ∧
          let K := ∑ i ∈ range (W.t + 1), W.k i
          2 ≤ K ∧ ∃ J B₀ : Diagram, IsRibbon J ∧ IsRibbon B₀ ∧
            J.card = b + 1 ∧ B₀.card = a + span V ∧
            SuppliedMinimum ω J ∧ SuppliedMinimum η B₀ ∧
            cellSchur (ω.compose J) = cellSchur (η.compose B₀) ∧
            (ω.compose J).card = (η.compose B₀).card ∧
            (ω.compose J).card ≤ (ω.compose D).card - (b * ω.period.toNat) * (K - 1) ∧
            (ω.compose D).card - (b * ω.period.toNat) * (K - 1) < (ω.compose D).card := by
  have hωl := hω.2.2.2
  have hηl := hη.2.2.2
  obtain ⟨V, hVmem, hVc, hVC, -, -⟩ :=
    GluingCore.beta_reduction hminω hminη (parent_eq_core hω hη hPar) hlt hnlη hdis ht
  have hIn := inherited_function hωl hηl hVc hVC
  have hm := beta_span hVc hIn hβ
  have hV := hRibbons V hVmem
  have hInventory (A : Diagram) (hA : A ∈ CornerGluing.edgeComponents
      (CornerGluing.diagramInterior C)) : IsRibbon A ∧ cellSchur A = cellSchur V :=
    ⟨hRibbons A hA, hUniform A hA V hVmem⟩
  obtain ⟨a, b, d, hp, hq, hcop, hb, hba, hd⟩ := period_grid hωl hηl hlt hnd
  have hp' : ω.period = (a : ℤ) * d := hωl.period_toNat_cast.symm.trans (by exact_mod_cast hp)
  have hq' : η.period = (b : ℤ) * d := hηl.period_toNat_cast.symm.trans (by exact_mod_cast hq)
  have hclock : b * ω.period.toNat = a * η.period.toNat := by rw [hp, hq]; ring
  have hVz := MarkedInner.span_compose hV.1 hηl
  rw [span_eq_of_cellSchur_eq (hηl.isConnectedSkew_compose hV.1) hωl.1.1 hIn,
    hωl.1.span_eq, hp', hq'] at hVz
  have hWide := hωl.2.2.1.2
  rw [hp'] at hWide
  have hma : span V < a := by
    exact_mod_cast selected_span_lt (by exact_mod_cast hd) (by exact_mod_cast hb)
      (Int.natCast_nonneg η.width) hWide (Int.natCast_nonneg (span V)) hVz.symm
  obtain ⟨W, B, hG, hWa, hWm, hDt, -, -, hBuffer⟩ :=
    source_sections hω hη hV.1 hPar hIn hdis (card_pos.mpr ht) hVmem hb hd hcop hp hq
  obtain ⟨sω, tω, hφω⟩ := (dForm_legalNonempty hωl hmω).exists_phases
  obtain ⟨sη, tη, hφη⟩ := (dForm_legalNonempty hηl hmη).exists_phases
  have hωCov := weightedCov_mixed hωl hmω hφω
  have hηCov := weightedCov_mixed hηl hmη hφη
  obtain ⟨_, P, v, hCP⟩ := CornerGluing.IsConnectedSkew.exists_profile_cells hη.1
  obtain ⟨_, hSections, -, hCt, hκ, -, -, -⟩ := SuppliedGapTest.supplied_gap_test hωl hηl hη.1
    hωCov hηCov (MixedLongIdentity.mixed_long_phase_bound hωl hmω hφω) hPar hIn hdis hV.1
    (hm.trans Finset.card_image_le) hVmem (fun A hA => (hInventory A hA).2) hBuffer
    hb hclock W B hG hWa hWm hDt P v hCP
  obtain ⟨E, F, hGE, hEm, hEa, hte, hEtotal, hFsub⟩ := LegacyProbeConsumers.fine_grid
    hωl hηl hη.1 hV hPar hIn hInventory hb hma (by exact_mod_cast hd) hcop.isCoprime hp' hq'
    W B hG hWa hWm hCt
  let Q : SkewGluing.Profile B.rows :=
    ⟨B.profile.r, B.profile.g, B.profile.r_pos, B.profile.g_lt_castSucc, B.profile.g_lt_succ⟩
  have hDQ : D = translate B.translation Q.cells := B.diagram_eq
  have hκE : cellSchur (CornerGluing.diagramInterior C) = cellSchur V ^ E.t := by
    rw [hte]
    exact hκ
  have hEnd := MixedEndpointWords.mixed_endpoint_words hωl hηl hmω hmη hV hm hPar hIn hdis
    (fun A hA => (hInventory A hA).1) hb hcop.isCoprime (by exact_mod_cast hd) hp' hq'
    W E B F hG hGE hWm hWa hEm hEa hDt hte rfl hEtotal hFsub Q B.translation hDQ hSections hκE
  obtain ⟨hFirst, hLast⟩ := hEnd.complements (η.period : ℚ) ((sη - tη : ℤ) : ℚ)
  obtain ⟨J, B₀, hJ, hB, hJsize, hBsize, -, -, -, -, -, -, hEq, hArea, -, -, hle, hlt'⟩ :=
    MixedProbeConsumers.mixed_zero_join_probes hω hη hmω hmη hφω hφη hPar hnd hdis hV hm
      hInventory hIn (by omega) hb hcop.isCoprime hclock W E B F hG hGE hWm hWa hEm hEa hDt hCt
      hte rfl hEtotal hFsub hEnd hFirst hLast
  have hK : 2 ≤ ∑ i ∈ range (W.t + 1), W.k i := by
    have he := Finset.sum_le_sum (s := range (W.t + 1))
      (f := fun _ => 1) (g := W.k) (fun i _ => W.k_pos i)
    have he' : W.t + 1 ≤ ∑ i ∈ range (W.t + 1), W.k i := by simpa using he
    have := W.t_pos
    omega
  refine ⟨V, hVmem, hIn, hm, a, b, hb, hba, hclock, W, B, hG, hWa, hWm, hDt,
    hK, J, B₀, hJ, hB, hJsize, hBsize, ?_, ?_, hEq, hArea, hle, hlt'⟩
  · exact (GluingCore.outer_minimal hminω hnlω hJ.1 (by omega)).1
  · exact (GluingCore.outer_minimal hminη hnlη hB.1 (by omega)).1

/-- The raw mixed probe witness closes the strict comparison using only lower rooted keys. -/
theorem mixed_zero_gap_exclusion {ω η : MarkedInner} {D C : Diagram}
    (hω : (Chart.mk D ω).IsProperLegal) (hη : (Chart.mk C η).IsProperLegal)
    (hminω : SuppliedMinimum ω D) (hminη : SuppliedMinimum η C)
    (hnlω : ¬ GluingCore.LineInner (coreChart D ω).ω)
    (hnlη : ¬ GluingCore.LineInner (coreChart C η).ω)
    (hmω : ω.case.IsMixed) (hmη : η.case.IsMixed)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hdis : CornerGluing.HasDiscreteInterior D) (ht : (CornerGluing.diagramInterior D).Nonempty)
    (hlt : η.period < ω.period) (hnd : ¬ η.period ∣ ω.period)
    (hβ : cellSchur ω.E ≠ cellSchur η.E)
    (hUniform : ∀ A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C),
      ∀ B ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C), cellSchur A = cellSchur B)
    (hRibbons : ∀ A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C), IsRibbon A)
    (hKeys : LowerRootedKeys (ω.compose D).card) : False := by
  obtain ⟨V, -, -, hm, a, b, hb, hba, -, W, B, -, -, -, -, hK, hProbes⟩ :=
    mixed_zero_gap_probes hω hη hminω hminη hnlω hnlη hmω hmη hPar hdis ht hlt hnd
      hβ hUniform hRibbons
  obtain ⟨J, B₀, hJ, hB, hJsize, hBsize, -, hBmin, hEq, -, hle, hlt'⟩ := hProbes
  have hJl : (Chart.mk J ω).IsProperLegal :=
    ⟨hJ.1, (show 2 ≤ J.card by omega), hω.2.2.1, hω.2.2.2⟩
  have hBl : (Chart.mk B₀ η).IsProperLegal :=
    ⟨hB.1, (show 2 ≤ B₀.card by omega), hη.2.2.1, hη.2.2.2⟩
  have hArea : (coreChart J ω).parent.card < (ω.compose D).card := by
    rw [core_compose]
    exact hle.trans_lt hlt'
  have hDvd : ω.period ∣ η.period :=
    conditional_coverage_probes hKeys hminω hnlω hJ.1 hJl.2.1 hBmin.1
      (parent_eq_core hJl hBl hEq) hArea
  exact (not_lt_of_ge (Int.le_of_dvd (show 0 < η.period from hη.2.2.2.period_pos) hDvd)) hlt

/-- Clause (4), nonribbon maximal inherited component in a supplied mixed beta comparison.
The source grid, both short quotients, and the nonzero source top are derived, not premises. -/
theorem mixed_nonribbon_impossible {ω η : MarkedInner} {D C V : Diagram}
    (hω : (Chart.mk D ω).IsProperLegal) (hη : (Chart.mk C η).IsProperLegal)
    (hmω : ω.case.IsMixed) (hmη : η.case.IsMixed)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hdis : CornerGluing.HasDiscreteInterior D) (ht : (CornerGluing.diagramInterior D).Nonempty)
    (hlt : η.period < ω.period) (hnd : ¬ η.period ∣ ω.period)
    (hVmem : V ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C))
    (hm : 2 ≤ span V) (hnr : ¬ IsRibbon V)
    (hIn : cellSchur (η.compose V) = cellSchur ω.E) : False := by
  have hωl := hω.2.2.2
  have hηl := hη.2.2.2
  have hV := CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hη.1.1) hVmem
  obtain ⟨a, b, d, hp, hq, hcop, hb, hba, hd⟩ := period_grid hωl hηl hlt hnd
  have hclock : b * ω.period.toNat = a * η.period.toNat := by rw [hp, hq]; ring
  obtain ⟨W, B, hG, hWa, hWm, hDt, hDspan, hCspan, -⟩ :=
    source_sections hω hη hV hPar hIn hdis (card_pos.mpr ht) hVmem hb hd hcop hp hq
  obtain ⟨sω, tω, hφω⟩ := (dForm_legalNonempty hωl hmω).exists_phases
  obtain ⟨sη, tη, hφη⟩ := (dForm_legalNonempty hηl hmη).exists_phases
  have hphase := MixedLongIdentity.mixed_long_phase_bound hωl hmω hφω
  obtain ⟨R, T, -, -, -, -, hTop, -, hR, hT, -⟩ :=
    MixedHighQuotients.high_quotients_of_section_grid hωl hηl (weightedCov_mixed hωl hmω hφω)
      (weightedCov_mixed hηl hmη hφη) hphase hη.1 hV hPar hIn hdis (by omega) hb hclock
      W B hG hWm hWa hDt rfl
  have hK : W.t + 1 ≤ ∑ i ∈ range (W.t + 1), W.k i := by
    simpa using (Finset.sum_le_sum (s := range (W.t + 1))
      (f := fun _ => 1) (g := W.k) (fun i _ => W.k_pos i))
  have hηne : η.W.Nonempty := by
    rcases hηl.1.2 with h | h
    · have hc := h.2.2
      rcases hmη with hc' | hc' <;> rw [hc'] at hc <;> cases hc
    · exact h.1
  exact MixedResidueReduction.heterogeneous_reduction hωl hηl hmω hmη hφω hφη hω.1 hη.1 hV
    hω.2.1 hη.2.1 (hm.trans Finset.card_image_le) hPar hIn hdis
    (hηl.width_pos_of_nonempty hηne) hnd hnr (by omega) hb hcop.isCoprime
    hclock W B hG hWm hWa hDt hK rfl hDspan hCspan hR hTop hT

/-- The mixed cap-thickness branch of clause (4), with heterogeneity measured on the
actual component functions, not on their images. -/
theorem mixed_heterogeneous_ribbon_impossible {ω η : MarkedInner} {D C V T : Diagram}
    (hω : (Chart.mk D ω).IsProperLegal) (hη : (Chart.mk C η).IsProperLegal)
    (hmω : ω.case.IsMixed) (hmη : η.case.IsMixed)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hdis : CornerGluing.HasDiscreteInterior D) (hnd : ¬ η.period ∣ ω.period)
    (hVmem : V ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C))
    (hV : IsRibbon V) (hT : T ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C))
    (hDifferent : cellSchur T ≠ cellSchur V) (hIn : cellSchur (η.compose V) = cellSchur ω.E) :
    False := by
  have hηl := hη.2.2.2
  have hTc := CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hη.1.1) hT
  have hImage : cellSchur (η.compose T) ≠ cellSchur ω.E := by
    intro he
    have hs := span_eq_of_cellSchur_eq (hηl.isConnectedSkew_compose hTc)
      (hηl.isConnectedSkew_compose hV.1) (he.trans hIn.symm)
    have ht := MarkedInner.span_compose hTc hηl
    have hv := MarkedInner.span_compose hV.1 hηl
    rw [hs, hv] at ht
    have hmul : (span T : ℤ) * η.period = (span V : ℤ) * η.period := by linarith
    have hs' : span T = span V := by
      exact_mod_cast (mul_right_cancel₀ hηl.period_pos.ne' hmul)
    exact hDifferent ((LegacyProbeConsumers.maximal_component_function hω hη hPar hIn hdis
      hVmem T hT).2 hs'.ge)
  exact MixedRibbonObstruction.heterogeneous_ribbon_obstruction hω.2.2.2 hηl hmω hmη
    hω.1 hη.1 hV hω.2.1 hη.2.1 hdis hnd hPar hIn hT hImage

/-- The nonribbon and ribbon obstructions exhaust the heterogeneous mixed beta branch
on the actual supplied charts. No lower package, landing, or probe witness is an input. -/
theorem mixed_heterogeneous_impossible {ω η : MarkedInner} {D C : Diagram}
    (hω : (Chart.mk D ω).IsProperLegal) (hη : (Chart.mk C η).IsProperLegal)
    (hminω : SuppliedMinimum ω D) (hminη : SuppliedMinimum η C)
    (hmω : ω.case.IsMixed) (hmη : η.case.IsMixed)
    (hnlη : ¬ GluingCore.LineInner (coreChart C η).ω)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hdis : CornerGluing.HasDiscreteInterior D) (ht : (CornerGluing.diagramInterior D).Nonempty)
    (hlt : η.period < ω.period) (hnd : ¬ η.period ∣ ω.period)
    (hβ : cellSchur ω.E ≠ cellSchur η.E)
    (hHeterogeneous : ∃ A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C),
      ∃ B ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C), cellSchur A ≠ cellSchur B) :
    False := by
  obtain ⟨V, hVmem, hV, hVC, -, -⟩ :=
    GluingCore.beta_reduction hminω hminη (parent_eq_core hω hη hPar) hlt hnlη hdis ht
  have hIn := inherited_function hω.2.2.2 hη.2.2.2 hV hVC
  by_cases hr : IsRibbon V
  · obtain ⟨A, hA, B, hB, hne⟩ := hHeterogeneous
    by_cases he : cellSchur A = cellSchur V
    · exact mixed_heterogeneous_ribbon_impossible hω hη hmω hmη hPar hdis hnd
        hVmem hr hB (fun hb => hne (he.trans hb.symm)) hIn
    · exact mixed_heterogeneous_ribbon_impossible hω hη hmω hmη hPar hdis hnd
        hVmem hr hA he hIn
  · exact mixed_nonribbon_impossible hω hη hmω hmη hPar hdis ht hlt hnd hVmem
      (beta_span hV hIn hβ) hr hIn

/-- Mixed source versus ordinary candidate in either supplied empty reading or a positive
ordinary reading. This direction of the Hall exclusion uses no lower transport. -/
theorem mixed_source_ordinary_candidate {ω η : MarkedInner} {D C : Diagram}
    (hω : (Chart.mk D ω).IsProperLegal) (hm : ω.case.IsMixed)
    (hη : (Chart.mk C η).IsProperReadoutLegal) (ho : η.IsOrdinary)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hdis : CornerGluing.HasDiscreteInterior D) (ht : (CornerGluing.diagramInterior D).Nonempty)
    (hlt : η.period < ω.period) (hnd : ¬ η.period ∣ ω.period)
    (hIn : η.W.Nonempty → ∃ V ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C),
      cellSchur (η.compose V) = cellSchur ω.E) : False := by
  by_cases hW : η.W = ∅
  · exact EmptyMixedOrdinary.empty_mixed_ordinary hω hm hη ho hW hPar hdis ht hlt hnd
  have hWn := Finset.nonempty_iff_ne_empty.mpr hW
  have hηl := (MarkedInner.readoutLegal_iff_of_nonempty hWn).mp hη.2.2.2
  obtain ⟨V, hVmem, hVC⟩ := hIn hWn
  have hV := CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hη.1.1) hVmem
  obtain ⟨a, b, d, hp, hq, hc, hb, hba, hd⟩ := period_grid hω.2.2.2 hηl hlt hnd
  exact HallTailCorollaries.mixed_source_ordinary_parent_exclusion hω.2.2.2 hm ⟨hηl, hWn⟩ ho
    hω.1 hη.1 hV hω.2.1 hPar hVC hp hq (by omega) hba hd hc

/-- Mixed/ordinary Hall dispatch with the nonempty candidate's ancestry extracted from
the original parents; the empty branch still uses the full supplied readout. -/
theorem mixed_source_ordinary_actual {ω η : MarkedInner} {D C : Diagram}
    (hω : (Chart.mk D ω).IsProperLegal) (hm : ω.case.IsMixed)
    (hη : (Chart.mk C η).IsProperReadoutLegal) (ho : η.IsOrdinary)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hdis : CornerGluing.HasDiscreteInterior D) (ht : (CornerGluing.diagramInterior D).Nonempty)
    (hlt : η.period < ω.period) (hnd : ¬ η.period ∣ ω.period) : False := by
  apply mixed_source_ordinary_candidate hω hm hη ho hPar hdis ht hlt hnd
  intro hW
  have hη' : (Chart.mk C η).IsProperLegal :=
    ⟨hη.1, hη.2.1, hη.2.2.1, (MarkedInner.readoutLegal_iff_of_nonempty hW).mp hη.2.2.2⟩
  obtain ⟨V, hVmem, -, hVeq⟩ := discrete_ancestry hω hη' hPar hdis ht hlt
  exact ⟨V, hVmem, hVeq⟩

/-- Ordinary source versus mixed candidate on geometric source charts. The smaller chart on
`E` is produced by lower restoration and keys using the actual inherited beta child. -/
theorem ordinary_source_mixed_candidate {ω η : MarkedInner} {D C : Diagram}
    (hω : (Chart.mk D ω).IsProperLegal) (hη : (Chart.mk C η).IsProperLegal)
    (hminω : SuppliedMinimum ω D) (hminη : SuppliedMinimum η C)
    (ho : ω.IsOrdinary) (hm : η.case.IsMixed)
    (hnl : ¬ GluingCore.LineInner (coreChart C η).ω)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hβ : cellSchur ω.E ≠ cellSchur η.E)
    (hdis : CornerGluing.HasDiscreteInterior D) (ht : (CornerGluing.diagramInterior D).Nonempty)
    (hlt : η.period < ω.period) (hLower : LowerLanding (ω.compose D).card) : False := by
  have hl : LowerLanding (coreChart D ω).parent.card := by rwa [core_compose]
  obtain ⟨hnd, V, _, hV, hVC, -, -, -, hMany⟩ :=
    BetaLanding.beta_reduction_with_landing hminω hminη (parent_eq_core hω hη hPar)
      hlt hnl hdis ht hl
  have hIn := inherited_function hω.2.2.2 hη.2.2.2 hV hVC
  have hV₂ := beta_span hV hIn hβ
  obtain ⟨a, b, d, hp, hq, hc, hb, hba, hd⟩ := period_grid hω.2.2.2 hη.2.2.2 hlt hnd
  obtain ⟨hVmin, -, -, hFiber⟩ := hMany hV₂
  obtain ⟨ρ, hρ, hρE, hMark, -, hPeriod⟩ := GluingCore.exists_transfer_chart hVmin.1 hFiber
  have hηMixed : (coreChart V η).ω.case.IsMixed := by
    change (toCornerMark η).toGluing.case.IsMixed
    rcases hm with h | h
    · left
      simp [toCornerMark, toCornerCase, CornerGluing.MarkedInner.toGluing,
        CornerGluing.AttachCase.toGluing, h]
    · right
      simp [toCornerMark, toCornerCase, CornerGluing.MarkedInner.toGluing,
        CornerGluing.AttachCase.toGluing, h]
  have hρMixed : ρ.ω.case.IsMixed := by
    rcases hMark with h | h
    · exact h.symm ▸ hηMixed
    · rwa [h, GluingCore.MarkedInner.isMixed_rotate_iff]
  have hland : EmptySourceMixed.HasMixedChartAt ω.E η.period.toNat :=
    ⟨ρ, hρ, hρE, hρMixed, congrArg Int.toNat hPeriod⟩
  by_cases hW : ω.W = ∅
  · have hr : (Chart.mk D ω).IsProperReadoutLegal :=
      ⟨hω.1, hω.2.1, hω.2.2.1, hω.2.2.2.readoutLegal⟩
    exact EmptySourceMixedAssembly.empty_source_mixed_of_actual_landing hr hη hW ho hm hV
      hPar hIn hland hp hq (by omega) hba hd hc
  exact HallTailCorollaries.ordinary_source_mixed_parent_exclusion
    ⟨hω.2.2.2, Finset.nonempty_iff_ne_empty.mpr hW⟩ ho hη.2.2.2 hm hω.1 hη.1 hV hω.2.1
    hPar hIn hland hp hq (by omega) hba hd hc

/-- Ordinary–mixed dispatch in the supplied reading. The minimum for an empty reading
is stated on its horizontal geometric representative; that representative has the same
parent and period as the supplied one. -/
theorem ordinary_source_mixed_readout {ω η : MarkedInner} {D C : Diagram}
    (hω : (Chart.mk D ω).IsProperReadoutLegal) (hη : (Chart.mk C η).IsProperLegal)
    (hminω : ω.W.Nonempty → SuppliedMinimum ω D)
    (hmin₀ : ω.W = ∅ →
      (EmptySourceMixedAssembly.horizontalSourceChart ω D).IsSourceMinimal
        (EmptySourceMixedAssembly.horizontalSourceChart ω D).parent)
    (hminη : SuppliedMinimum η C)
    (ho : ω.IsOrdinary) (hm : η.case.IsMixed)
    (hnl : ¬ GluingCore.LineInner (coreChart C η).ω)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hβ : cellSchur ω.E ≠ cellSchur η.E)
    (hdis : CornerGluing.HasDiscreteInterior D) (ht : (CornerGluing.diagramInterior D).Nonempty)
    (hlt : η.period < ω.period) (hnd : ¬ η.period ∣ ω.period)
    (hLower : LowerLanding (ω.compose D).card) : False := by
  by_cases hW : ω.W = ∅
  · exact EmptySourceMixedAssembly.empty_source_mixed_readout hω hη hW ho hm (hmin₀ hW)
      hminη hPar hβ hdis ht hlt hnd hLower
  have hWn := Finset.nonempty_iff_ne_empty.mpr hW
  have hω' : (Chart.mk D ω).IsProperLegal :=
    ⟨hω.1, hω.2.1, hω.2.2.1, (MarkedInner.readoutLegal_iff_of_nonempty hWn).mp hω.2.2.2⟩
  exact ordinary_source_mixed_candidate hω' hη (hminω hWn) hminη ho hm hnl hPar hβ hdis ht hlt hLower

/-- Actual discrete-source ancestry and section entry for `thm:positive-oo`.
Extraction only uses function equality and does not require a nonline candidate inner. -/
theorem strict_entry {ω η : MarkedInner} {D C : Diagram}
    (hω : (Chart.mk D ω).IsProperLegal) (hη : (Chart.mk C η).IsProperLegal)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hdis : CornerGluing.HasDiscreteInterior D) (ht : (CornerGluing.diagramInterior D).Nonempty)
    (hlt : η.period < ω.period) (hnd : ¬ η.period ∣ ω.period) :
    PositiveOrdinary.StrictEntry ω η D C := by
  intro _ _ a b d hp hq hcop
  obtain ⟨V, hVmem, hV, hIn⟩ := discrete_ancestry hω hη hPar hdis ht hlt
  refine ⟨V, hVmem, hIn, fun _ => ?_⟩
  have hqPos : 0 < η.period.toNat := by
    have hpos : 0 < η.period := hη.2.2.2.period_pos
    omega
  have hd : 0 < d := by
    by_contra! hz
    have hd0 : d = 0 := by omega
    simp [hd0, hqPos.ne'] at hq
  have hb : 2 ≤ b := by
    by_contra! hh
    have hb1 : b = 1 := by
      by_contra hn
      have hb0 : b = 0 := by omega
      simp [hb0, hqPos.ne'] at hq
    apply hnd
    have hN : η.period.toNat ∣ ω.period.toNat := by rw [hp, hq, hb1, one_mul]; exact dvd_mul_left _ _
    simpa only [hω.2.2.2.period_toNat_cast, hη.2.2.2.period_toNat_cast] using
      Int.natCast_dvd_natCast.mpr hN
  obtain ⟨W, B, hG, hWa, hWm, hDt, -, hCspan, -⟩ :=
    source_sections hω hη hV hPar hIn hdis (card_pos.mpr ht) hVmem hb hd hcop hp hq
  rw [hDt]
  refine ⟨⟨B, ?_, fun i => W.k i, ?_, ?_⟩⟩
  · intro i
    apply B.singleton_entry i.succ i.castSucc
    change outsideSink B i.castSucc = outsideSource B i.succ + 1
    have he := hG.band i
    rw [hWm, Nat.cast_one] at he
    omega
  · intro i
    refine ⟨W.k_pos i, ?_⟩
    rw [hG.diagonal, hWm, hWa]
  · rw [hCspan, Fin.sum_univ_eq_sum_range]

private theorem core_empty_translation (U : Diagram) (z : ℤ × ℤ) :
    (toCornerMark (emptyMarkH (translate z U))).toGluing =
      ((toCornerMark (emptyMarkH U)).toGluing).translate z := by
  change GluingCore.emptyMarkH (GluingCore.translate z U) =
    (GluingCore.emptyMarkH U).translate z
  rw [GluingCore.emptyMarkH, GluingCore.MarkedInner.vH_translate]
  simp [GluingCore.emptyMarkH, GluingCore.MarkedInner.translate, GluingCore.translate]

private theorem nonline_of_translated_inner {χ ψ : GluingCore.MarkedInner} {z : ℤ × ℤ}
    (he : χ.E = GluingCore.translate z ψ.E) (hnl : ¬ GluingCore.LineInner χ) :
    ¬ GluingCore.LineInner ψ := by
  intro h
  apply hnl
  rcases h with ⟨r, hr⟩ | ⟨c, hc⟩
  · left
    refine ⟨r + z.1, fun x hx => ?_⟩
    rw [he, GluingCore.mem_translate] at hx
    have hh := hr (x - z) hx
    change x.1 - z.1 = r at hh
    omega
  · right
    refine ⟨c + z.2, fun x hx => ?_⟩
    rw [he, GluingCore.mem_translate] at hx
    have hh := hc (x - z) hx
    change x.2 - z.2 = c at hh
    omega

/-- The ordinary comparison with an empty candidate, through an arbitrary placed
horizontal representative. The candidate profile needed by the determinant arguments
is chosen by translation; its minimum and its period are transported unchanged. -/
theorem empty_ordinary_parent {ω η : MarkedInner} {D C : Diagram}
    (hω : (Chart.mk D ω).IsProperLegal) (hη : (Chart.mk C η).IsProperLegal)
    (hminω : SuppliedMinimum ω D) (hminη : SuppliedMinimum η C)
    (ho : ω.IsOrdinary) (he : η.IsLegalEmpty)
    (hnlω : ¬ GluingCore.LineInner (coreChart D ω).ω)
    (hnlη : ¬ GluingCore.LineInner (coreChart C η).ω)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hdis : CornerGluing.HasDiscreteInterior D) (ht : (CornerGluing.diagramInterior D).Nonempty)
    (hlt : η.period < ω.period) (hLower : LowerLanding (ω.compose D).card) : False := by
  have hl : LowerLanding (coreChart D ω).parent.card := by rwa [core_compose]
  have hnd : ¬ η.period ∣ ω.period :=
    (BetaLanding.beta_reduction_with_landing hminω hminη (parent_eq_core hω hη hPar)
      hlt hnlη hdis ht hl).1
  obtain ⟨n, U, z, hU⟩ := CornerGluing.IsConnectedSkew.exists_profile_cells he.1.1.1
  let θ := emptyMarkH U.cells
  let ψ := coreChart C η
  let ψ₀ := coreChart C θ
  have hηEq : η = emptyMarkH η.E := hη.eq_emptyMarkH he.2
  have hMark : ψ.ω = ψ₀.ω.translate z := by
    change (toCornerMark η).toGluing = (toCornerMark θ).toGluing.translate z
    rw [hηEq, hU]
    exact core_empty_translation U.cells z
  have hψPar : ψ.parent = GluingCore.translate z ψ₀.parent := by
    change ψ.ω.compose C = GluingCore.translate z (ψ₀.ω.compose C)
    rw [hMark, GluingCore.MarkedInner.compose_translate]
  have hPeriod : η.period = θ.period := by
    change ψ.ω.period = ψ₀.ω.period
    rw [hMark, GluingCore.MarkedInner.period_translate]
  have hθ : (Chart.mk C θ).IsProperLegal := by
    refine ⟨hη.1, hη.2.1, ?_, emptyMarkH_isLegal U.isConnectedSkew_cells⟩
    have hcard := hη.2.2.1
    change 2 ≤ η.E.card at hcard
    change η.E = SkewGluing.translate z U.cells at hU
    rw [hU, SkewGluing.translate, Finset.card_image_of_injective _ (add_left_injective _)] at hcard
    exact hcard
  have hθCore : ψ₀.IsProperLegal :=
    ⟨hθ.1, hθ.2.1, hθ.2.2.1, (toCornerMark_isLegal hθ.2.2.2).toGluing⟩
  have hComp : η.compose C = translate z (θ.compose C) := by
    rw [← core_compose η C, ← core_compose θ C]
    exact hψPar
  have hθChart : ψ₀.IsChartOf ψ₀.parent := ⟨0, GluingCore.translate_zero.symm⟩
  have hψ : ψ.IsSourceMinimal ψ.parent := hminη
  have hScore : ψ₀.score = ψ.score := by
    rw [hθCore.score_eq hθChart, hψ.1.score_eq hψ.2.1]
    change GluingCore.score (GluingCore.span ψ₀.parent) θ.period.toNat =
      GluingCore.score (GluingCore.span ψ.parent) η.period.toNat
    rw [hψPar, GluingCore.span_translate, hPeriod]
  have hMinimum : SuppliedMinimum θ C := by
    refine ⟨hθCore, hθChart, fun χ hχ hOf => ?_⟩
    rw [hScore]
    apply hψ.2.2 χ hχ
    rw [hψPar]
    exact (GluingCore.Chart.isChartOf_translate_iff χ ψ₀.parent z).mpr hOf
  exact EmptyParentEntry.empty_parent_entry U hω ho hθ hminω hMinimum hnlω
    (nonline_of_translated_inner (congrArg GluingCore.MarkedInner.E hMark) hnlη)
    (by simpa only [hComp, cellSchur_translate] using hPar) hdis (card_pos.mpr ht)
    (hPeriod ▸ hlt) (hPeriod ▸ hnd) hLower

private theorem horizontal_empty_geometry {η : MarkedInner} {C : Diagram}
    (hη : (Chart.mk C η).IsProperReadoutLegal) (he : η.W = ∅) :
    let U := emptyMarkH η.E
    let C₀ := ProbeGaugeTransport.gaugeOuter (decide (η.case = .b)) C
    (Chart.mk C₀ U).IsProperLegal ∧ U.period = η.period ∧ U.compose C₀ = η.compose C := by
  let U := emptyMarkH η.E
  let C₀ := ProbeGaugeTransport.gaugeOuter (decide (η.case = .b)) C
  have hE : IsConnectedSkew η.E := by
    rcases hη.2.2.2 with h | ⟨h, _⟩
    · exact h.1.1
    · exact h
  have hU : (Chart.mk C₀ U).IsProperLegal := by
    refine ⟨ProbeGaugeTransport.gaugeOuter_connected _ hη.1, ?_, hη.2.2.1, emptyMarkH_isLegal hE⟩
    change 2 ≤ (ProbeGaugeTransport.gaugeOuter (decide (η.case = .b)) C).card
    rw [ProbeGaugeTransport.gaugeOuter_card]
    exact hη.2.1
  obtain ⟨hP, hC⟩ : U.period = η.period ∧ U.compose C₀ = η.compose C := by
    rcases hη.2.2.2 with h | ⟨_, hv⟩
    · have hH : η = emptyMarkH η.E := (show (Chart.mk C η).IsProperLegal from
        ⟨hη.1, hη.2.1, hη.2.2.1, h⟩).eq_emptyMarkH he
      have hc : η.case = .a := congrArg MarkedInner.case hH
      have hOut : C₀ = C := by simp [C₀, ProbeGaugeTransport.gaugeOuter, hc]
      rw [hOut, ← show η = U from hH]
      exact ⟨rfl, rfl⟩
    · have hc : η.case = .b := congrArg MarkedInner.case hv
      change η = emptyMarkV η.E at hv
      have hOut : C₀ = antitranspose C := by simp [C₀, ProbeGaugeTransport.gaugeOuter, hc]
      constructor
      · exact ((congrArg MarkedInner.period hv).trans (SkewMarkedFactor.empty_period_eq η.E)).symm
      · rw [hOut]
        change (emptyMarkH η.E).compose (antitranspose C) = η.compose C
        rw [congrArg (fun μ : MarkedInner => μ.compose C) hv]
        have hA := antitranspose_nonempty_iff.mpr hη.1.2.1
        simpa only [antitranspose_antitranspose] using compose_emptyMarks_antitranspose hA η.E
  exact ⟨hU, hP, hC⟩

/-- Clause (5) in either empty candidate reading. The horizontal representative uses
the same parent, and in the vertical reading its outer is the antitranspose of the
supplied outer. No profile placement or literal nesting is assumed. -/
theorem empty_ordinary_parent_readout {ω η : MarkedInner} {D C : Diagram}
    (hω : (Chart.mk D ω).IsProperLegal) (hη : (Chart.mk C η).IsProperReadoutLegal)
    (hminω : SuppliedMinimum ω D)
    (hminη : (EmptySourceMixedAssembly.horizontalSourceChart η C).IsSourceMinimal
      (EmptySourceMixedAssembly.horizontalSourceChart η C).parent)
    (ho : ω.IsOrdinary) (he : η.W = ∅)
    (hnlω : ¬ GluingCore.LineInner (coreChart D ω).ω)
    (hnlη : ¬ GluingCore.LineInner (EmptySourceMixedAssembly.horizontalSourceChart η C).ω)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hdis : CornerGluing.HasDiscreteInterior D) (ht : (CornerGluing.diagramInterior D).Nonempty)
    (hlt : η.period < ω.period) (hLower : LowerLanding (ω.compose D).card) : False := by
  obtain ⟨hU, hP, hC⟩ := horizontal_empty_geometry hη he
  exact empty_ordinary_parent hω hU hminω hminη ho ⟨hU.2.2.2, rfl⟩ hnlω hnlη
    (by rwa [hC]) hdis ht (hP.symm ▸ hlt) hLower

/-- Positive ordinary exclusion in its stated entry scope, including line candidates. -/
theorem positive_ordinary_parent {ω η : MarkedInner} {D C : Diagram}
    (hω : (Chart.mk D ω).IsProperLegal) (hη : (Chart.mk C η).IsProperLegal)
    (hminω : SuppliedMinimum ω D) (hminη : SuppliedMinimum η C)
    (hoω : ω.IsOrdinary) (hoη : η.IsOrdinary) (hnr : ¬ IsRibbon ω.E)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hdis : CornerGluing.HasDiscreteInterior D) (ht : (CornerGluing.diagramInterior D).Nonempty)
    (hlt : η.period < ω.period) (hnd : ¬ η.period ∣ ω.period) (hu : 0 < η.width)
    (hLower : LowerRootedKeys (ω.compose D).card) : False :=
  PositiveOrdinary.positive_oo hω hη hminω hminη hoω hoη hnr hPar rfl hdis (card_pos.mpr ht)
    hlt hnd hu (strict_entry hω hη hPar hdis ht hlt hnd) hLower

/-- The positive-candidate ordinary exclusion also allows a supplied vertical empty source.
The source is re-read only for the geometric entry: its parent and period are unchanged. -/
theorem positive_ordinary_parent_readout {ω η : MarkedInner} {D C : Diagram}
    (hω : (Chart.mk D ω).IsProperReadoutLegal) (hη : (Chart.mk C η).IsProperLegal)
    (hminω : ω.W.Nonempty → SuppliedMinimum ω D)
    (hmin₀ : ω.W = ∅ →
      (EmptySourceMixedAssembly.horizontalSourceChart ω D).IsSourceMinimal
        (EmptySourceMixedAssembly.horizontalSourceChart ω D).parent)
    (hminη : SuppliedMinimum η C)
    (hoω : ω.IsOrdinary) (hoη : η.IsOrdinary) (hnr : ¬ IsRibbon ω.E)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hdis : CornerGluing.HasDiscreteInterior D) (ht : (CornerGluing.diagramInterior D).Nonempty)
    (hlt : η.period < ω.period) (hnd : ¬ η.period ∣ ω.period) (hu : 0 < η.width)
    (hLower : LowerRootedKeys (ω.compose D).card) : False := by
  by_cases hW : ω.W = ∅
  · obtain ⟨hU, hP, hD⟩ := horizontal_empty_geometry hω hW
    have ho : (emptyMarkH ω.E).IsOrdinary := by
      simp [MarkedInner.IsOrdinary, emptyMarkH, AttachCase.IsMixed]
    have hdis' := ProbeGaugeTransport.gauge_discrete (decide (ω.case = .b)) hdis
    have ht' : (CornerGluing.diagramInterior
        (ProbeGaugeTransport.gaugeOuter (decide (ω.case = .b)) D)).Nonempty := by
      apply card_pos.mp
      rw [ProbeGaugeTransport.gauge_interior_card]
      exact card_pos.mpr ht
    exact positive_ordinary_parent hU hη (hmin₀ hW) hminη ho hoη hnr
      (by rwa [hD]) hdis' ht' (hP.symm ▸ hlt) (hP.symm ▸ hnd) hu (by rwa [hD])
  have hWn := Finset.nonempty_iff_ne_empty.mpr hW
  have hω' : (Chart.mk D ω).IsProperLegal :=
    ⟨hω.1, hω.2.1, hω.2.2.1, (MarkedInner.readoutLegal_iff_of_nonempty hWn).mp hω.2.2.2⟩
  exact positive_ordinary_parent hω' hη (hminω hWn) hminη hoω hoη hnr hPar hdis ht hlt hnd hu hLower

end SkewPeriodComparison.ConditionalCoverage
