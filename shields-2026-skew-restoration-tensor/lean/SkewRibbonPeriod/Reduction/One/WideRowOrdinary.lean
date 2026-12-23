-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/One/WideRowOrdinary.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/One/WideRowOrdinary.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/One/WideRowOrdinary.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.One.WideRowCore
import SkewRibbonPeriod.Reduction.One.WideShiftOne

/-!
# The wide row form of a counterpart chart

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:one-coincident-entry`): "The wider side has an original row outer and actual
phases `s = t + k g`, `0 ≤ t ≤ u`."

* `width_dvd_of_span`: `g` divides the width excess of a counterpart chart.
* `wide_row_finish`: a legal nonempty mark of width `w ≥ g` with phases `t < s`,
  `w = (s - t) + u`, over a connected outer of at least two cells whose composite has a low corner,
  has the form of `OneCoincidentWideRow`; the row outer is `wide_outer_row`, and `t ≤ u` is
  `s ≤ w`.
* `wide_row_side`: a distinct counterpart chart, ordinary (case (b) through whole
  antitransposition) or mixed, has that form (`unsigned_charge_core`, `gap_mixed_core`).
  `oneCoincidentWideRow` is `OneCoincidentWideRow`, unconditionally.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner SkewMarkedFactor

/-- `g` divides the width excess of a counterpart chart, from the span of the source. -/
theorem width_dvd_of_span {S P Q : Diagram} {ρ : Chart} {B g u L : ℕ} (hSP : IsTransportOf S P)
    (hPc : IsConnectedSkew P) (hρ : ρ.IsProperLegal) (hρQ : ρ.IsChartOf Q)
    (hs : cellSchur P = cellSchur Q) (hper : ρ.period = ((B * g : ℕ) : ℤ))
    (hspan : span S = L * g + u) : (g : ℤ) ∣ (ρ.ω.width : ℤ) - u := by
  have hQc : IsConnectedSkew Q := connected_of_isChartOf hρ hρQ
  obtain ⟨t, hQ⟩ := hρQ
  have h1 : span ρ.parent = L * g + u := by
    rw [← hspan, span_of_transport hSP, span_eq_of_cellSchur_eq hPc hQc hs, hQ, span_translate]
  have h2 := span_compose hρ.1 hρ.2.2.2
  change ((span ρ.parent : ℕ) : ℤ) = _ at h2
  rw [h1] at h2
  have hp : ρ.ω.period = ((B * g : ℕ) : ℤ) := hper
  rw [hp] at h2
  push_cast at h2
  exact ⟨(L : ℤ) - span ρ.D * B, by linear_combination -h2⟩

/-- **The wide row form from the phase gap.** -/
theorem wide_row_finish {ω : MarkedInner} {D T : Diagram} (hl : ω.IsLegalNonempty) {s t : ℤ}
    (hph : ω.IsPhases s t) (hts : t < s) (hD : IsConnectedSkew D) (hcard : 2 ≤ D.card) {g u B : ℕ}
    (hg : g ≤ ω.width) (hlow : LowCorner (ω.compose D) g) (hper : ω.period = ((B * g : ℕ) : ℤ))
    (hw : (s - t) + (u : ℤ) = ω.width) (hT : IsTransportOf T (ω.compose D)) :
    ∃ (ω : MarkedInner) (D : Diagram) (s t : ℤ), ω.IsLegalNonempty ∧ IsConnectedSkew D ∧
      IsRowDiagram D ∧ 2 ≤ span D ∧ IsTransportOf T (ω.compose D) ∧
      ω.period = ((B * g : ℕ) : ℤ) ∧ ω.IsPhases s t ∧ t ≤ (u : ℤ) ∧ (u : ℤ) ≤ ω.width ∧
      (ω.width : ℤ) - u ≤ s - t := by
  obtain ⟨hDi, hrow⟩ := wide_outer_row hl hD hcard hg hlow
  have hD2 : 2 ≤ span D := by
    have := (interior_eq_empty_iff_card_eq_span hD.1).1 hDi
    omega
  have hsw := hph.2.1
  have hwz : ω.widthZ = (ω.width : ℤ) := rfl
  exact ⟨ω, D, s, t, hl, hD, hrow, hD2, hT, hper, hph, by omega, by omega, by omega⟩


/-- **The wide row form of a distinct original counterpart.**  `T` is a transport of the parent `Q`
of the proper legal chart `ρ` of period `B g`, which is Schur-equal to a parent `P` transported to
the coincident source `S` of span `L g + u` with core data `hc`. -/
theorem wide_row_side {n : ℕ} (hJ : JointBelow n) {S P Q T : Diagram} {ρ : Chart}
    {A B g u L : ℕ} (hc : SourceCore n S A g u) (hA2 : 2 ≤ A) (hB2 : 2 ≤ B)
    (hcop : Nat.Coprime A B) (hu2 : 2 ≤ u) (hug : u < g) (hspan : span S = L * g + u)
    (hSP : IsTransportOf S P) (hPc : IsConnectedSkew P) (hρ : ρ.IsProperLegal)
    (hρQ : ρ.IsChartOf Q) (hs : cellSchur P = cellSchur Q)
    (hper : ρ.period = ((B * g : ℕ) : ℤ)) (hHS : HasPHeights S g u) (hTQ : IsTransportOf T Q)
    (hk : markKind ρ.ω ≠ .empty) (hk' : markKind ρ.ω ≠ .coincident) :
    ∃ (ω : MarkedInner) (D : Diagram) (s t : ℤ), ω.IsLegalNonempty ∧ IsConnectedSkew D ∧
      IsRowDiagram D ∧ 2 ≤ span D ∧ IsTransportOf T (ω.compose D) ∧
      ω.period = ((B * g : ℕ) : ℤ) ∧ ω.IsPhases s t ∧ t ≤ (u : ℤ) ∧ (u : ℤ) ≤ ω.width ∧
      (ω.width : ℤ) - u ≤ s - t := by
  have hg : 0 < g := by omega
  have hp : ρ.ω.period = ((B * g : ℕ) : ℤ) := hper
  obtain ⟨hW, hd⟩ := distinct_data hk hk'
  have hl : ρ.ω.IsLegalNonempty := ⟨hρ.2.2.2, hW⟩
  obtain ⟨s, t, hph⟩ := hl.exists_phases
  obtain ⟨hL, hL'⟩ := counterpart_lowCorners hHS hug hSP hPc hρ hρQ hs
  have hdvd := width_dvd_of_span hSP hPc hρ hρQ hs hper hspan
  have hTP : IsTransportOf T ρ.parent := by
    obtain ⟨t0, h0⟩ := hρQ
    exact isTransportOf_trans hTQ ⟨t0, Or.inl h0⟩
  have hcard := hρ.2.1
  have hst : s ≠ t := by
    obtain ⟨e1, e2⟩ := phase_eq hl hph
    rw [← e1, ← e2]; exact hd
  by_cases hm : ρ.ω.case.IsMixed
  · have hts := hl.phases_lt hm hph
    have hgap := gap_mixed_core hJ hc hA2 hB2 hcop hg hSP hPc hρ hρQ hs hper hm hph
    have hgw : (g : ℤ) ≤ ρ.ω.width := by
      have h1 : (g : ℤ) ∣ s - t := by
        have : s - t = (ρ.ω.width : ℤ) - u := by omega
        rw [this]; exact hdvd
      have := Int.le_of_dvd (by omega) h1
      omega
    exact wide_row_finish hl hph hts hρ.1 hcard (by exact_mod_cast hgw) hL hp hgap hTP
  · have ho : ρ.ω.IsOrdinary := hm
    have habs := unsigned_charge_core hJ hc hA2 hB2 hcop hg hu2 hSP hPc hρ hρQ hs hper ho
    have hgθ : ∀ θ : ℤ, θ ≠ 0 → |θ| + (u : ℤ) = ρ.ω.width → (g : ℤ) ≤ ρ.ω.width := by
      intro θ hθ hab
      have hpos : 0 < |θ| := abs_pos.mpr hθ
      have h1 : (g : ℤ) ∣ |θ| := by
        have : |θ| = (ρ.ω.width : ℤ) - u := by omega
        rw [this]; exact hdvd
      have := Int.le_of_dvd hpos h1
      omega
    by_cases hb : ρ.ω.case = .b
    · have hla : ρ.ω.anti.IsLegalNonempty := hl.anti
      have hca : ρ.ω.anti.case = .a := by rw [anti_case, hb]; rfl
      have hpa := hl.isPhases_anti hph
      have hθb := readoutOffset_case_b hl hb hpa
      have hθ : readoutOffset ρ.ω ≠ 0 := by rw [hθb]; omega
      have hgw := hgθ _ hθ habs
      have hpar : ρ.ω.anti.compose ρ.D = antitranspose ρ.parent :=
        (antitranspose_compose ho hρ.1.2.1).symm
      have hLa : LowCorner (ρ.ω.anti.compose ρ.D) (g) := by rw [hpar]; exact hL'
      have hga : g ≤ ρ.ω.anti.width := by rw [width_anti]; exact_mod_cast hgw
      have hts := wide_phase_lt hla hca hpa hρ.1 hcard hga hLa
      have hTa : IsTransportOf T (ρ.ω.anti.compose ρ.D) := by
        rw [hpar]
        refine isTransportOf_trans hTP ?_
        exact ⟨0, Or.inr (by rw [antitranspose_antitranspose, SkewGluing.translate_zero])⟩
      have hgap : (s - t) + (u : ℤ) = ρ.ω.anti.width := by
        rw [hθb, abs_of_neg (by omega)] at habs
        rw [width_anti]; omega
      exact wide_row_finish hla hpa hts hρ.1 hcard hga hLa
        (by rw [period_anti]; exact hp) hgap hTa
    · have ha : ρ.ω.case = .a := by
        unfold MarkedInner.IsOrdinary AttachCase.IsMixed at ho
        cases hc : ρ.ω.case <;> simp_all
      have hθa := readoutOffset_case_a hl ha hph
      have hθ : readoutOffset ρ.ω ≠ 0 := by rw [hθa]; omega
      have hgw := hgθ _ hθ habs
      have hga : g ≤ ρ.ω.width := by exact_mod_cast hgw
      have hts := wide_phase_lt hl ha hph hρ.1 hcard hga hL
      have hgap : (s - t) + (u : ℤ) = ρ.ω.width := by
        rw [hθa, abs_of_pos (by omega)] at habs
        omega
      exact wide_row_finish hl hph hts hρ.1 hcard hga hL hp hgap hTP


/-- **`OneCoincidentWideRow`**, unconditionally. -/
theorem oneCoincidentWideRow : OneCoincidentWideRow := by
  intro n F H χ χ' c S χS A B g u m j k L r hnd hone hsrc T hT
  have hcase : CoincidentCase c := Or.inl hone
  have hfr := hsrc.frame
  have hFc : IsConnectedSkew F := connected_of_isChartOf c.minF.1 c.minF.2.1
  have hHc : IsConnectedSkew H := connected_of_isChartOf c.minH.1 c.minH.2.1
  have hHn : H.card = n := by
    rw [← c.area]; exact card_eq_of_cellSchur_eq hFc hHc.1 c.schur.symm
  have hg : 0 < g := by have := hfr.width_two; have := hfr.width_lt; omega
  have hHS := coincident_heights coincidentCoreChain c hnd hcase hsrc
  have hone' := hone
  obtain ⟨hk1, hk2, -, hnot, -⟩ := hone'
  obtain ⟨t, t', ⟨hq, h⟩ | ⟨hp, h⟩⟩ := hT
  · have hTH : IsTransportOf T H := by
      rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact ⟨t', Or.inl rfl⟩
      · exact ⟨t', Or.inr rfl⟩
    rcases hsrc.side with ⟨hk, hSF, hpA, -, -⟩ | ⟨-, -, hqA, -, -⟩
    · exact wide_row_side c.joint (sourceCore_of_reader c.joint hfr hSF hFc c.area) hfr.A_two
        hfr.B_two hfr.coprime hfr.width_two hfr.width_lt hfr.span_eq hSF hFc c.minH.1 c.minH.2.1
        c.schur hq hHS hTH hk2 (fun h => hnot ⟨hk, h⟩)
    · exact (mul_ne_of_coprime hfr.A_two hfr.coprime hg (hqA.symm.trans hq)).elim
  · have hTF : IsTransportOf T F := by
      rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact ⟨t', Or.inl rfl⟩
      · exact ⟨t', Or.inr rfl⟩
    rcases hsrc.side with ⟨-, -, hpA, -, -⟩ | ⟨hk, hSH, hqA, -, -⟩
    · exact (mul_ne_of_coprime hfr.A_two hfr.coprime hg (hpA.symm.trans hp)).elim
    · exact wide_row_side c.joint (sourceCore_of_reader c.joint hfr hSH hHc hHn) hfr.A_two
        hfr.B_two hfr.coprime hfr.width_two hfr.width_lt hfr.span_eq hSH hHc c.minF.1 c.minF.2.1
        c.schur.symm hp hHS hTF hk1 (fun h => hnot ⟨h, hk⟩)

end SkewRibbonPeriod
