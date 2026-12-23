/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.BoundaryApp.TerminalSignedCurrent
import SkewRibbonRecognition.Children.OrdinaryPairTransport

/-!
# Signed ordinary type-(b) geometry

Formalizes `ge:terminal-signed` and `ge:ordinary-amplified` in the original
type-(b) chart, using the rebuilt current after whole antitranspose.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison

variable {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}

private theorem ordinary_geometry_of_anti (hW : L.μ.W.Nonempty) (hc : L.μ.case = .b) :
    (Reflection (L.anti hW) ∨ AlignedSourceCharts (L.anti hW)) →
    Reflection L ∨ AlignedSourceCharts L := by
  rintro (h | ⟨A, B, hA, hB, hAE, hBU, hω, hSchur, hAlo, hBlo⟩)
  · have hnm : ¬ L.μ.case.IsMixed := by rw [hc]; simp [AttachCase.IsMixed]
    exact Or.inl (rotate_equivTranslate_of_anti ⟨L.legal, hW⟩ hnm h)
  have hAE' := atChart_isChartOf hA hAE
  have hBU' := atChart_isChartOf hB hBU
  rw [LandingData.anti_E, antitranspose_antitranspose] at hAE'
  rw [LandingData.anti_U, antitranspose_antitranspose] at hBU'
  have hmark : (atChart A).ω = (atChart B).ω := by
    unfold atChart
    simp only [← hω]
    split_ifs <;> rfl
  have hcoarse : cellSchur (atChart A).D = cellSchur (atChart B).D := by
    rw [atChart_D, atChart_D]
    unfold atOuter
    simp only [← hω]
    split_ifs
    · rw [cellSchur_antitranspose, cellSchur_antitranspose, hSchur]
    · exact hSchur
  refine Or.inr ⟨atChart A, atChart B, atChart_isProperLegal hA, atChart_isProperLegal hB,
    hAE', hBU', hmark, hcoarse, ?_, ?_⟩
  · rw [score_atChart]
    change A.score < (Chart.mk L.V L.μ.anti).score at hAlo
    rwa [← atChart_of_nonempty (χ := Chart.mk L.V L.μ) hW, score_atChart] at hAlo
  · rw [score_atChart]
    change B.score < (Chart.mk L.V' L.μ.anti).score at hBlo
    rwa [← atChart_of_nonempty (χ := Chart.mk L.V' L.μ) hW, score_atChart] at hBlo

private theorem delta_anti (L : LandingData) (hW : L.μ.W.Nonempty) : (L.anti hW).δ = L.δ := by
  change (L.μ.anti.width : ℤ) - L.w = _
  rw [MarkedInner.width_anti]; rfl

/-- `ge:terminal-signed` in the original type-(b) field, at either actual terminal entrance.
 The complete paired equations are given in that field. The current is that of the rebuilt whole
 landing used for the endpoint. The output refers to the original full mark and both sources. -/
theorem terminal_signed_physical_case_b {s t i j : ℤ}
    (hb : BranchCtx n F H χ ψ L) (hW : L.μ.W.Nonempty) (hc : L.μ.case = .b)
    (hph : L.μ.IsPhases s t) (hcur : CurrentEq (L.anti hW))
    (hpair : OrdinaryPairPhysicalB L.μ s t L.δ i j) (hδ : 0 < L.δ)
    (ht : let r := L.μ.period; let ε := (L.μ.width : ℤ) - s - t;
      (r ≤ i ∧ r ≤ i + ε) ∨ (r ≤ j ∧ r ≤ j + ε)) :
    Reflection L ∨ AlignedSourceCharts L := by
  obtain ⟨-, hca, hp, hWA, -, hr, hv⟩ := caseB_anti_data L.legal hc hph hW
  obtain ⟨k, k', hk, hpairA⟩ := ordinary_pair_marked_of_physical_b L.legal hc hW hph hpair
  have hδeq := delta_anti L hW
  rw [← hδeq] at hpairA hδ
  have hter : TerminalPair (L.anti hW).μ s t k j := by
    change TerminalPair L.μ.anti s t k j
    unfold TerminalPair
    rwa [hk, hr, hv]
  exact ordinary_geometry_of_anti hW hc
    (terminal_signed_marked_of_current (branchCtx_at hb hW) hcur hWA hca hp hpairA hter hδ)

/-- `ge:ordinary-amplified` in the original type-(b) field. The amplified object is formed only
 in the rebuilt orientation. Antitransposition identifies its actual opposite whole diagram and
 preserves its strict area; it does not identify the two fields' return normalizers. -/
theorem ordinary_amplified_physical_case_b {s t i j : ℤ}
    (hb : BranchCtx n F H χ ψ L) (hW : L.μ.W.Nonempty) (hc : L.μ.case = .b)
    (hph : L.μ.IsPhases s t) (hcur : CurrentEq (L.anti hW))
    (hpair : OrdinaryPairPhysicalB L.μ s t L.δ i j)
    (hpriv : let r := L.μ.period; let v : ℤ := L.μ.width; let ε := v - s - t;
      i < r ∧ j < r ∧ i + ε < r ∧ j + ε < r ∧
        (v < i - L.δ ∧ i - L.δ < r) ∧ (v < j - L.δ ∧ j - L.δ < r)) :
    (twoCopy L.μ).card < L.E.card ∧ (Reflection L ∨ AlignedSourceCharts L) := by
  obtain ⟨-, hca, hp, hWA, -, hr, hv⟩ := caseB_anti_data L.legal hc hph hW
  obtain ⟨k, k', hk, hpairA⟩ := ordinary_pair_marked_of_physical_b L.legal hc hW hph hpair
  have hδeq := delta_anti L hW
  rw [← hδeq] at hpairA
  have hprivA : PrivatePair (L.anti hW).μ s t (L.anti hW).δ k j := by
    change PrivatePair L.μ.anti s t (L.anti hW).δ k j
    unfold PrivatePair
    rw [hk, hr, hv, hδeq]
    obtain ⟨hi, hj, hi', hj', hiδ, hjδ⟩ := hpriv
    exact ⟨⟨hj, hi, hj', hi'⟩, hjδ, hiδ⟩
  obtain ⟨hZ, hgeom⟩ := ordinary_amplified_marked_actual (branchCtx_at hb hW) hcur hWA hca hp hpairA hprivA
  have hZeq : antitranspose (twoCopy (L.anti hW).μ) = twoCopy L.μ := by
    have hnm : ¬ L.μ.anti.case.IsMixed := by rw [hca]; simp [AttachCase.IsMixed]
    change antitranspose (L.μ.anti.compose row2) = L.μ.compose row2
    rw [MarkedInner.antitranspose_compose hnm row2_connected.2.1, MarkedInner.anti_anti]
  have hZ' : (twoCopy L.μ).card < L.E.card := by
    rw [← hZeq, card_antitranspose]
    rwa [LandingData.anti_E, card_antitranspose] at hZ
  exact ⟨hZ', ordinary_geometry_of_anti hW hc
    (hgeom.imp_right (aligned_improvement_witnesses (L.anti hW)))⟩

end SkewRibbonRecognition
