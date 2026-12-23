/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.BoundaryApp.BranchGeometry
import SkewRibbonRecognition.Children.EndpointSpliceCurrent

/-!
# The signed terminal comparison at the actual current

Formalizes `ge:terminal-signed` in `shields-2026-skew-ribbon-recognition.tex`
for an ordinary case-(a) landing.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison Endpoints

/-- The improving alternative of the signed comparison, retaining both actual source charts. -/
def AlignedSourceCharts (L : LandingData) : Prop :=
  ∃ A B : Chart, A.IsProperLegal ∧ B.IsProperLegal ∧ A.IsChartOf L.E ∧ B.IsChartOf L.U ∧
    A.ω = B.ω ∧ cellSchur A.D = cellSchur B.D ∧
    A.score < (Chart.mk L.V L.μ).score ∧ B.score < (Chart.mk L.V' L.μ).score

variable {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}

/-- The actual mixed upper excludes the terminal contacts, using its own current. -/
theorem mixed_upper_terminal_false_of_current (hb : BranchCtx n F H χ ψ L)
    (hcur : CurrentEq L) (hW : L.μ.W.Nonempty) (hca : L.μ.case = .a)
    (hph : L.μ.IsPhases (L.μ.width : ℤ) 0) (hδ : 0 < L.δ) (hmix : χ.ω.case.IsMixed) : False := by
  have hwv : L.w < L.μ.width := by unfold LandingData.δ at hδ; omega
  have hHT : HalfTurnPair L := by
    rcases principalStar_proved L hW hca hwv (globalScalar_eq_of_currentEq L hcur) with ⟨u, hu⟩ | h
    · exact (L.ne u hu).elim
    · exact h
  obtain ⟨-, ⟨u, hE⟩, -, hw⟩ := hb.2.2.2.2.1
  let O : OriginalMark L := ⟨χ.ω.translate u, MarkedInner.isLegal_translate u hb.1.properF.2.2.2,
    by rw [MarkedInner.translate_E, hE], by rw [MarkedInner.width_translate, hw]⟩
  have hm : O.ω.case.IsMixed := by
    change (χ.ω.translate u).case.IsMixed
    rwa [MarkedInner.translate_case]
  apply false_of_mixed_upper L hW hph hδ O hm
  rcases Nat.eq_zero_or_pos L.w with hw0 | hw0
  · exact keyAdj_returned_zero hca hW hph hw0
  · have I := rowValueInputsMin_of_landing_halfTurn' hb hcur hca hW hph hwv hHT
    have hz := rowValueZero_of_inputs hca hW hph (I.toInputs hca hW hph hwv) hw0 hwv
    exact keyAdj_eq_of_rowValueZero hca hW hph hz (by exact_mod_cast hw0) (by exact_mod_cast hwv)

/-- At the true terminal contacts, the retained current supplies the physical splice, or excludes
 the mixed upper. No condition on the prescribed fiber is used. -/
theorem terminal_endpoint_of_current (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L)
    (hW : L.μ.W.Nonempty) (hca : L.μ.case = .a)
    (hph : L.μ.IsPhases (L.μ.width : ℤ) 0) (hδ : 0 < L.δ) :
    Reflection L ∨ ImprovingChart L := by
  by_cases hmix : χ.ω.case.IsMixed
  · exact (mixed_upper_terminal_false_of_current hb hcur hW hca hph hδ hmix).elim
  obtain ⟨-, ⟨u, hE⟩, -, hw⟩ := hb.2.2.2.2.1
  have hv : 0 < L.μ.width := by
    have := (show L.μ.IsLegalNonempty from ⟨L.legal, hW⟩).width_pos
    have : L.μ.widthZ = (L.μ.width : ℤ) := rfl
    omega
  have hy : EndpointHyp L := ⟨by unfold finerKind; rw [ite_eq_right (by omega), hca], hph,
    ⟨⟨χ.ω.translate u, MarkedInner.isLegal_translate u hb.1.properF.2.2.2,
      by rw [MarkedInner.translate_E, hE], by rw [MarkedInner.width_translate, hw]⟩,
      by change ¬ (χ.ω.translate u).case.IsMixed; rwa [MarkedInner.translate_case]⟩,
    by unfold LandingData.δ at hδ; omega⟩
  exact endpoint_splice_proved L n hy (endpointSplice_statement_of_current hb hcur) hb.1.joint

/-- `ge:terminal-signed` at either terminal entrance with the two actual marked coface
 identities and the whole current. -/
theorem terminal_signed_marked_of_current {s t : ℤ}
    {jk : Fin (cellProfile L.μ.E).1} {jk' : Fin (cellProfile L.μ.rotate.E).1} {i : ℤ}
    (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L)
    (hW : L.μ.W.Nonempty) (hca : L.μ.case = .a) (hph : L.μ.IsPhases s t)
    (hpair : OrdinaryPairMarked L.μ s t L.δ jk jk' i) (hter : TerminalPair L.μ s t jk i)
    (hδ : 0 < L.δ) : Reflection L ∨ AlignedSourceCharts L := by
  have hExit : ((∃ w, SkewGluing.rotate L.μ.E = translate w L.μ.E) ∨ ImprovingChart L ∨
      (s.toNat = L.μ.width ∧ t.toNat = 0)) → Reflection L ∨ ImprovingChart L := by
    rintro (⟨w, hw⟩ | h | ⟨hs, ht⟩)
    · exact Or.inl (rotate_equivTranslate_of_diagram L.legal (Or.inl hca) hw)
    · exact Or.inr h
    · have hs0 := hph.1
      have ht0 := hph.2.2.1
      have hs' : s = (L.μ.width : ℤ) := by omega
      have ht' : t = 0 := by omega
      rw [hs', ht'] at hph
      exact terminal_endpoint_of_current hb hcur hW hca hph hδ
  obtain ⟨hm1, hm2, hm1v, hm2v⟩ := markCofactor_data L.legal hca hph hW
  have hl : L.μ.IsLegalNonempty := ⟨L.legal, hW⟩
  have hn : L.μ.E.card < n :=
    (L.minimal.1.inner_card_lt_of_chartOf L.minimal.2.1).trans hb.2.2.2.2.2
  obtain ⟨hjk', hi0, hine, hiN, hine', hiN', ⟨σ, hGeq, hPeq⟩, hiε, -, -, -, -⟩ := hpair
  have result : Reflection L ∨ ImprovingChart L := by
    rcases hter with hG | hP
    · exact hExit (terminal_core_any_marked hl hca hph jk jk' hm1 hm2 hm1v hm2v hGeq hG.1
        (by rw [hjk']; exact hG.2) hjk' hb.1.joint hn)
    · exact hExit (terminal_P_any_marked hl hca hph hm1 hm2 hm1v hm2v hi0 hine hiN
        (by omega) hine' hiN' hPeq hP.1 hP.2 rfl hb.1.joint hn)
  exact result.imp_right (aligned_improvement_witnesses L)

end SkewRibbonRecognition
