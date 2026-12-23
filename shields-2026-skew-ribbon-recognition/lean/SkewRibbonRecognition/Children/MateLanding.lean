/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.WholeRotation
import SkewRibbonRecognition.Reduction.LowerLanding
import SkewGluing.OlsonHarris

/-!
# Rebuild the mate landing over the common marked inner

Formalizes the original own-field exchange at `ph:landing`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison SkewRibbonPeriod

/-- The mate has its own landing, with the original coarse sources exchanged. Its minimum
comes from lower key invariance, not from recognition at the current size. -/
theorem mate_landing_of_current {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L) :
    ∃ L' : LandingData, L'.μ = L.μ ∧ L'.V = L.V' ∧ L'.V' = L.V ∧ L'.w = L.w ∧
      L'.E = L.U ∧ L'.U = L.E ∧ CurrentEq L' ∧
      ((∃ b : Bool, BranchCtx n (if b then SkewGluing.rotate H else H) F
        (if b then ψ.rotate else ψ) χ L')) := by
  obtain ⟨ho, he, ⟨hR, hwidth⟩, hnline, ⟨b, ⟨u, hu⟩, ⟨u', hu'⟩, hw⟩, harea⟩ := hb
  have hEc := L.legal.isConnectedSkew_compose L.connV
  have hUc := L.legal.isConnectedSkew_compose L.connV'
  have hEU : cellSchur L.E = cellSchur L.U :=
    cellSchur_compose_eq L.legal L.connV L.connV' L.schur_eq
  have hUarea := class_card_lt hEc harea (H := L.U) ⟨hUc, hEU.symm⟩
  have hUmin : (Chart.mk L.V' L.μ).IsSourceMinimal L.U := by
    apply sourceMinimal_transport (jointAt_of_below ho.joint hEc harea) ⟨hEc, rfl⟩
      ⟨hUc, hEU.symm⟩ L.minimal L.connV' ?_ L.schur_eq.symm (t := 0)
    · rw [SkewGluing.translate_zero]
    · have hcard := card_eq_of_cellSchur_eq L.connV L.connV'.1 L.schur_eq.symm
      rw [hcard]
      exact L.minimal.1.2.1
  let L' : LandingData :=
    { μ := L.μ
      V := L.V'
      V' := L.V
      w := L.w
      legal := L.legal
      connV := L.connV'
      connV' := L.connV
      span_ge := L.span_eq ▸ L.span_ge
      span_eq := L.span_eq.symm
      schur_eq := L.schur_eq.symm
      ne := fun t ht => L.ne (-t) (by
        rw [ht, SkewGluing.translate_translate, neg_add_cancel, SkewGluing.translate_zero])
      minimal := hUmin
      w_lt := L.w_lt
      w_ne := L.w_ne }
  have hQ : L'.Q = L.Q := by
    unfold LandingData.Q LandingData.S
    change (span L.U : ℤ) - L.w = (span L.E : ℤ) - L.w
    unfold LandingData.U LandingData.E
    rw [MarkedInner.span_compose L.connV L.legal, MarkedInner.span_compose L.connV' L.legal, L.span_eq]
  have hcur' : CurrentEq L' := by
    unfold CurrentEq at hcur ⊢
    rw [hQ]
    exact hcur.symm
  have hH : IsConnectedSkew H := by
    obtain ⟨x, hx⟩ := ho.minH.2.1
    rw [hx]
    exact isConnectedSkew_translate x (ho.properH.2.2.2.isConnectedSkew_compose ho.properH.1)
  have hF : IsConnectedSkew F := by
    obtain ⟨x, hx⟩ := ho.minF.2.1
    rw [hx]
    exact isConnectedSkew_translate x (ho.properF.2.2.2.isConnectedSkew_compose ho.properF.1)
  have hHcard : H.card = n := (card_eq_of_cellSchur_eq hF hH.1 ho.schur.symm).trans ho.area
  refine ⟨L', rfl, rfl, rfl, rfl, rfl, rfl, hcur', b, ?_⟩
  cases b
  · simp only [Bool.false_eq_true, ite_false] at hu' ⊢
    exact ⟨⟨ho.joint, hHcard, ho.schur.symm, ho.minH, ho.minF, hR,
      fun G hG => ho.noLine G (by rwa [ho.schur]), he.le⟩,
      he.symm, ⟨ho.ribbon, hwidth.symm⟩, hnline, ⟨false, ⟨u', hu'⟩, ⟨u, hu⟩,
        hwidth.symm.trans hw⟩, hUarea⟩
  · simp only [ite_true] at hu' ⊢
    have hs : cellSchur (SkewGluing.rotate H) = cellSchur F := by rw [cellSchur_rotate, ho.schur]
    exact ⟨⟨ho.joint, by rw [SkewGluing.Chart.card_rotate, hHcard], hs,
      Chart.isSourceMinimal_rotate ho.minH, ho.minF, SkewGluing.Plan.MN.isRibbon_rotate.mpr hR,
      fun G hG => ho.noLine G (by rwa [← hs]), he.le⟩,
      he.symm, ⟨ho.ribbon, (MarkedInner.width_rotate ψ.ω).trans hwidth.symm⟩, hnline,
      ⟨false, ⟨u', hu'⟩, ⟨u, hu⟩, (MarkedInner.width_rotate ψ.ω).trans (hwidth.symm.trans hw)⟩, hUarea⟩

end SkewRibbonRecognition
