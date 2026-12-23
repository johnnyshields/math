-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActivationProofs5Assembly.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActivationProofs5Assembly.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActivationProofs5Assembly.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ActivationProofs5Dual
import SkewRibbonRecognition.Completion.ActivationProofs5Landing

/-!
# `ph:activation` at the ordinary and empty uppers

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:activation` (`sec:comparison`) and the
whole-chart transport `rt:transports` (`app:boundary`).

For a matched pair `ω`, `ω'` with a common upper overlap and attachment case:

* case (a): `globalScalarComparison_a` (the ordinary-activation bookkeeping of
  `ActivationProofs5Landing`);
* case (b): the whole antitransposition of the pair (`rtTransports_proved`: the marks `ω.anti`,
  `ω'.anti` are legal of case (a) on `AT E`, `AT U` with the antitransposed whole parents) gives
  `𝒢_Q(AT E) = 𝒢_Q(AT U)`, and `ph:structured-dual` (`diagramGlobalScalar_antitranspose`) with the
  mate implications of both sources returns `𝒢_Q(E) = 𝒢_Q(U)` (`globalScalarComparison_b`);
* the empty upper is the row-mark splice (`activation_of_rowMarks`).

`phActivation_of_mixed` assembles `PhActivation'` from the one remaining input, the mixed
cases (c) and (d) of a positive upper (`MixedUpperInput`), which `ph:mixed-compound` supplies.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

section Cases

variable {L : LandingData} {ω ω' : MarkedInner}

theorem activationHyp'_hpos (h : ActivationHyp' L ω ω') (hWn : ω.W.Nonempty) : 0 < L.w := by
  obtain ⟨⟨hl, -, -, -, hw, -, -, -⟩, -, -⟩ := h
  have := (show ω.IsLegalNonempty from ⟨hl, hWn⟩).width_pos
  have e : ω.widthZ = (ω.width : ℤ) := rfl
  omega

theorem activationHyp'_hwS (h : ActivationHyp' L ω ω') : (L.w : ℤ) < span L.E := by
  obtain ⟨⟨hl, -, hE, -, hw, -, -, -⟩, -, -⟩ := h
  have e := (period_span hl).2
  have := (period_span hl).1
  rw [hE] at e
  omega

/-- **The ordinary case (a).** -/
theorem globalScalarComparison_a (h : ActivationHyp' L ω ω') (hWn : ω.W.Nonempty)
    (hca : ω.case = .a) : diagramGlobalScalar L.E L.Q = diagramGlobalScalar L.U L.Q := by
  obtain ⟨⟨hl, hl', hE, hU, hw, hw', hpar, -⟩, hWW, hcc⟩ := id h
  have hM : MatchedPair L.E L.U L.w ω ω' :=
    ⟨hl, hl', hE, hU, hw, hw', hWW, hcc, windowAgree_landing L⟩
  have hs : cellSchur L.E = cellSchur L.U :=
    cellSchur_compose_eq L.legal L.connV L.connV' L.schur_eq
  exact globalScalar_eq_of_matched hM hca hWn hpar hs

/-- **The ordinary case (b), by whole antitransposition and the structured dual.** -/
theorem globalScalarComparison_b (h : ActivationHyp' L ω ω') (hWn : ω.W.Nonempty)
    (hcb : ω.case = .b) : diagramGlobalScalar L.E L.Q = diagramGlobalScalar L.U L.Q := by
  obtain ⟨⟨hl, hl', hE, hU, hw, hw', hpar, -⟩, hWW, hcc⟩ := id h
  have hW' : ω'.W.Nonempty := hWW ▸ hWn
  have hEc : IsConnectedSkew L.E := L.legal.isConnectedSkew_compose L.connV
  have hUc : IsConnectedSkew L.U := L.legal.isConnectedSkew_compose L.connV'
  have hspan : span L.E = span L.U := span_E_U L
  have hwS := activationHyp'_hwS h
  have hw0 := activationHyp'_hpos h hWn
  have hanti : MatchedPair (antitranspose L.E) (antitranspose L.U) L.w ω.anti ω'.anti :=
    ⟨MarkedInner.isLegal_anti hl hWn, MarkedInner.isLegal_anti hl' hW', by
        rw [MarkedInner.anti_E, hE], by rw [MarkedInner.anti_E, hU],
      by rw [MarkedInner.width_anti, hw], by rw [MarkedInner.width_anti, hw'],
      by rw [MarkedInner.anti_W, MarkedInner.anti_W, hWW],
      by rw [MarkedInner.anti_case, MarkedInner.anti_case, hcc],
      windowAgree_anti hEc hUc hwS.le (windowAgree_landing L)⟩
  have hca : ω.anti.case = .a := by rw [MarkedInner.anti_case, hcb]; rfl
  have hWn' : ω.anti.W.Nonempty := by
    rw [MarkedInner.anti_W]; exact antitranspose_nonempty_iff.mpr hWn
  have hpar' : cellSchur (twoCopy ω.anti) = cellSchur (twoCopy ω'.anti) := by
    unfold twoCopy
    rw [← MarkedInner.antitranspose_compose_of_isLegal hl row2_connected,
      ← MarkedInner.antitranspose_compose_of_isLegal hl' row2_connected,
      cellSchur_antitranspose, cellSchur_antitranspose]
    exact congrArg _ hpar
  have hs : cellSchur L.E = cellSchur L.U :=
    cellSchur_compose_eq L.legal L.connV L.connV' L.schur_eq
  have hs' : cellSchur (antitranspose L.E) = cellSchur (antitranspose L.U) := by
    rw [cellSchur_antitranspose, cellSchur_antitranspose, hs]
  have key := globalScalar_eq_of_matched hanti hca hWn' hpar' hs'
  rw [span_antitranspose] at key
  obtain ⟨hmE, hmU⟩ := activation_mates h.1
  have dE := diagramGlobalScalar_antitranspose hEc L.w hw0 hwS hmE
  have dU := diagramGlobalScalar_antitranspose hUc L.w hw0 (by rw [← hspan]; exact hwS)
    (by rw [← hspan]; exact hmU)
  rw [← hspan] at dU
  have eQ : L.Q = (span L.E : ℤ) - L.w := rfl
  have key' : diagramGlobalScalar (antitranspose L.E) L.Q =
      diagramGlobalScalar (antitranspose L.U) L.Q := key
  rw [eQ] at key' ⊢
  rw [dE, dU] at key'
  have hne : (-1 : Lambda) ^ (L.w + 1) ≠ 0 := pow_ne_zero _ (by simp)
  exact schurInvolution_involutive.injective (mul_left_cancel₀ hne key')

/-- **The ordinary global scalar comparison.**  At a matched pair with a common nonempty upper
overlap of an ordinary attachment case, `𝒢_Q(E) = 𝒢_Q(U)`. -/
theorem globalScalarComparison_ordinary (h : ActivationHyp' L ω ω') (hWn : ω.W.Nonempty)
    (hord : ¬ ω.case.IsMixed) : diagramGlobalScalar L.E L.Q = diagramGlobalScalar L.U L.Q := by
  cases hc : ω.case
  · exact globalScalarComparison_a h hWn hc
  · exact globalScalarComparison_b h hWn hc
  · exact absurd (by rw [hc]; exact Or.inl rfl) hord
  · exact absurd (by rw [hc]; exact Or.inr rfl) hord

/-- **`ph:activation` at an ordinary or empty upper.** -/
theorem activation_of_ordinary (h : ActivationHyp' L ω ω') (hord : ¬ ω.case.IsMixed) :
    ActivationStatement L := by
  by_cases hW : ω.W = ∅
  · have hW' : ω'.W = ∅ := h.2.1 ▸ hW
    obtain ⟨⟨hl, hl', hE, hU, hw, hw', hpar, -⟩, -, -⟩ := id h
    have e1 := (show ω.IsLegalEmpty from ⟨hl, hW⟩).isEmptyMark
    have e2 := (show ω'.IsLegalEmpty from ⟨hl', hW'⟩).isEmptyMark
    exact activation_of_rowMarks h.1 (isRowMark_of_isEmptyMark e1) (isRowMark_of_isEmptyMark e2)
      e1.2.2 e2.2.2
  · exact ⟨currentEq_of_globalScalar_eq L (globalScalarComparison_ordinary h
      (Finset.nonempty_iff_ne_empty.mpr hW) hord), activation_mates h.1⟩

/-- The mixed uppers (c) and (d) of positive width: the raised current equality at a matched pair
with a common nonempty upper overlap, the output of `ph:mixed-compound`. -/
def MixedUpperInput : Prop :=
  ∀ (L : LandingData) (ω ω' : MarkedInner), ActivationHyp' L ω ω' → ω.W.Nonempty →
    ω.case.IsMixed → CurrentEq L

/-- **`ph:activation` at a matched pair with a common upper overlap**, from the mixed input. -/
theorem phActivation_of_mixed (hM : MixedUpperInput) : PhActivation' := by
  intro L ω ω' h
  by_cases hmix : ω.case.IsMixed
  · by_cases hW : ω.W = ∅
    · exfalso
      have hl : ω.IsLegalEmpty := ⟨h.1.1, hW⟩
      have := hl.case_a
      rw [this] at hmix
      rcases hmix with h1 | h1 <;> cases h1
    · exact ⟨hM L ω ω' h (Finset.nonempty_iff_ne_empty.mpr hW) hmix, activation_mates h.1⟩
  · exact activation_of_ordinary h hmix

end Cases

end SkewRibbonRecognition
