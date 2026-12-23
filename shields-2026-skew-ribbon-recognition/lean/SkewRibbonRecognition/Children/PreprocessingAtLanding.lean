/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Children.PreprocessingWitnesses

/-! The common-selector preprocessing for a supplied pair of held finer charts. -/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied SkewRibbonRecognition.Comparison

set_option maxHeartbeats 1600000 in
/-- `rt:preprocessing` at any supplied common finer landing. The displayed narrower landing
retains the literal finer mark and both original coarse factors. -/
theorem preprocessing_on_common_finer_actual {n : ℕ} {F H : Diagram} {χ ψ : Chart}
    (h : OriginalCharts n F H χ ψ) (hp : χ.period = ψ.period) (C : CommonFiner χ ψ) :
    MainFiber H χ ∨ ∃ L : LandingData,
      L.μ = C.μ ∧ L.V = C.V ∧ L.V' = C.V' ∧ L.w = C.w ∧
      BranchCtx n F H χ ψ L ∧ CommonDominoUpper F H χ L := by
  classical
  by_cases hf : MainFiber H χ
  · exact Or.inl hf
  right
  have hD2 : χ.D.card = 2 := by
    by_contra hne
    exact hf (dominoProbeLarge n F H χ ψ h hp (by have := h.properF.2.1; omega))
  obtain ⟨b, ⟨t, ht⟩, ⟨t', ht'⟩, hw⟩ := C.rel
  set η := (if b then ψ.rotate else ψ).ω with hηdef
  have hη : η = ψ.ω ∨ η = ψ.ω.rotate := by
    cases b <;> simp [hηdef, Chart.rotate]
  have hback : ∀ {A B : Diagram} {u : ℤ × ℤ}, A = translate u B → B = translate (-u) A := by
    intro A B u hu
    rw [hu, SkewGluing.translate_translate, neg_add_cancel, SkewGluing.translate_zero]
  have hE : χ.ω.E = translate (-t) (C.μ.compose C.V) := hback ht
  have hU : η.E = translate (-t') (C.μ.compose C.V') := hback ht'
  have hEmin : (Chart.mk C.V C.μ).IsSourceMinimal χ.ω.E := by
    rw [hE, Chart.isSourceMinimal_translate_iff]
    exact C.minimal
  have hUmin : (Chart.mk C.V' C.μ).IsSourceMinimal η.E := by
    rw [hU, Chart.isSourceMinimal_translate_iff]
    exact C.minimalU
  have hne : ∀ u : ℤ × ℤ, C.V' ≠ translate u C.V := by
    intro u hu
    apply hf
    apply mainFiber_of_second_source h hp hη (s := -t' + (C.μ.outerShift u + t))
    rw [hU, hu, MarkedInner.compose_translate_outer u C.connV.2.1, ht,
      SkewGluing.translate_translate, SkewGluing.translate_translate, add_assoc]
  have hm : 3 ≤ span C.V := by
    by_contra hsmall
    obtain ⟨u, hu⟩ := eq_translate_of_span_le_two C.connV C.connV' (by omega)
      C.minimal.1.2.1 C.schur_eq
    exact hne u hu
  have hsp : (span χ.ω.E : ℤ) = (span C.V : ℤ) * C.μ.period + C.μ.width := by
    rw [hE, span_translate]
    exact MarkedInner.span_compose C.connV C.legal
  have hupper := h.properF.2.2.2
  have hQ : (span χ.ω.E : ℤ) = χ.ω.period + χ.ω.width := hupper.1.span_eq
  have hr := C.legal.period_pos
  have hp_lt : C.μ.period < χ.period := by
    change C.μ.period < χ.ω.period
    have h3 : (3 : ℤ) ≤ span C.V := by exact_mod_cast hm
    have hmul := mul_le_mul_of_nonneg_right h3 hr.le
    have hwn : (χ.ω.width : ℤ) < χ.ω.period := hupper.2.2.1.2
    have hvn : (0 : ℤ) ≤ C.μ.width := by positivity
    linarith
  have hND : ¬ C.μ.period ∣ χ.period :=
    fun hd => aligned_exit h.minF C.minimal.1 hEmin.2.1 hd hp_lt
  have hline : ¬ LineInner C.μ := by
    intro hl
    have harea : ¬ (χ.ω.compose (oppositeDomino χ.D)).card < F.card :=
      fun ha => hf (dominoProbeSmall n F H χ ψ h hp hD2 ha)
    rcases rtLineFiner_proved n F H χ ψ h hp hD2 harea η C.μ C.V C.V' hη hEmin hUmin
      C.schur_eq hl hND with h' | ⟨A, hA, hAF, hlt⟩ | ⟨A, hA, hAF, hlt⟩ | ⟨⟨A, hA, hAF, hlt⟩, _⟩
    · exact hf h'
    · exact (not_le.mpr hlt) (hEmin.2.2 A hA hAF)
    · exact (not_le.mpr hlt) (hUmin.2.2 A hA hAF)
    · exact (not_le.mpr hlt) (h.minF.2.2 A hA hAF)
  have hwn : (C.w : ℤ) < C.μ.period := by
    by_contra hn
    let ω := χ.ω.translate t
    have hω : ω.IsLegal := MarkedInner.isLegal_translate t hupper
    have hωE : ω.E = C.μ.compose C.V := ht.symm
    have hωw : ω.width = C.w := by
      change (χ.ω.translate t).width = C.w
      rwa [MarkedInner.width_translate]
    have hωQ : ω.period = χ.period := MarkedInner.period_translate t χ.ω
    have hωND : ¬ C.μ.period ∣ ω.period := by rwa [hωQ]
    rcases lt_or_eq_of_le (not_lt.mp hn) with hlt | heq
    · have hlt' : C.μ.period < ω.width := by rwa [hωw]
      rcases rtWide C.μ ω C.V C.minimal.1 hω hωE hlt' hωND with ⟨A, hA, hAE, -, -, hl⟩ | hL
      · exact (not_le.mpr hl) (C.minimal.2.2 A hA hAE)
      · exact hline hL
    · have heq' : (ω.width : ℤ) = C.μ.period := by rw [hωw]; exact heq.symm
      have hW : C.μ.W ≠ ∅ := by
        intro he
        have hv0 := MarkedInner.width_eq_zero_of_eq_empty he
        apply hND
        refine ⟨(span C.V : ℤ) - 1, ?_⟩
        change χ.ω.period = _
        rw [hw, ← heq] at hQ
        rw [hv0, Nat.cast_zero, add_zero] at hsp
        linarith
      rcases (rtBoundary C.μ ω C.V C.minimal.1 hω hωE heq' hωND).2 hW with hL | ⟨A, hA, hAE, hl⟩
      · exact hline hL
      · exact (not_le.mpr hl) (C.minimal.2.2 A hA hAE)
  have hneq : C.w ≠ C.μ.width := by
    intro he
    apply hND
    refine ⟨span C.V, ?_⟩
    change χ.ω.period = _
    rw [hw, he] at hQ
    linarith
  let L : LandingData := ⟨C.μ, C.V, C.V', C.w, C.legal, C.connV, C.connV', hm,
    span_eq_of_cellSchur_eq C.connV C.connV' C.schur_eq, C.schur_eq, hne, C.minimal, hwn, hneq⟩
  have hcard : L.E.card < n := by
    change (C.μ.compose C.V).card < n
    rw [ht, SkewGluing.card_translate, ← h.area]
    exact h.properF.inner_card_lt_of_chartOf h.minF.2.1
  have hb : BranchCtx n F H χ ψ L := ⟨h, hp, ribbonInheritance n F H χ ψ h hp,
    hline, ⟨b, ⟨t, ht⟩, ⟨t', ht'⟩, hw⟩, hcard⟩
  exact ⟨L, rfl, rfl, rfl, rfl, hb, common_domino_upper_of_branch hb hf⟩

end SkewRibbonRecognition
