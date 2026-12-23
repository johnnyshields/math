-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Reduction/LiteralCase.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Reduction/LiteralCase.lean
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Reduction/LiteralCase.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Reduction.ProbeSmall

/-!
# The literal and rotation cases

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Factor readout and the two-copy
reduction", subsection "Ordinary and mixed readout" (`sec:reduction`): "If \(U=E\) or \(E^*\),
transport its full upper mark to \(E\).  The fixed-width atlas identifies the marks, with only the
ordinary gauge as a possible double.  In the mixed case the mark is unique.  The recovered outer
functions then give exactly `eq:main-fiber`."

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.Plan SkewMarkedFactor SkewRibbonPeriod SkewGluing.MarkedInner

/-- **The fixed-width atlas.**  Two legal marks on one inner of the same width are equal or the
ordinary double. -/
theorem marks_same_inner {ω ω' : MarkedInner} (h : ω.IsLegal) (h' : ω'.IsLegal)
    (hE : ω'.E = ω.E) (hw : ω'.width = ω.width) :
    ω' = ω ∨ (0 < ω.width ∧
      ((ω.case = .a ∧ ω'.case = .b ∧ ω.v = ω'.v + eCell) ∨
        (ω.case = .b ∧ ω'.case = .a ∧ ω'.v = ω.v + eCell))) := by
  by_cases hW : ω.W = ∅
  · left
    have hw0 : ω.width = 0 := width_eq_zero_of_eq_empty hW
    have hW' : ω'.W = ∅ := by
      by_contra hne
      have := h'.width_pos_of_nonempty (Finset.nonempty_iff_ne_empty.mpr hne)
      omega
    obtain ⟨-, hv1, hc1⟩ := IsLegalEmpty.isEmptyMark ⟨h, hW⟩
    obtain ⟨-, hv2, hc2⟩ := IsLegalEmpty.isEmptyMark ⟨h', hW'⟩
    obtain ⟨E, W, v, cs⟩ := ω
    obtain ⟨E', W', v', cs'⟩ := ω'
    simp only at hE hW hW' hv1 hv2 hc1 hc2
    subst hE hW hW' hc1 hc2 hv1 hv2
    rfl
  · have hWne : ω.W.Nonempty := Finset.nonempty_iff_ne_empty.mpr hW
    have hwpos : 0 < ω.width := h.width_pos_of_nonempty hWne
    have hW' : ω'.W.Nonempty := by
      by_contra hne
      have hempty : ω'.W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have := width_eq_zero_of_eq_empty hempty
      omega
    rcases h.displacement_adjacent h' hWne hW' hE hw with a | a | a
    · exact Or.inl (h.eq_of_displacement h' hWne hW' hE a)
    · obtain ⟨c1, c2⟩ := h.double_cases h' hWne hW' hE hw a
      exact Or.inr ⟨hwpos, Or.inr ⟨c1, c2, a⟩⟩
    · obtain ⟨c1, c2⟩ := h'.double_cases h hW' hWne hE.symm hw.symm a
      exact Or.inr ⟨hwpos, Or.inl ⟨c2, c1, a⟩⟩

/-- **The literal and rotation cases of `thm:recognition`.** -/
theorem literal_mainFiber {n : ℕ} {F H : Diagram} {χ ψ : Chart} (h : OriginalCharts n F H χ ψ)
    (hp : χ.period = ψ.period)
    (hlit : (∃ τ : ℤ × ℤ, ψ.ω.E = translate τ χ.ω.E) ∨
      (∃ τ : ℤ × ℤ, ψ.ω.E = translate τ (SkewGluing.rotate χ.ω.E))) : MainFiber H χ := by
  have hχ := h.properF
  have hψ := h.properH
  have cF := h.minF.2.1
  have cH := h.minH.2.1
  have hP : cellSchur χ.parent = cellSchur ψ.parent := by
    obtain ⟨t, ht⟩ := cF
    obtain ⟨t', ht'⟩ := cH
    have := h.schur
    rw [ht, ht', cellSchur_translate, cellSchur_translate] at this
    exact this
  have hcat := same_category hχ hψ cF cH h.schur hp
  have hψrib : IsRibbon ψ.D := by
    have := equal_width_ribbon hχ hψ cF cH h.schur hp (ribbon_interior_empty h.ribbon)
    exact isRibbon_of_interior_empty hψ.1 this.2.2
  have hw : χ.ω.width = ψ.ω.width :=
    (equal_width_ribbon hχ hψ cF cH h.schur hp (ribbon_interior_empty h.ribbon)).1
  have hψl : ψ.ω.IsLegal := hψ.2.2.2
  have hωl : χ.ω.IsLegal := hχ.2.2.2
  -- the marks, up to translation and rotation
  obtain ⟨ω', δ, hω', hE, hr⟩ : ∃ (ω' : MarkedInner) (δ : ℤ × ℤ),
      (ω' = χ.ω ∨ ω' = χ.ω.rotate) ∧ ω'.E = translate δ ψ.ω.E ∧
      (ω' = ψ.ω.translate δ ∨
        (0 < ψ.ω.width ∧
          ((ψ.ω.case = .a ∧ ω'.case = .b ∧ ψ.ω.v = ω'.v + eCell) ∨
            (ψ.ω.case = .b ∧ ω'.case = .a ∧ ω'.v = ψ.ω.v + eCell)))) := by
    have key : ∀ (ω' : MarkedInner) (δ : ℤ × ℤ), ω'.IsLegal → ω'.E = translate δ ψ.ω.E →
        ω'.width = ψ.ω.width →
        (ω' = ψ.ω.translate δ ∨
          (0 < ψ.ω.width ∧
            ((ψ.ω.case = .a ∧ ω'.case = .b ∧ ψ.ω.v = ω'.v + eCell) ∨
              (ψ.ω.case = .b ∧ ω'.case = .a ∧ ω'.v = ψ.ω.v + eCell)))) := by
      intro ω' δ hl hE' hw'
      have := marks_same_inner (isLegal_translate δ hψl) hl hE' (by rw [width_translate]; exact hw')
      rw [width_translate] at this
      exact this
    rcases hlit with ⟨τ, hτ⟩ | ⟨τ, hτ⟩
    · have hE' : χ.ω.E = translate (-τ) ψ.ω.E := by
        rw [hτ, SkewGluing.translate_translate, neg_add_cancel, SkewGluing.translate_zero]
      exact ⟨χ.ω, -τ, Or.inl rfl, hE', key _ _ hωl hE' hw⟩
    · have hE' : χ.ω.rotate.E = translate (-τ) ψ.ω.E := by
        rw [hτ, SkewGluing.translate_translate, neg_add_cancel, SkewGluing.translate_zero]
        rfl
      exact ⟨χ.ω.rotate, -τ, Or.inr rfl, hE',
        key _ _ (isLegal_rotate hωl) hE' (by rw [width_rotate]; exact hw)⟩
  by_cases hm : χ.ω.case.IsMixed
  · have hmψ := hcat.mp hm
    obtain ⟨-, hDs⟩ := mixed_readout hχ hψ hm hmψ h.ribbon hψrib hp hP
    exact finish_mixed_marks hψ cH hmψ hDs hω' hE hr
  · have hoψ : ψ.ω.IsOrdinary := fun hh => hm (hcat.mpr hh)
    obtain ⟨-, hQ, -⟩ := ordinary_normalizer_eq hχ hψ hm hoψ hp hP
    exact finish_ordinary_marks hψ cH hQ hω' hE hr hm hoψ

end SkewRibbonRecognition
