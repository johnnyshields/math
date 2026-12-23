-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Reduction/ProbeFinish.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Reduction/ProbeFinish.lean
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Reduction/ProbeFinish.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Reduction.ProbeMarks
import SkewRibbonRecognition.Reduction.DominoProbe

/-!
# From equal marks to the prescribed fiber

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Factor readout and the two-copy
reduction", subsection "Why the remaining original outer has two cells" (`sec:reduction`,
`rt:domino-probe`): "The recovered outer functions give `eq:main-fiber`."

If the second chart's mark equals the first chart's mark up to translation and rotation, or up to
the ordinary gauge, and its outer function is the matching function, then the second diagram lies in
the prescribed fiber of the first chart.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.Plan SkewGluing.MarkedInner

theorem fiberClass_rotate (ω : MarkedInner) (Q : Lambda) :
    fiberClass cellSchur ω.rotate Q = fiberClass cellSchur ω Q := by
  have key : ∀ ω₀ : MarkedInner, fiberClass cellSchur ω₀.rotate Q ⊆ fiberClass cellSchur ω₀ Q := by
    rintro ω₀ F ⟨F', ⟨A, hA, hc, hQ, hF⟩, t, hFt⟩
    refine ⟨F', ⟨A, hA, hc, hQ, ?_⟩, t, hFt⟩
    rcases hF with h | h
    · exact Or.inr h
    · exact Or.inl (by rw [h, MarkedInner.rotate_rotate])
  refine Set.Subset.antisymm (key ω) ?_
  have := key ω.rotate
  rwa [MarkedInner.rotate_rotate] at this

/-- **`eq:main-fiber` from the identification of the marks.** -/
theorem mainFiber_of_marks {χ ψ : Chart} {H : Diagram} (hψ : ψ.IsProperLegal)
    (hH : ψ.IsChartOf H) {ω' : MarkedInner} {δ : ℤ × ℤ}
    (hω' : ω' = χ.ω ∨ ω' = χ.ω.rotate) (hE : ω'.E = translate δ ψ.ω.E)
    (hr : ω' = ψ.ω.translate δ ∨
      (0 < ψ.ω.width ∧
        ((ψ.ω.case = .a ∧ ω'.case = .b ∧ ψ.ω.v = ω'.v + eCell) ∨
          (ψ.ω.case = .b ∧ ω'.case = .a ∧ ω'.v = ψ.ω.v + eCell))))
    (hA : ω' = ψ.ω.translate δ → cellSchur ψ.D = cellSchur χ.D)
    (hB : ¬ ω' = ψ.ω.translate δ → cellSchur ψ.D = schurInvolution (cellSchur χ.D)) :
    MainFiber H χ := by
  have hω'F : fiberClass cellSchur ω' (cellSchur χ.D) = fiberClass cellSchur χ.ω (cellSchur χ.D) := by
    rcases hω' with rfl | rfl
    · rfl
    · exact fiberClass_rotate _ _
  have hω'F' : ∀ Q, fiberClass cellSchur ω' Q = fiberClass cellSchur χ.ω Q := by
    intro Q
    rcases hω' with rfl | rfl
    · rfl
    · exact fiberClass_rotate _ _
  obtain ⟨hDc, hD2, -, -⟩ := hψ
  -- `H` lies in the fiber of its own chart
  obtain ⟨t, ht⟩ := hH
  have hHψ : H ∈ fiberClass cellSchur ψ.ω (cellSchur ψ.D) :=
    ⟨ψ.parent, ⟨ψ.D, hDc, hD2, rfl, Or.inl rfl⟩, t, ht⟩
  have hHtr : H ∈ fiberClass cellSchur (ψ.ω.translate δ) (cellSchur ψ.D) := by
    rw [fiberClass_translate_inner]; exact hHψ
  unfold MainFiber
  rcases em (ω' = ψ.ω.translate δ) with hA' | hB'
  · rw [← hω'F' (cellSchur χ.D), hA' , ← hA hA']
    exact hHtr
  · have hrB := hr.resolve_left hB'
    have hC := hB hB'
    obtain ⟨-, hgauge⟩ := hrB
    have hEq : (ψ.ω.translate δ).E = ω'.E := by rw [hE]; rfl
    rcases hgauge with ⟨ha, hb, hv⟩ | ⟨ha, hb, hv⟩
    · -- `ψ` is case (a), `ω'` is case (b)
      have := fiberClass_gauge (ωa := ψ.ω.translate δ) (ωb := ω') hEq ha hb hv (cellSchur ψ.D)
      have e : schurInvolution (cellSchur ψ.D) = cellSchur χ.D := by
        rw [hC, schurInvolution_involutive]
      rw [e] at this
      rw [← hω'F' (cellSchur χ.D), ← this]
      exact hHtr
    · have := fiberClass_gauge (ωa := ω') (ωb := ψ.ω.translate δ) hEq.symm hb ha hv
        (cellSchur χ.D)
      rw [← hC] at this
      rw [← hω'F' (cellSchur χ.D), this]
      exact hHtr

end SkewRibbonRecognition
