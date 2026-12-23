-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Reduction/SmallSpan.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Reduction/SmallSpan.lean
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Reduction/SmallSpan.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Reduction.ProbeSmall

/-!
# Connected diagrams of span at most two

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Factor readout and the two-copy
reduction", subsection "The remaining geometric domain" (`sec:reduction`): "Equal coarse
functions with \(M\le2\) ... force literal equality."

A connected diagram of span two has a singleton on each of its two diagonals, so it is a domino;
the functions `h₂` and `e₂` of the horizontal and vertical domino differ.  Hence two proper
connected diagrams of span at most two with equal functions are translates.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.Plan

theorem content_injOn_of_span_le_two {D : Diagram} (hD : IsConnectedSkew D) (h2 : span D ≤ 2) :
    Set.InjOn content (D : Set (ℤ × ℤ)) := by
  have hsh := isConnectedSkew_iff_diagonal.mp hD
  intro x hx y hy hxy
  have hxc : content x ∈ contents D := mem_contents_of_mem hx
  have hceq := hsh.contents_eq
  have hspan : (span D : ℤ) = maxContent D - minContent D + 1 := span_eq_of_isConnectedSkew hD
  have hend : diagLo D (content x) = diagHi D (content x) := by
    refine hsh.2.2.2.2 (content x) hxc ?_
    have h1 := minContent_le hxc
    have h2' := le_maxContent hxc
    by_cases hlow : content x - 1 ∈ contents D
    · right
      intro hup
      rw [hceq, Finset.mem_Icc] at hlow hup
      omega
    · left; exact hlow
  have hx1 := diagLo_le hx (rfl : content x = content x)
  have hx2 := le_diagHi hx (rfl : content x = content x)
  have hy1 := diagLo_le hy hxy.symm
  have hy2 := le_diagHi hy hxy.symm
  have h1 : x.1 = y.1 := by omega
  ext
  · exact h1
  · simp only [content] at hxy; omega

theorem isRibbon_of_span_le_two {D : Diagram} (hD : IsConnectedSkew D) (h2 : span D ≤ 2) :
    IsRibbon D := by
  refine ⟨hD, ?_⟩
  have := Finset.card_image_of_injOn (content_injOn_of_span_le_two hD h2)
  unfold span contents
  exact this.symm

theorem hPos_two_ne_elem_two : (hPos 2 : Lambda) ≠ elem 2 := by
  intro h
  rw [hPos_two, elem_two] at h
  have := congrArg (MvPolynomial.aeval (fun k : ℕ+ => if k = 1 then (1 : ℚ) else 0)) h
  simp at this

/-- Two proper connected diagrams of span at most two with equal functions are translates. -/
theorem eq_translate_of_span_le_two {V V' : Diagram} (hV : IsConnectedSkew V) (hV' : IsConnectedSkew V')
    (h2 : span V ≤ 2) (hc : 2 ≤ V.card) (hs : cellSchur V = cellSchur V') :
    ∃ t : ℤ × ℤ, V' = translate t V := by
  have hrib := isRibbon_of_span_le_two hV h2
  have hspan : span V = 2 := by
    have : V.card = span V := hrib.2
    omega
  have hcard : V.card = 2 := by rw [hrib.2, hspan]
  have hdom := ribbon_two_isDomino hrib hcard
  have hspan' : span V' = 2 := by
    have := span_eq_of_cellSchur_eq hV hV' hs
    omega
  have hrib' := isRibbon_of_span_le_two hV' (by omega)
  have hcard' : V'.card = 2 := by rw [hrib'.2, hspan']
  have hdom' := ribbon_two_isDomino hrib' hcard'
  obtain ⟨t, ht | ht⟩ := hdom <;> obtain ⟨t', ht' | ht'⟩ := hdom'
  · exact ⟨t' - t, by rw [ht', ht, SkewGluing.translate_translate]; congr 1; abel⟩
  · exfalso
    apply hPos_two_ne_elem_two
    have e1 : cellSchur V = hPos 2 := by rw [ht, cellSchur_translate, cellSchur_rowTwo']
    have e2 : cellSchur V' = elem 2 := by
      rw [ht', cellSchur_translate, cellSchur_antitranspose, cellSchur_rowTwo', schurInvolution_hPos]
    rw [← e1, ← e2, hs]
  · exfalso
    apply hPos_two_ne_elem_two
    have e1 : cellSchur V = elem 2 := by
      rw [ht, cellSchur_translate, cellSchur_antitranspose, cellSchur_rowTwo', schurInvolution_hPos]
    have e2 : cellSchur V' = hPos 2 := by rw [ht', cellSchur_translate, cellSchur_rowTwo']
    rw [← e2, ← hs, e1]
  · exact ⟨t' - t, by rw [ht', ht, SkewGluing.translate_translate]; congr 1; abel⟩

end SkewRibbonRecognition
