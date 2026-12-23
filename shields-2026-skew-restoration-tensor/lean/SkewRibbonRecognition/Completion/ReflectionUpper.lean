-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ReflectionUpper.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ReflectionUpper.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ReflectionUpper.lean (dependency closure of the cell admission)
import SkewGluing.MarkLocality
import SkewRibbonRecognition.Completion.SelfInnerNFUpper

/-!
# A diagram whose end windows are symmetric has no mixed mark

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`: "the half-turn fixing `J` ...
the two attachments are of the same kind: every narrow upper is ordinary."

If a normalized connected diagram `E` of span `N` and its half-turn `E' = rotate E + u` satisfy the
window hypotheses of `shields-2026-skew-gluing.tex#lem:gluing-mark-locality` (`MarkWindows E E' τ N w`),
a legal mark of `E` of
width `w` with nonempty lower copy is not mixed.  The half-turn of the mark is a legal mark of `E'`
(`isLegal_rotate`, `isLegal_translate`) of case `rotate` and the same width, mark locality
carries it back to `E`, and a mixed legal mark is the only one of its width on its diagram
(`IsLegal.eq_of_isMixed`), forcing `rotate case = case`, impossible for (c) and (d).

* `not_isMixed_of_selfWindows`.

Sorry-free.
-/

namespace SkewGluing

open MarkedInner

theorem not_isMixed_of_selfWindows {E E' : Diagram} {τ : ℤ × ℤ} {N w : ℕ}
    (M : MarkWindows E E' τ N w) {u : ℤ × ℤ} (hE' : E' = translate u (rotate E))
    {ω : MarkedInner} (hω : ω.IsLegal) (hW : ω.W.Nonempty) (hE : ω.E = E)
    (hwid : ω.width = w) : ¬ ω.case.IsMixed := by
  intro hmix
  set ω₁ : MarkedInner := (ω.rotate).translate u with hω₁
  have h₁ : ω₁.IsLegal := isLegal_translate u (isLegal_rotate hω)
  have hE₁ : ω₁.E = E' := by
    rw [hE', ← hE]; rfl
  have hW₁ : ω₁.W.Nonempty := by
    have h1 : ω.upper.Nonempty := hW.image _
    have h2 : (SkewGluing.rotate ω.upper).Nonempty := h1.image _
    exact h2.image _
  have hv₁ : ω₁.v = ω.v := rfl
  have hc₁ : ω₁.case = ω.case.rotate := rfl
  have hw₁ : ω₁.width = w := by
    rw [← hwid]; simp only [hω₁, width_translate, width_rotate]
  have hnon₁ := h₁.isNonemptyMark hW₁
  have hr₁ := hnon₁.W_range (hE₁ ▸ M.conn')
  have hmin' : minContent E' = 0 := by
    have := content_sw (M.conn'.2.1)
    rw [M.sw_eq'] at this
    simpa [content] using this.symm
  have hspan₁ := h₁.1.span_eq
  rw [hE₁, M.span_eq'] at hspan₁
  have L' : LocalMark E' N w ω₁.W ω₁.v := by
    refine ⟨hE₁ ▸ hnon₁.2.2.1, fun x hx => ?_, ?_⟩
    · have hmn : minContent ω₁.W ≤ content x := minContent_le (content_mem_contents hx)
      have hmx : content x ≤ maxContent ω₁.W := le_maxContent (content_mem_contents hx)
      rw [hE₁] at hr₁
      rw [hr₁.1, hmin'] at hmn
      rw [hr₁.2, hmin', hw₁] at hmx
      omega
    · have : ω₁.period = content ω₁.v := rfl
      rw [hw₁] at hspan₁
      omega
  have hleg₁ : (MarkedInner.mk E' ω₁.W ω₁.v ω₁.case).IsLegal := by
    have : MarkedInner.mk E' ω₁.W ω₁.v ω₁.case = ω₁ := by rw [← hE₁]
    rw [this]; exact h₁
  have hleg₂ := (mark_locality M.symm L' ω₁.case).mp hleg₁
  set ω₂ : MarkedInner := MarkedInner.mk E ω₁.W (ω₁.v + -τ) ω₁.case with hω₂
  have hW₂ : ω₂.W.Nonempty := hW₁
  have hE₂ : ω₂.E = ω.E := hE.symm
  have hw₂ : ω₂.width = ω.width := by
    rw [hwid]; exact hw₁
  have := hω.eq_of_isMixed hleg₂ hW hW₂ hE₂ hw₂ hmix
  have hcase : ω.case.rotate = ω.case := by
    have h2 : ω₂.case = ω.case := congrArg MarkedInner.case this
    rw [← hc₁]; exact h2
  revert hmix hcase
  cases ω.case <;> simp [AttachCase.IsMixed, AttachCase.rotate]

end SkewGluing

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- **The window hypotheses of `shields-2026-skew-gluing.tex#lem:gluing-mark-locality` for the landing
source and its half-turn.**
For a self-reflecting finer, the normalized source `E` and the normalization of its half-turn have
the same cells on the first `w + 1` diagonals, and agree up to a translation `τ` on the last
`w + 1` diagonals: the first and last `r`-diagonal windows of `E` are the end windows of the copies
of the self-rotational `J` (`IsLegal.compose_first_window`, `IsLegal.compose_last_window`), which
the half-turn exchanges.  Not proved: it needs the translation bookkeeping of the two window
lemmas. -/
def ReflectionWindows : Prop :=
  ∀ L : LandingData, Reflection L → (L.μ.W = ∅ ∨ L.μ.case = .a) → 1 ≤ L.w →
    ∃ τ : ℤ × ℤ, MarkWindows (SkewGluing.normalize L.E)
      (SkewGluing.normalize (SkewGluing.rotate (SkewGluing.normalize L.E))) τ (span L.E) L.w

/-- **A self-reflecting finer has an empty or ordinary original upper**, from the window
hypotheses. -/
theorem reflectionUpperOrdinary_of_windows (hWin : ReflectionWindows) :
    ReflectionUpperOrdinary := by
  intro n F H χ ψ L hb hmf hRef hca
  by_cases hW : χ.ω.W = ∅
  · exact Or.inl hW
  right
  have hWn : χ.ω.W.Nonempty := Finset.nonempty_iff_ne_empty.mpr hW
  refine ⟨hWn, ?_⟩
  obtain ⟨hO, -, -, -, ⟨b, ⟨t1, hE1⟩, -, hwL⟩, -⟩ := hb
  have hωl : χ.ω.IsLegal := hO.properF.2.2.2
  have hw1 : 1 ≤ L.w := by
    have := hωl.width_pos_of_nonempty hWn
    omega
  obtain ⟨τ, M⟩ := hWin L hRef hca hw1
  set ω0 : MarkedInner := χ.ω.translate (-(sw χ.ω.E)) with hω0
  have hEne : χ.ω.E.Nonempty := hωl.1.1.2.1
  have hE0 : ω0.E = SkewGluing.normalize L.E := by
    rw [hE1, SkewGluing.normalize_translate hEne]; rfl
  have hl0 : ω0.IsLegal := MarkedInner.isLegal_translate _ hωl
  have hW0 : ω0.W.Nonempty := hWn.image _
  have hwid : ω0.width = L.w := by
    rw [hω0, MarkedInner.width_translate]; exact hwL
  have := SkewGluing.not_isMixed_of_selfWindows M rfl hl0 hW0 hE0 hwid
  simpa [hω0] using this

end SkewRibbonRecognition
