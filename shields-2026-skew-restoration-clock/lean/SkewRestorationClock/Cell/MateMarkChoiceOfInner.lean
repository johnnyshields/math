/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.PropAdmissionInd

/-!
# The fixed-mark choice from a chart of the mate with the inner of the source

Formalizes `shields-2026-skew-restoration-clock.tex`, «Reconstruction at a given pitch» (`thm:pitch`) and
«The fixed mark and the two-slot criterion» (`lem:fixed-mark`): "The assertion for induction is that
`K` is a translate of `E` or `E^*`."

`windowsChoice_of_chart_inner`: if the mate `H` has a proper legal chart `χ'` of pitch `p` whose inner is a
translate of `E` or of `E^*`, the windows of `H` are those of `E` or of `E^*`: the windows of `H` are those
of the inner of its chart (`windowsAgree_composite_inner`), and a translate has the windows of the diagram.
`mateMarkChoice_of_innerChoice` and `mateMarkChoiceInd_of_innerChoiceInd` are the statements `MateMarkChoice`,
`MateMarkChoiceInd` from `InnerChoice`, `InnerChoiceInd`: every connected Schur mate has a chart at the pitch
with the inner of the source, up to translation and half-turn.  `thm:pitch` gives the chart of the mate; the
identification of its inner is the assertion for induction of `sec:fiber`, not part of `PitchConclusion`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

theorem windowsChoice_of_chart_inner {χ χ' : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hχ' : IsProperLegalOfPitch χ' p) {H : Diagram} (hH : χ'.IsChartOf H)
    (hin : (∃ u, χ'.ω.E = translate u χ.ω.E) ∨ (∃ u, χ'.ω.E = translate u χ.ω.rotate.E)) :
    WindowsAgree p χ.ω.E H ∨ WindowsAgree p χ.ω.rotate.E H := by
  obtain ⟨t, ht⟩ := hH
  have hωp' : χ'.ω.period = (p : ℤ) := hχ'.2
  have h1 : WindowsAgree p H χ'.ω.E :=
    windowsAgree_composite_inner (p := p) hχ'.1.2.2.2 hχ'.1.1 hωp' ht
  have hE : χ.ω.E.Nonempty := hχ.1.2.2.2.1.1.2.1
  have hEr : χ.ω.rotate.E.Nonempty := hχ.1.rotate.2.2.2.1.1.2.1
  rcases hin with ⟨u, hu⟩ | ⟨u, hu⟩
  · left
    have h2 : WindowsAgree p χ'.ω.E χ.ω.E := by
      rw [hu]; exact Grid.windowsAgree_translate_self hE u p
    exact (h1.trans h2).symm
  · right
    have h2 : WindowsAgree p χ'.ω.E χ.ω.rotate.E := by
      rw [hu]; exact Grid.windowsAgree_translate_self hEr u p
    exact (h1.trans h2).symm

/-- **Every connected Schur mate has a chart at the pitch whose inner is that of the source or its
half-turn** (`thm:pitch` with the assertion for induction of `sec:fiber`). -/
def InnerChoice : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
      ∃ χ' : Chart, IsProperLegalOfPitch χ' p ∧ χ'.IsChartOf H ∧
        ((∃ u, χ'.ω.E = translate u χ.ω.E) ∨ (∃ u, χ'.ω.E = translate u χ.ω.rotate.E))

/-- `InnerChoice` with the induction hypothesis of `thm:pitch` below the area of the source. -/
def InnerChoiceInd : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
      ∃ χ' : Chart, IsProperLegalOfPitch χ' p ∧ χ'.IsChartOf H ∧
        ((∃ u, χ'.ω.E = translate u χ.ω.E) ∨ (∃ u, χ'.ω.E = translate u χ.ω.rotate.E))

theorem mateMarkChoice_of_innerChoice (h : InnerChoice) : MateMarkChoice := by
  intro F χ p hχ hF hD H hH hS
  obtain ⟨χ', hχ', hch', hin⟩ := h F χ p hχ hF hD H hH hS
  exact windowsChoice_of_chart_inner hχ hχ' hch' hin

theorem mateMarkChoiceInd_of_innerChoiceInd (h : InnerChoiceInd) : MateMarkChoiceInd := by
  intro n ih F χ p hχ hF hn hD H hH hS
  obtain ⟨χ', hχ', hch', hin⟩ := h n ih F χ p hχ hF hn hD H hH hS
  exact windowsChoice_of_chart_inner hχ hχ' hch' hin

/-- **`PropAdmissionInd` from `InnerChoiceInd`.** -/
theorem propAdmissionInd_of_innerChoiceInd (h : InnerChoiceInd) : PropAdmissionInd :=
  propAdmissionInd_of_markChoiceInd (mateMarkChoiceInd_of_innerChoiceInd h)

end SkewRestorationClock.Cell
