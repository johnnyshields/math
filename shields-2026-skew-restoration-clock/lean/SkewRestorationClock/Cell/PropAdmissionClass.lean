/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.PropAdmissionInd

/-!
# `PropAdmission` from the classification of the Schur mates of the inner at span `p + w`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`: "The two windows determine a diagram of span \(p+w<2p\) ... This gives the asserted
\(K\)") and «Admitting a mark on a single copy» (`sec:cell`: "The diagram \(K\) of `lem:windows`
has span \(S=p+w\) and \(s_K=s_E\)").

The text gives \(s_K=s_E\) and no identification of \(K\) with \(E\) or its half-turn.  The windows
of the mate are those of \(K\) (`compWindows_of_chart`), so `MateMarkChoice` for a mate with only
cell components reduces to a statement on diagrams of span \(p+w\) alone:

* `ClassifyAtSpan N`: a connected skew diagram with the Schur function of the inner of a proper
  legal chart of pitch \(p\), width \(w>0\), \(p+w=N\), is a translate of the inner or of the
  half-turned inner.  No induction hypothesis enters.
* `CellSchurE`: the Schur function of a large component of the mate is that of the inner (the
  sentence \(s_K=s_E\)); proved in `Cell/CellSchurOfChart`.
* `windowsAgree_of_classify`: the windows of \(K\) are those of the inner or of the half-turned
  inner.
* `propAdmission_at_span`: `PropAdmission` at one chart, from `ClassifyAtSpan (p + w)` and the
  Schur function of the large components.  `propAdmission_of_class` and
  `propAdmissionInd_of_class` assume the classification at every span, and
  `nonribbonPrivate_of_class` is the consequence for `thm:pitch`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

/-- **The classification of the Schur mates of the inner at span `N = p + w`.** -/
def ClassifyAtSpan (N : ℕ) : Prop :=
  ∀ (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → p + χ.ω.width = N → 0 < χ.ω.width →
    ∀ K : Diagram, IsConnectedSkew K → cellSchur K = cellSchur χ.ω.E →
      (∃ u, K = translate u χ.ω.E) ∨ (∃ u, K = translate u χ.ω.rotate.E)

/-- **`s_K = s_E`** (`sec:cell`): a large component of a Schur mate of a chart source with only cell
components has the Schur function of the inner of the chart. -/
def CellSchurE : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → ¬ IsRibbon χ.D →
    0 < χ.ω.width → ∀ (m : ℕ) (P₁ P₂ : Profile (m + 1)) (u : ℤ × ℤ),
      F = translate u P₁.cells → P₂.schur = P₁.schur →
      (∀ (A B : ℕ) (_ : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
        B - A = p + χ.ω.width) →
      ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
        cellSchur (compProfile h0).cells = cellSchur χ.ω.E

/-- **The windows of `K` are those of the inner or of the half-turned inner**, from the
classification at span `p + w`. -/
theorem windowsAgree_of_classify {χ : Chart} {p : ℕ} (hχp : IsProperLegalOfPitch χ p)
    (hpos : 0 < χ.ω.width) (hC : ClassifyAtSpan (p + χ.ω.width)) {K : Diagram}
    (hK : IsConnectedSkew K) (hS : cellSchur K = cellSchur χ.ω.E) :
    WindowsAgree p χ.ω.E K ∨ WindowsAgree p χ.ω.rotate.E K := by
  have hE : χ.ω.E.Nonempty := hχp.1.2.2.2.1.1.2.1
  have hEr : χ.ω.rotate.E.Nonempty := hχp.1.rotate.2.2.2.1.1.2.1
  rcases hC χ p hχp rfl hpos K hK hS with ⟨u, hu⟩ | ⟨u, hu⟩
  · left
    rw [hu]
    exact (Grid.windowsAgree_translate_self hE u p).symm
  · right
    rw [hu]
    exact (Grid.windowsAgree_translate_self hEr u p).symm

/-- **`PropAdmission` at one chart from the classification at span `p + w`.** -/
theorem propAdmission_at_span {F : Diagram} {χ : Chart} {p : ℕ} (hχp : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) (hpos : 0 < χ.ω.width) {m : ℕ} {P₁ P₂ : Profile (m + 1)} {u : ℤ × ℤ}
    (hFu : F = translate u P₁.cells) (hS : P₂.schur = P₁.schur)
    (hlarge : ∀ (A B : ℕ) (_ : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      B - A = p + χ.ω.width)
    (hC : ClassifyAtSpan (p + χ.ω.width))
    (hK : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      cellSchur (compProfile h0).cells = cellSchur χ.ω.E)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hl : p ≤ B - A)
    (S : Setting p χ.ω.width (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ) (hk1 : 1 ≤ k)
    (hk2 : k ≤ S.O₂.r) : AdmitsLegalMark p χ.ω.width (S.cellOf k) := by
  obtain ⟨hχ, hper⟩ := hχp
  have hS' : P₁.schur = P₂.schur := hS.symm
  have hch : χ.IsChartOf P₁.cells := isChartOf_cells hF P₁ u hFu
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  have hsB : B - A = p + χ.ω.width := hlarge A B h0 hl
  have hWA := compWindows_of_chart hS' hχ hch hper rfl hM2 hp2 hwp rfl hspF h0 hl hsB
  have hE : WindowsAgree p χ.ω.E P₂.cells ∨ WindowsAgree p χ.ω.rotate.E P₂.cells := by
    rcases windowsAgree_of_classify ⟨hχ, hper⟩ hpos hC (isConnectedSkew_compProfile h0)
      (hK A B h0 hl) with h | h
    · exact Or.inl (h.trans hWA)
    · exact Or.inr (h.trans hWA)
  exact propAdmission_at ⟨hχ, hper⟩ hF hpos hFu hS hlarge
    (wordsEither_of_windows ⟨hχ, hper⟩ hF hFu hS hE) h0 hl S k hk1 hk2

/-- **`PropAdmission` from the classification at every span and `s_K = s_E`.** -/
theorem propAdmission_of_class (hC : ∀ N, ClassifyAtSpan N) (hK : CellSchurE) :
    Grid.PropAdmission := by
  intro F χ p hχp hF hD hpos m P₁ P₂ u hFu hS hlarge A B h0 hl S k hk1 hk2
  exact propAdmission_at_span hχp hF hpos hFu hS hlarge (hC _)
    (fun A B h0 hl => hK F χ p hχp hF hD hpos m P₁ P₂ u hFu hS hlarge A B h0 hl) h0 hl S k hk1 hk2

/-- `PropAdmissionInd` from the classification: no induction hypothesis is used. -/
theorem propAdmissionInd_of_class (hC : ∀ N, ClassifyAtSpan N) (hK : CellSchurE) :
    PropAdmissionInd :=
  fun _ _ F χ p hχp hF _ hD hpos m P₁ P₂ u hFu hS hlarge A B h0 hl S k hk1 hk2 =>
    propAdmission_of_class hC hK F χ p hχp hF hD hpos m P₁ P₂ u hFu hS hlarge A B h0 hl S k hk1 hk2

/-- **`NonribbonPrivate` from the classification at every span and `s_K = s_E`.** -/
theorem nonribbonPrivate_of_class (hC : ∀ N, ClassifyAtSpan N) (hK : CellSchurE) :
    Ribbon.NonribbonPrivate :=
  nonribbonPrivate_of_propAdmissionInd (propAdmissionInd_of_class hC hK)

end SkewRestorationClock.Cell
