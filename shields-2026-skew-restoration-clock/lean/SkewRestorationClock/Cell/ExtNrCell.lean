/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.ChartMark
import SkewRestorationClock.Cell.RotNrEither

/-!
# `lem:extension` when every large component is a cell component

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:extension`) and «Admitting a mark on a single copy» (`prop:admission`): "With only cell components
use the horizontal edges at width zero and `prop:admission` at positive width."

`exists_mark_of_admits`: a legal mark `ω` of pitch `p` and width `w` whose inner is a translate of `K`,
where `K` has span `p + w` and the windows of the mate, is a legal mark `ωK` of period `p` on a diagram of
span `p + w` whose windows agree with those of the mate (the `exists_mark_of_noncell` conclusion).

`lem_extension_chart_source_cell`: `lem:extension` for a chart source and any Schur mate, with the legal
mark on `K` given by `prop:admission` (`AdmitsLegalMark p w K.cells`).  Inputs: the induction hypothesis
`hIH` and the conclusion of `prop:admission`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Domino

theorem windowsAgree_translate_left {Y H : Diagram} (hY : Y.Nonempty) (v : ℤ × ℤ) {p : ℕ}
    (h : WindowsAgree p Y H) : WindowsAgree p (translate v Y) H := by
  obtain ⟨⟨u, hu⟩, ⟨u', hu'⟩⟩ := h
  refine ⟨⟨v + u, ?_⟩, ⟨v + u', ?_⟩⟩
  · rw [firstWindow_translate hY, hu, SkewGluing.translate_translate]
  · rw [lastWindowP_translate hY, hu', SkewGluing.translate_translate]

/-- **A legal mark on a translate of `K` is a legal mark on a diagram with the windows of the mate.** -/
theorem exists_mark_of_admits {kK p w : ℕ} {n : ℕ} (K : Profile kK) (P₂ : Profile n)
    (hsK : Prof.span K = p + w) (hWA : WindowsAgree p K.cells P₂.cells)
    (hAdm : Cell.AdmitsLegalMark p w K.cells) :
    ∃ ωK : MarkedInner, ωK.IsLegal ∧ ωK.period = p ∧ span ωK.E = p + w ∧
      WindowsAgree p ωK.E P₂.cells := by
  obtain ⟨ω, hω, hp, -, u, hE⟩ := hAdm
  refine ⟨ω, hω, hp, ?_, ?_⟩
  · rw [hE, SkewGluing.span_translate, Prof.span_cells (P := K)]; exact hsK
  · rw [hE]
    exact windowsAgree_translate_left (Profile.isConnectedSkew_cells K).2.1 u hWA

/-- **`lem:extension` for a chart source and any Schur mate, the mark on `K` from `prop:admission`.** -/
theorem lem_extension_chart_source_cell {r kK p w M : ℕ} {P₁ P₂ : Profile (r + 1)}
    (K : Profile kK) (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal)
    (hch : χ.IsChartOf P₁.cells) (hper : χ.period = p) (hwid : χ.ω.width = w)
    (hspD : span χ.D = M)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    (hsK : Prof.span K = p + w) (hWA : WindowsAgree p K.cells P₂.cells)
    (hAdm : Cell.AdmitsLegalMark p w K.cells) :
    ∃ (ωK : MarkedInner) (r' : ℕ) (a : ℕ → ℕ) (Dk : ℕ → Diagram), ωK.IsLegal ∧ ωK.period = p ∧
      TrialLayout r' M a Dk ∧
      ExtendsThrough p w (LargeComp P₂ p w) (ratioP P₂ (ωK.compose (trialOuter r' M a Dk))) ∧
      ExtendsThrough p w (LargeComp P₂.rotate p w)
        (ratioM P₂ (ωK.compose (trialOuter r' M a Dk))) := by
  obtain ⟨ωK, hωK, hperK, hKspan, hKwin⟩ := exists_mark_of_admits K P₂ hsK hWA hAdm
  obtain ⟨r', a, Dk, hlay, h1, h2⟩ :=
    lem_extension_chart_source hS hχ hch hper hwid hspD hIH hωK hperK hKspan hKwin
  exact ⟨ωK, r', a, Dk, hωK, hperK, hlay, h1, h2⟩

end SkewRestorationClock.Grid
