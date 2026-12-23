-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PaperParentWindow.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PaperParentWindow.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PaperParentWindow.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.ResidueCore
import SkewRibbonPeriod.Aligned.LiftSection.QuotientLists
import SkewGluing.Lines.FirstWindow

/-!
# The first window of a composite is that of its inner

Formalizes `shields-2026-skew-ribbon-period.tex`, `app:aligned` (`lem:conormal-caps`): "the first
and last `p` windows of `F` are the actual windows of `E`", on the beta lists below the period.

For a legal mark `ω` of period `p` and a connected outer `D`, the entries of the upper list of
`E = ω.E` strictly between `0` and `q < p` lie in the upper list of `ω ∘ D`, and the entries of
the lower list of `ω ∘ D` below `q` lie in the lower list of `E`
(`IsLegal.wordA_compose_first`, `IsLegal.wordB_compose_first`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- **The first window of a composite.** -/
theorem paper_parent_window {ω : MarkedInner} (hω : ω.IsLegal) {D : Diagram}
    (hD : IsConnectedSkew D) (t : ℤ × ℤ) {q : ℤ} (hq : q < ω.period) :
    (∀ x ∈ betaX ω.E, 0 < x → x < q → x ∈ betaX (translate t (ω.compose D))) ∧
      (∀ y ∈ betaY (translate t (ω.compose D)), y < q → y ∈ betaY ω.E) := by
  have hEc : IsConnectedSkew ω.E := hω.1.1
  have hc : IsConnectedSkew (ω.compose D) := hω.isConnectedSkew_compose hD
  have hspan := MarkedInner.span_compose hD hω
  have hD1 : (1 : ℤ) ≤ span D := by exact_mod_cast span_pos hD
  have hw : (0 : ℤ) ≤ ω.width := by positivity
  have hspE := hω.1.span_eq
  have hper : 0 < ω.period := hω.period_pos
  have hF : ω.period ≤ (span (ω.compose D) : ℤ) := by nlinarith
  constructor
  · intro x hx h0 hlt
    rw [mem_betaX_translate hc, betaX_iff_word hc]
    rw [betaX_iff_word hEc] at hx
    right
    refine ⟨by omega, by omega, ?_⟩
    rcases hx with rfl | ⟨-, -, h3⟩
    · omega
    · rw [hω.wordB_compose_first hD (by omega) (by omega)]; exact h3
  · intro y hy hlt
    rw [mem_betaY_translate hc, betaY_iff_word hc] at hy
    rw [betaY_iff_word hEc]
    rcases hy with rfl | ⟨h1, -, h3⟩
    · exact Or.inl rfl
    · right
      refine ⟨h1, by omega, ?_⟩
      rw [← hω.wordA_compose_first hD h1 (by omega)]; exact h3

end SkewRibbonPeriod
