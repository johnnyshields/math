/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsExtension.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Strip.WordsStripIndep
import SkewRestorationClock.Grid.StripCut

/-!
# `lem:extension` from the independence of the coarse letters

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:extension`).

`lem_extension_of_independent` is `Grid.lem_extension_of_whole_child` with the phases, the
nonvanishing `σ_s ≠ 0`, the coarse letters and the injectivity of `φ` replaced by the single
hypothesis `CoarseIndependent ω R p` (the paper's `a_0 b_0 ≠ 0` and independence of the `c_j` on the
row strip).  The remaining hypotheses are the layout of the interval: the row outer `R` of span
`N > M`, the interval `[a, a + l]` inside the outer with `a > 0` (a component opens at a position
`≥ 1`), the end height `heightB A (a + l) = 1` (the whole child closes), the profile `P` of the
child with the flags of `A` on the interval, the trial input `lc` with constant coefficient `1`,
and the ratio gridded below `a p`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Grid
  PowerSeries

theorem lem_extension_of_independent {ω : MarkedInner} {p : ℕ} (hω : ω.IsLegal)
    (hper : ω.period = p) (hf : 2 ≤ p) {A R : Diagram} (hA : IsConnectedSkew A)
    (hR : IsConnectedSkew R) {M N a l : ℕ} (hspA : span A = M) (hspR : span R = N) (hMN : M < N)
    (ha : 0 < a) (hal : a + l < M) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (h : CoarseIndependent ω R p) {lc : LambdaField⟦X⟧} (hlc : constantCoeff lc = 1)
    (hh : heightB A (a + l) = 1) {n : ℕ} (P : Profile n) (hspan : Prof.span P = l)
    (hY : ∀ j ≤ l, wordY P.cells j = 1 ↔ wordY A (a + j) = 1)
    (hX : ∀ j ≤ l, wordX P.cells j = 1 ↔ wordX A (a + j) = 1)
    (hbelow : GriddedBelow p (a * p) (diagU (ω.compose A) *
      (diagU (ω.compose R) * gridExpand p lc)⁻¹)) :
    GriddedBelow p ((a + l) * p + ω.width + 1) (diagU (ω.compose A) *
      (diagU (ω.compose R) * gridExpand p lc)⁻¹) := by
  obtain ⟨s, t, φ, hph, hσ, hφ, hHc⟩ := h
  exact Grid.lem_extension_of_whole_child hω hper hf hph hA hR hspA hspR hMN ha hal hRrow hφ hσ
    (fun i => by rw [← hHc i]; rfl) hlc hh P hspan hY hX hbelow

end SkewRestorationClock.Strip
