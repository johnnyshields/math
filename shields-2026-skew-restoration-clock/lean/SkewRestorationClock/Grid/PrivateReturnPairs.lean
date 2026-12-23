/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.UpperPairs
import SkewRestorationClock.Grid.PrivateReturnChartSource

/-!
# `lem:private-return` at the held pairs with `w + 2 ≤ p`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`) for a pair whose source and mate are composites over one mark:
`privateReturnFinal_of_composite_pair` is `privateReturnFinal_chart_source` with `hIH` from
`hIH_of_composite` and the mark window from `windowsAgree_mark_of_composite`.  Its instances are `p3`
(`p = 3`, `w = 1`, `M = 7`), `m6` (`p = 4`, `w = 1`, `M = 6`), `n6` (`p = 4`, `w = 2`, `M = 6`) and `q4`
(`p = 4`, `w = 2`, `M = 4`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Cell PowerSeries

/-- **`PrivateReturnFinal` over the large components of the mate, for a pair whose source and mate are
composites over one mark.** -/
theorem privateReturnFinal_of_composite_pair {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)}
    {ω : MarkedInner} {A₁ A₂ : Diagram} {v₁ v₂ : ℤ × ℤ} (hS : P₁.schur = P₂.schur)
    (hω : ω.IsLegal) (hp : ω.period = p) (hww : ω.width = w) (hw2 : w + 2 ≤ p)
    (hA₁ : IsConnectedSkew A₁) (hA₂ : IsConnectedSkew A₂) (hc₁ : 2 ≤ A₁.card) (hspD : span A₁ = M)
    (hD : ¬ IsRibbon A₁) (hcells₁ : P₁.cells = translate v₁ (ω.compose A₁))
    (hcells₂ : P₂.cells = translate v₂ (ω.compose A₂))
    (hLH : LargeHeights (ω.compose A₂) p w (Prof.span P₂))
    (hlarge : ∃ A B, IsPosComp (profRows P₂, profCols P₂) A B ∧ p ≤ B - A) :
    ∃ (t : ℕ) (LT : Matrix (Fin (Prof.span P₂ + 1)) (Fin (Prof.span P₂ + 1)) LambdaField)
      (R R' : LambdaField⟦X⟧), 1 ≤ t ∧ (∀ a l, LargeComp P₂ p w a l → l ≤ t) ∧
      GriddedBelow p (t * p + 1) R ∧ GriddedBelow p (t * p + 1) R' ∧
      PrivateReturnFinal P₂ ω.E LT R R' p w M (LargeComp P₂ p w) := by
  have hspE : span ω.E = p + w := by
    have h : (span ω.E : ℤ) = ω.period + ω.width := hω.1.span_eq
    rw [hp, hww] at h
    exact_mod_cast h
  have hE2 : 2 ≤ ω.E.card := by
    have h : span ω.E ≤ ω.E.card := Finset.card_image_le
    omega
  exact privateReturnFinal_chart_source (χ := Chart.mk A₁ ω) hS ⟨hA₁, hc₁, hE2, hω⟩ ⟨v₁, hcells₁⟩ hp hww
    hspD hlarge (hIH_of_composite hω hp hww (by omega) (by omega) hspE hA₂ hcells₂ hLH) hω hp hspE
    (windowsAgree_mark_of_composite hω hA₂ hp hcells₂) hw2 hD

/-- The conclusion of `lem:private-return` for the mate `P` over the large components, for some trial board and
gauge ratios gridded through `t p`. -/
def PrivateReturnAt {n : ℕ} (P : Profile n) (K : Diagram) (p w M : ℕ) : Prop :=
  ∃ (t : ℕ) (LT : Matrix (Fin (Prof.span P + 1)) (Fin (Prof.span P + 1)) LambdaField)
    (R R' : LambdaField⟦X⟧), 1 ≤ t ∧ (∀ a l, LargeComp P p w a l → l ≤ t) ∧
    GriddedBelow p (t * p + 1) R ∧ GriddedBelow p (t * p + 1) R' ∧
    PrivateReturnFinal P K LT R R' p w M (LargeComp P p w)

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

theorem p3_privateReturnAt : PrivateReturnAt p3Mate markP3W1.E 3 1 7 := by
  obtain ⟨v₁, hv₁⟩ := p3Src_hv
  obtain ⟨v₂, hv₂⟩ := p3Mate_hv
  obtain ⟨-, -, hc₁, hc₂, -⟩ := outers_connected
  exact privateReturnFinal_of_composite_pair (r := 17) (P₁ := p3Src) (P₂ := p3Mate) (ω := markP3W1)
    (A₁ := srcP3) (A₂ := matP3A) p3Schur markP3W1_legal markP3W1_period markP3W1_width (by norm_num)
    hc₁ hc₂ (by decide +kernel) (by decide +kernel) (not_isRibbon_of_exists (by decide +kernel))
    (eq_translate_symm hv₁) (eq_translate_symm hv₂)
    (by rw [p3Mate_span]; exact p3w1_matA_largeHeights) ⟨12, 16, p3Mate_comp, by norm_num⟩

theorem m6_privateReturnAt : PrivateReturnAt m6Mate markP4W1.E 4 1 6 := by
  obtain ⟨v₁, hv₁⟩ := m6Src_hv
  obtain ⟨v₂, hv₂⟩ := m6Mate_hv
  obtain ⟨hc₁, hc₂, -⟩ := m6_outers
  exact privateReturnFinal_of_composite_pair (r := 15) (P₁ := m6Src) (P₂ := m6Mate) (ω := markP4W1)
    (A₁ := m6SrcOuter) (A₂ := m6MateOuter) m6Schur markP4W1_legal markP4W1_period markP4W1_width
    (by norm_num) hc₁ hc₂ (by decide +kernel) (by decide +kernel)
    (not_isRibbon_of_exists (by decide +kernel))
    (eq_translate_symm hv₁) (eq_translate_symm hv₂)
    (by rw [m6Mate_span]; exact m6_largeHeights_mate) ⟨4, 9, m6Mate_comp1, by norm_num⟩

theorem n6_privateReturnAt : PrivateReturnAt n6Mate markP4W2.E 4 2 6 := by
  obtain ⟨v₁, hv₁⟩ := n6Src_hv
  obtain ⟨v₂, hv₂⟩ := n6Mate_hv
  obtain ⟨hc₁, hc₂, -⟩ := m6_outers
  exact privateReturnFinal_of_composite_pair (r := 15) (P₁ := n6Src) (P₂ := n6Mate) (ω := markP4W2)
    (A₁ := m6SrcOuter) (A₂ := m6MateOuter) n6Schur markP4W2_legal markP4W2_period markP4W2_width
    (by norm_num) hc₁ hc₂ (by decide +kernel) (by decide +kernel)
    (not_isRibbon_of_exists (by decide +kernel))
    (eq_translate_symm hv₁) (eq_translate_symm hv₂)
    (by rw [n6Mate_span]; exact n6_largeHeights_mate) ⟨4, 10, n6Mate_comp1, by norm_num⟩

theorem q4_privateReturnAt : PrivateReturnAt q4Mate markP4W2.E 4 2 4 := by
  obtain ⟨v₁, hv₁⟩ := q4Src_hv
  obtain ⟨v₂, hv₂⟩ := q4Mate_hv
  obtain ⟨hc₁, hc₂, -⟩ := outers_connected
  exact privateReturnFinal_of_composite_pair (r := 10) (P₁ := q4Src) (P₂ := q4Mate) (ω := markP4W2)
    (A₁ := srcP4) (A₂ := matP4) q4Schur markP4W2_legal markP4W2_period markP4W2_width
    (by norm_num) hc₁ hc₂ (by decide +kernel) (by decide +kernel)
    (not_isRibbon_of_exists (by decide +kernel))
    (eq_translate_symm hv₁) (eq_translate_symm hv₂)
    (by rw [q4Mate_span]; exact p4w2_mat_largeHeights) ⟨4, 10, q4Mate_comp, by norm_num⟩

end SkewRestorationClock.Grid
