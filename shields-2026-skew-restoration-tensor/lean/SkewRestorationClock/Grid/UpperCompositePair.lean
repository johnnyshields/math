/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/UpperCompositePair.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.UpperChartSource
import SkewRestorationClock.Windows.BordersWinOccGrid
import SkewRestorationClock.Windows.BordersWinClosing
import SkewRestorationClock.Strip.WordsPairsNew

/-!
# The induction hypothesis and the upper triangles for a mate that is a composite over the mark

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof) for a pair `(F, H)` where `F = ω ∘ A₁` is a proper legal chart source and the
mate `H = ω ∘ A₂` is a composite over the same mark with `LargeHeights`.

`hIH_of_composite`: the induction hypothesis `hIH` of the calibration holds: every component of an occurrence
of a prime of span above `p + w` is a translate of `ω ∘ D` (`exists_composite_occ`), a proper legal chart.

`windowsAgree_mark_of_composite`: the first and last windows of the mark agree with those of the composite.

`upper_of_composite_pair`: the upper triangles of the changes of the principal blocks of both readings of
the mate, from the structural data of the pair alone.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Cell

/-- **The induction hypothesis for a composite mate with `LargeHeights`.** -/
theorem hIH_of_composite {r p w : ℕ} {P₁ P₂ : Profile (r + 1)} {ω : MarkedInner} {A : Diagram}
    {v : ℤ × ℤ} (hω : ω.IsLegal) (hp : ω.period = p) (hww : ω.width = w) (hf : 2 ≤ p) (hwp : w < p)
    (hspE : span ω.E = p + w) (hA : IsConnectedSkew A)
    (hcells : P₂.cells = translate v (ω.compose A))
    (hLH : LargeHeights (ω.compose A) p w (Prof.span P₂)) :
    ∀ (A' B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A' B), p ≤ B - A' →
      ∀ (S : Setting p w (B - A') (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k) := by
  intro A' B h0 hl S k hk1 hk hbig
  obtain ⟨t, hst⟩ := exists_t_of_setting S hl hwp
  have hcsp : span (S.cellOf k) = B - A' := by
    rw [S.span_cellOf k hk, if_neg (by omega)]
  have ht2 : 2 ≤ t := by
    by_contra h
    have : t ≤ 1 := by omega
    have : t * p ≤ 1 * p := Nat.mul_le_mul_right p this
    omega
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  have hi : i < S.O₂.r := by omega
  obtain ⟨D, hD, hsD, u, hu⟩ := exists_composite_occ P₂ S.O₂ hω hp hf hA hcells
    (by rw [hww]; exact hLH) (t := t) (by omega) (by rw [hww]; exact hst) hi
  refine ⟨⟨D, ω⟩, ⟨hD, ?_, ?_, hω⟩, hp, hww, u, ?_⟩
  · have h : span D ≤ D.card := Finset.card_image_le
    change 2 ≤ D.card
    omega
  · have h : span ω.E ≤ ω.E.card := Finset.card_image_le
    change 2 ≤ ω.E.card
    omega
  · have : S.cellOf (i + 1) = (compProfile (S.O₂.flags.comp i hi)).cells := by
      simp only [Setting.cellOf, hi, dite_true]
    rw [this]
    exact hu

/-- **The first and last windows of the mark agree with those of the composite.** -/
theorem windowsAgree_mark_of_composite {p : ℕ} {ω : MarkedInner} {A H : Diagram} {v : ℤ × ℤ}
    (hω : ω.IsLegal) (hA : IsConnectedSkew A) (hp : ω.period = p)
    (hH : H = translate v (ω.compose A)) : WindowsAgree p ω.E H := by
  obtain ⟨⟨u, hu⟩, ⟨v', hv'⟩⟩ := windowsAgree_composite_inner (ω := ω) (p := p) hω hA hp hH
  exact ⟨⟨-u, eq_translate_symm hu⟩, ⟨-v', eq_translate_symm hv'⟩⟩

/-- A diagram with a height other than `1` is not a ribbon. -/
theorem not_isRibbon_of_height {A : Diagram} {k : ℕ} (hk : k < span A) (h : heightB A k ≠ 1) :
    ¬ IsRibbon A := fun hr => h (hr.2 k hk)

/-- **The upper triangles of the changes of the principal blocks of the mate, for a pair whose source and
mate are composites over one mark.**  The source outer `A₁` is not a ribbon, `w + 2 ≤ p`, and the mate has a
positive component of span at least `p`. -/
theorem upper_of_composite_pair {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)} {ω : MarkedInner}
    {A₁ A₂ : Diagram} {v₁ v₂ : ℤ × ℤ} (hS : P₁.schur = P₂.schur) (hω : ω.IsLegal)
    (hp : ω.period = p) (hww : ω.width = w) (hw2 : w + 2 ≤ p) (hA₁ : IsConnectedSkew A₁)
    (hA₂ : IsConnectedSkew A₂) (hc₁ : 2 ≤ A₁.card) (hspD : span A₁ = M) (hD : ¬ IsRibbon A₁)
    (hcells₁ : P₁.cells = translate v₁ (ω.compose A₁))
    (hcells₂ : P₂.cells = translate v₂ (ω.compose A₂))
    (hLH : LargeHeights (ω.compose A₂) p w (Prof.span P₂))
    (hlarge : ∃ A B, IsPosComp (profRows P₂, profCols P₂) A B ∧ p ≤ B - A) :
    (∀ i < M - 1, ∀ x y : Fin (p - w - 2 + 1), x ≤ y →
      (blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
          ((w + 1) + (i + 1) * p) ((w + 1) + (i + 1) * p) (p - w - 2 + 1) -
        blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
          ((w + 1) + i * p) ((w + 1) + i * p) (p - w - 2 + 1)) x y = 0) ∧
    (∀ i < M - 1, ∀ x y : Fin (p - w - 2 + 1), x ≤ y →
      (blk (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
          ((w + 1) + (i + 1) * p) ((w + 1) + (i + 1) * p) (p - w - 2 + 1) -
        blk (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
          ((w + 1) + i * p) ((w + 1) + i * p) (p - w - 2 + 1)) x y = 0) := by
  have hspE : span ω.E = p + w := by
    have h : (span ω.E : ℤ) = ω.period + ω.width := hω.1.span_eq
    rw [hp, hww] at h
    exact_mod_cast h
  have hE2 : 2 ≤ ω.E.card := by
    have h : span ω.E ≤ ω.E.card := Finset.card_image_le
    omega
  have hχ : (Chart.mk A₁ ω).IsProperLegal := ⟨hA₁, hc₁, hE2, hω⟩
  have hch : (Chart.mk A₁ ω).IsChartOf P₁.cells := ⟨v₁, hcells₁⟩
  exact upper_chart_source (χ := Chart.mk A₁ ω) hS hχ hch hp hww hspD hw2 hD hlarge
    (hIH_of_composite hω hp hww (by omega) (by omega) hspE hA₂ hcells₂ hLH) hω hp hspE
    (windowsAgree_mark_of_composite hω hA₂ hp hcells₂)

end SkewRestorationClock.Grid
