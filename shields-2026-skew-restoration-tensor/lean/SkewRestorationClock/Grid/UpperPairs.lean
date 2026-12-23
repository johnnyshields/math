/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/UpperPairs.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.UpperCompositePair
import SkewRestorationClock.Strip.WordsPrivM6Layout
import SkewRestorationClock.Strip.WordsEndSelPairs
import SkewRestorationClock.Strip.WordsPairP4W2Setting
import SkewRestorationClock.Strip.WordsPairP3Setting

/-!
# The upper triangles of `lem:private-return` at the held pairs with `w + 2 ≤ p`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof) at the pairs whose source and mate are composites over one mark with
`w + 2 ≤ p`: `p3` (`p = 3`, `w = 1`, `M = 7`), `m6` (`p = 4`, `w = 1`, `M = 6`), `n6` (`p = 4`, `w = 2`,
`M = 6`) and `q4` (`p = 4`, `w = 2`, `M = 4`).  The pairs `N = 20`, `t = 2` and `b20` have `p = 3`, `w = 2`,
so `w + 2 ≤ p` fails and the upper triangles are not part of their conclusion.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Cell

/-- The upper triangles of the changes of the principal blocks of the proper board of `P` and of its turn
between consecutive private windows of pitch `p`, width `w`, with `M` windows. -/
def UpperTriangles {n : ℕ} (P : Profile n) (p w M : ℕ) : Prop :=
  (∀ i < M - 1, ∀ x y : Fin (p - w - 2 + 1), x ≤ y →
    (blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
        ((w + 1) + (i + 1) * p) ((w + 1) + (i + 1) * p) (p - w - 2 + 1) -
      blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
        ((w + 1) + i * p) ((w + 1) + i * p) (p - w - 2 + 1)) x y = 0) ∧
  (∀ i < M - 1, ∀ x y : Fin (p - w - 2 + 1), x ≤ y →
    (blk (projOp (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries)
        ((w + 1) + (i + 1) * p) ((w + 1) + (i + 1) * p) (p - w - 2 + 1) -
      blk (projOp (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries)
        ((w + 1) + i * p) ((w + 1) + i * p) (p - w - 2 + 1)) x y = 0)

theorem not_isRibbon_of_exists {A : Diagram} (h : ∃ k < span A, heightB A k ≠ 1) : ¬ IsRibbon A := by
  obtain ⟨k, hk, hne⟩ := h
  exact not_isRibbon_of_height hk hne

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

theorem p3_upper : UpperTriangles p3Mate 3 1 7 := by
  obtain ⟨v₁, hv₁⟩ := p3Src_hv
  obtain ⟨v₂, hv₂⟩ := p3Mate_hv
  obtain ⟨-, -, hc₁, hc₂, -⟩ := outers_connected
  exact upper_of_composite_pair (r := 17) (P₁ := p3Src) (P₂ := p3Mate) (ω := markP3W1)
    (A₁ := srcP3) (A₂ := matP3A) p3Schur markP3W1_legal markP3W1_period markP3W1_width (by norm_num)
    hc₁ hc₂ (by decide +kernel) (by decide +kernel) (not_isRibbon_of_exists (by decide +kernel))
    (eq_translate_symm hv₁) (eq_translate_symm hv₂)
    (by rw [p3Mate_span]; exact p3w1_matA_largeHeights) ⟨12, 16, p3Mate_comp, by norm_num⟩

theorem m6_upper : UpperTriangles m6Mate 4 1 6 := by
  obtain ⟨v₁, hv₁⟩ := m6Src_hv
  obtain ⟨v₂, hv₂⟩ := m6Mate_hv
  obtain ⟨hc₁, hc₂, -⟩ := m6_outers
  exact upper_of_composite_pair (r := 15) (P₁ := m6Src) (P₂ := m6Mate) (ω := markP4W1)
    (A₁ := m6SrcOuter) (A₂ := m6MateOuter) m6Schur markP4W1_legal markP4W1_period markP4W1_width
    (by norm_num) hc₁ hc₂ (by decide +kernel) (by decide +kernel)
    (not_isRibbon_of_exists (by decide +kernel))
    (eq_translate_symm hv₁) (eq_translate_symm hv₂)
    (by rw [m6Mate_span]; exact m6_largeHeights_mate) ⟨4, 9, m6Mate_comp1, by norm_num⟩

theorem n6_upper : UpperTriangles n6Mate 4 2 6 := by
  obtain ⟨v₁, hv₁⟩ := n6Src_hv
  obtain ⟨v₂, hv₂⟩ := n6Mate_hv
  obtain ⟨hc₁, hc₂, -⟩ := m6_outers
  exact upper_of_composite_pair (r := 15) (P₁ := n6Src) (P₂ := n6Mate) (ω := markP4W2)
    (A₁ := m6SrcOuter) (A₂ := m6MateOuter) n6Schur markP4W2_legal markP4W2_period markP4W2_width
    (by norm_num) hc₁ hc₂ (by decide +kernel) (by decide +kernel)
    (not_isRibbon_of_exists (by decide +kernel))
    (eq_translate_symm hv₁) (eq_translate_symm hv₂)
    (by rw [n6Mate_span]; exact n6_largeHeights_mate) ⟨4, 10, n6Mate_comp1, by norm_num⟩

theorem q4_upper : UpperTriangles q4Mate 4 2 4 := by
  obtain ⟨v₁, hv₁⟩ := q4Src_hv
  obtain ⟨v₂, hv₂⟩ := q4Mate_hv
  obtain ⟨hc₁, hc₂, -⟩ := outers_connected
  exact upper_of_composite_pair (r := 10) (P₁ := q4Src) (P₂ := q4Mate) (ω := markP4W2)
    (A₁ := srcP4) (A₂ := matP4) q4Schur markP4W2_legal markP4W2_period markP4W2_width
    (by norm_num) hc₁ hc₂ (by decide +kernel) (by decide +kernel)
    (not_isRibbon_of_exists (by decide +kernel))
    (eq_translate_symm hv₁) (eq_translate_symm hv₂)
    (by rw [q4Mate_span]; exact p4w2_mat_largeHeights) ⟨4, 10, q4Mate_comp, by norm_num⟩

end SkewRestorationClock.Grid
