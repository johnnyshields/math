/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsPairCoframe.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Strip.WordsPairsNew
import SkewRestorationClock.Probes.CoframeGapped

/-!
# The coframe input at the marks of the new pairs

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`lem:strip`).

`markP4W1` and `markP3W1` have width `1` and case `b`, so the port label of both reads is `Y` and
the signal of the row strip is the signal `U` of the composite.  Over the row `(7)` (`markP4W1`,
composite of span `29`) the two words agree away from the positions `≡ 3` (forward) and `≡ 2`
(turned) modulo `4`; over the row `(8)` (`markP3W1`, span `25`) they agree at every position.  So
`U` is a gapped inverse below the span (`diagU_coeff_gapU`), and `CoframeOf` holds for every
connected outer of span at most `6`, respectively `7` (`coframeOf_gapped`).  `markP4W2` has width
`2` and its two words differ over the row strip, so this route does not apply.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Probes PowerSeries

theorem p4w1_row_words :
    IsConnectedSkew (skewOf [7] []) ∧
    span (markP4W1.compose (skewOf [7] [])) = 29 ∧
    span (markP4W1.rotate.compose (rotate (skewOf [7] []))) = 29 ∧
    wordX (markP4W1.compose (skewOf [7] [])) 0 = 0 ∧
    wordX (markP4W1.rotate.compose (rotate (skewOf [7] []))) 0 = 0 ∧
    (∀ k, 1 ≤ k → k < 29 →
      ((wordX (markP4W1.compose (skewOf [7] [])) k = 1 ↔ k % 4 ≠ 3) ∧
        (wordY (markP4W1.compose (skewOf [7] [])) k = 1 ↔ k % 4 ≠ 3))) ∧
    (∀ k, 1 ≤ k → k < 29 →
      ((wordX (markP4W1.rotate.compose (rotate (skewOf [7] []))) k = 1 ↔ k % 4 ≠ 2) ∧
        (wordY (markP4W1.rotate.compose (rotate (skewOf [7] []))) k = 1 ↔ k % 4 ≠ 2))) ∧
    wordY (markP4W1.compose (skewOf [7] [])) 29 = 0 ∧
    wordY (markP4W1.rotate.compose (rotate (skewOf [7] []))) 29 = 0 := by
  decide +kernel

theorem p4w1_coframe {A : Diagram} (hA : IsConnectedSkew A) (hspA : span A ≤ 6) :
    CoframeOf markP4W1 (skewOf [7] []) A 4 := by
  obtain ⟨hR, hs1, hs2, hx1, hx2, hf, ht, hy1, hy2⟩ := p4w1_row_words
  have hω := markP4W1_legal
  have hB := hω.isConnectedSkew_compose hR
  have hB' := (MarkedInner.isLegal_rotate hω).isConnectedSkew_compose (isConnectedSkew_rotate hR)
  refine coframeOf_gapped (Yp := fun k => k % 4 ≠ 3) (Yq := fun k => k % 4 ≠ 2) hω (by norm_num)
    hR hA markP4W1_width (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro k _ h; omega) (by intro k _ h; omega) (by omega) (by omega)
    (diagU_coeff_gapU hB _ hx1 (fun k h1 h2 => by rw [hs1] at h2; exact (hf k h1 h2).1)
      (fun k h1 h2 => by rw [hs1] at h2; exact (hf k h1 h2).2) hy1 (by omega))
    (diagU_coeff_gapU hB' _ hx2 (fun k h1 h2 => by rw [hs2] at h2; exact (ht k h1 h2).1)
      (fun k h1 h2 => by rw [hs2] at h2; exact (ht k h1 h2).2) hy2 (by omega))
    (fun i hi => by rw [hs1]; omega)
    (fun i hi => by rw [hs2, span_rotate] at *; omega)

theorem p3w1_row_words :
    IsConnectedSkew (skewOf [8] []) ∧
    span (markP3W1.compose (skewOf [8] [])) = 25 ∧
    span (markP3W1.rotate.compose (rotate (skewOf [8] []))) = 25 ∧
    wordX (markP3W1.compose (skewOf [8] [])) 0 = 0 ∧
    wordX (markP3W1.rotate.compose (rotate (skewOf [8] []))) 0 = 0 ∧
    (∀ k, 1 ≤ k → k < 25 →
      (wordX (markP3W1.compose (skewOf [8] [])) k = 1 ∧
        wordY (markP3W1.compose (skewOf [8] [])) k = 1)) ∧
    (∀ k, 1 ≤ k → k < 25 →
      (wordX (markP3W1.rotate.compose (rotate (skewOf [8] []))) k = 1 ∧
        wordY (markP3W1.rotate.compose (rotate (skewOf [8] []))) k = 1)) ∧
    wordY (markP3W1.compose (skewOf [8] [])) 25 = 0 ∧
    wordY (markP3W1.rotate.compose (rotate (skewOf [8] []))) 25 = 0 := by
  decide +kernel

theorem p3w1_coframe {A : Diagram} (hA : IsConnectedSkew A) (hspA : span A ≤ 7) :
    CoframeOf markP3W1 (skewOf [8] []) A 3 := by
  obtain ⟨hR, hs1, hs2, hx1, hx2, hf, ht, hy1, hy2⟩ := p3w1_row_words
  have hω := markP3W1_legal
  have hB := hω.isConnectedSkew_compose hR
  have hB' := (MarkedInner.isLegal_rotate hω).isConnectedSkew_compose (isConnectedSkew_rotate hR)
  refine coframeOf_gapped (Yp := fun _ => True) (Yq := fun _ => True) hω (by norm_num)
    hR hA markP3W1_width (by decide) (by decide) (by decide) trivial trivial
    (by intro k _ h; exact absurd trivial h) (by intro k _ h; exact absurd trivial h)
    (by omega) (by omega)
    (diagU_coeff_gapU hB _ hx1
      (fun k h1 h2 => by rw [hs1] at h2; exact iff_true_intro (hf k h1 h2).1)
      (fun k h1 h2 => by rw [hs1] at h2; exact iff_true_intro (hf k h1 h2).2) hy1 (by omega))
    (diagU_coeff_gapU hB' _ hx2
      (fun k h1 h2 => by rw [hs2] at h2; exact iff_true_intro (ht k h1 h2).1)
      (fun k h1 h2 => by rw [hs2] at h2; exact iff_true_intro (ht k h1 h2).2) hy2 (by omega))
    (fun i hi => by rw [hs1]; omega)
    (fun i hi => by rw [hs2, span_rotate] at *; omega)

end SkewRestorationClock.Strip
