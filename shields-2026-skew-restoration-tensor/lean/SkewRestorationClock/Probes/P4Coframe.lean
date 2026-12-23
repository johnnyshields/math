/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/P4Coframe.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Probes.CoframeGapped
import SkewRestorationClock.Cell.PairP4W1

/-!
# The coframe input at the mark of the `p = 4`, `w = 1` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`lem:strip`).

The mark `p4Mark` has case `b`, so the port label of both reads is `Y` and the signal of the strip is
the signal `U` of the composite itself.  Over the row strip `p4Mark ∘ (5)` (span `21`) the two words of the
composite agree away from the positions `≡ 3 (mod 4)` (forward) and `≡ 2 (mod 4)` (turned), so `U` is a
gapped inverse of the heat series below the span (`diagU_coeff_gapU`), with `U_1 = -h_1 ≠ 0`.  Hence
`CoframeOf p4Mark (skewOf [5] []) A 4` holds for every connected outer `A` of span at most `4`
(`p4_coframe`), by `coframeOf_gapped`.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Domino SkewRestorationClock.Cell PowerSeries

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem p4_row_words :
    IsConnectedSkew (skewOf [5] []) ∧
    span (p4Mark.compose (skewOf [5] [])) = 21 ∧
    span (p4Mark.rotate.compose (rotate (skewOf [5] []))) = 21 ∧
    wordX (p4Mark.compose (skewOf [5] [])) 0 = 0 ∧
    wordX (p4Mark.rotate.compose (rotate (skewOf [5] []))) 0 = 0 ∧
    (∀ k, 1 ≤ k → k < 21 →
      ((wordX (p4Mark.compose (skewOf [5] [])) k = 1 ↔ k % 4 ≠ 3) ∧
        (wordY (p4Mark.compose (skewOf [5] [])) k = 1 ↔ k % 4 ≠ 3))) ∧
    (∀ k, 1 ≤ k → k < 21 →
      ((wordX (p4Mark.rotate.compose (rotate (skewOf [5] []))) k = 1 ↔ k % 4 ≠ 2) ∧
        (wordY (p4Mark.rotate.compose (rotate (skewOf [5] []))) k = 1 ↔ k % 4 ≠ 2))) ∧
    wordY (p4Mark.compose (skewOf [5] [])) 21 = 0 ∧
    wordY (p4Mark.rotate.compose (rotate (skewOf [5] []))) 21 = 0 := by
  decide +kernel

theorem p4_coframe {A : Diagram} (hA : IsConnectedSkew A) (hspA : span A ≤ 4) :
    CoframeOf p4Mark (skewOf [5] []) A 4 := by
  obtain ⟨hR, hs1, hs2, hx1, hx2, hf, ht, hy1, hy2⟩ := p4_row_words
  have hω := p4Mark_legal
  have hB := hω.isConnectedSkew_compose hR
  have hB' := (MarkedInner.isLegal_rotate hω).isConnectedSkew_compose (isConnectedSkew_rotate hR)
  refine coframeOf_gapped (Yp := fun k => k % 4 ≠ 3) (Yq := fun k => k % 4 ≠ 2) hω (by norm_num)
    hR hA (by exact p4Mark_width) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro k _ h; omega) (by intro k _ h; omega) (by omega) (by omega)
    (diagU_coeff_gapU hB _ hx1 (fun k h1 h2 => by rw [hs1] at h2; exact (hf k h1 h2).1)
      (fun k h1 h2 => by rw [hs1] at h2; exact (hf k h1 h2).2) hy1 (by omega))
    (diagU_coeff_gapU hB' _ hx2 (fun k h1 h2 => by rw [hs2] at h2; exact (ht k h1 h2).1)
      (fun k h1 h2 => by rw [hs2] at h2; exact (ht k h1 h2).2) hy2 (by omega))
    (fun i hi => by rw [hs1]; omega)
    (fun i hi => by rw [hs2, span_rotate] at *; omega)

end SkewRestorationClock.Probes
