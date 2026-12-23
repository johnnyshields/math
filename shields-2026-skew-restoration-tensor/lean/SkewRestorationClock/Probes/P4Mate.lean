/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/P4Mate.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Probes.P4Coframe
import SkewRestorationClock.Probes.ReadingTurn

/-!
# The coframe input at the translated mark of the `p = 4`, `w = 1` pair, both half-turns

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`lem:strip`).

The profiles `p4Src`, `p4Mate` are the composites of the translated mark `p4Mark'` with the outers
`p4OuterS`, `p4OuterM`.  `p4'_coframe` is the coframe input of `p4Mark'` over the row strip `(5)` for every
connected outer of span at most `4`; `p4'_coframe_rot` is the same for the half-turn mark `p4Mark'.rotate`
over the turned row strip, for the turned readings.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Domino SkewRestorationClock.Cell PowerSeries

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem p4'_row_words :
    IsConnectedSkew (skewOf [5] []) ∧
    span (p4Mark'.compose (skewOf [5] [])) = 21 ∧
    span (p4Mark'.rotate.compose (rotate (skewOf [5] []))) = 21 ∧
    wordX (p4Mark'.compose (skewOf [5] [])) 0 = 0 ∧
    wordX (p4Mark'.rotate.compose (rotate (skewOf [5] []))) 0 = 0 ∧
    (∀ k, 1 ≤ k → k < 21 →
      ((wordX (p4Mark'.compose (skewOf [5] [])) k = 1 ↔ k % 4 ≠ 3) ∧
        (wordY (p4Mark'.compose (skewOf [5] [])) k = 1 ↔ k % 4 ≠ 3))) ∧
    (∀ k, 1 ≤ k → k < 21 →
      ((wordX (p4Mark'.rotate.compose (rotate (skewOf [5] []))) k = 1 ↔ k % 4 ≠ 2) ∧
        (wordY (p4Mark'.rotate.compose (rotate (skewOf [5] []))) k = 1 ↔ k % 4 ≠ 2))) ∧
    wordY (p4Mark'.compose (skewOf [5] [])) 21 = 0 ∧
    wordY (p4Mark'.rotate.compose (rotate (skewOf [5] []))) 21 = 0 := by
  decide +kernel

theorem p4'_coframe {A : Diagram} (hA : IsConnectedSkew A) (hspA : span A ≤ 4) :
    CoframeOf p4Mark' (skewOf [5] []) A 4 := by
  obtain ⟨hR, hs1, hs2, hx1, hx2, hf, ht, hy1, hy2⟩ := p4'_row_words
  have hω := p4Mark'_legal
  have hB := hω.isConnectedSkew_compose hR
  have hB' := (MarkedInner.isLegal_rotate hω).isConnectedSkew_compose (isConnectedSkew_rotate hR)
  refine coframeOf_gapped (Yp := fun k => k % 4 ≠ 3) (Yq := fun k => k % 4 ≠ 2) hω (by norm_num)
    hR hA (by exact p4Mark'_width) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro k _ h; omega) (by intro k _ h; omega) (by omega) (by omega)
    (diagU_coeff_gapU hB _ hx1 (fun k h1 h2 => by rw [hs1] at h2; exact (hf k h1 h2).1)
      (fun k h1 h2 => by rw [hs1] at h2; exact (hf k h1 h2).2) hy1 (by omega))
    (diagU_coeff_gapU hB' _ hx2 (fun k h1 h2 => by rw [hs2] at h2; exact (ht k h1 h2).1)
      (fun k h1 h2 => by rw [hs2] at h2; exact (ht k h1 h2).2) hy2 (by omega))
    (fun i hi => by rw [hs1]; omega)
    (fun i hi => by rw [hs2, span_rotate] at *; omega)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem p4'_rot_words :
    IsConnectedSkew (rotate (skewOf [5] [])) ∧
    span (p4Mark'.rotate.compose (rotate (skewOf [5] []))) = 21 ∧
    span (p4Mark'.rotate.rotate.compose (rotate (rotate (skewOf [5] [])))) = 21 ∧
    wordX (p4Mark'.rotate.compose (rotate (skewOf [5] []))) 0 = 0 ∧
    wordX (p4Mark'.rotate.rotate.compose (rotate (rotate (skewOf [5] [])))) 0 = 0 ∧
    (∀ k, 1 ≤ k → k < 21 →
      ((wordX (p4Mark'.rotate.compose (rotate (skewOf [5] []))) k = 1 ↔ k % 4 ≠ 2) ∧
        (wordY (p4Mark'.rotate.compose (rotate (skewOf [5] []))) k = 1 ↔ k % 4 ≠ 2))) ∧
    (∀ k, 1 ≤ k → k < 21 →
      ((wordX (p4Mark'.rotate.rotate.compose (rotate (rotate (skewOf [5] [])))) k = 1 ↔ k % 4 ≠ 3) ∧
        (wordY (p4Mark'.rotate.rotate.compose (rotate (rotate (skewOf [5] [])))) k = 1 ↔
          k % 4 ≠ 3))) ∧
    wordY (p4Mark'.rotate.compose (rotate (skewOf [5] []))) 21 = 0 ∧
    wordY (p4Mark'.rotate.rotate.compose (rotate (rotate (skewOf [5] [])))) 21 = 0 := by
  decide +kernel

/-- The coframe input of the half-turn mark over the turned row strip. -/
theorem p4'_coframe_rot {A : Diagram} (hA : IsConnectedSkew A) (hspA : span A ≤ 4) :
    CoframeOf p4Mark'.rotate (rotate (skewOf [5] [])) A 4 := by
  obtain ⟨hR, hs1, hs2, hx1, hx2, hf, ht, hy1, hy2⟩ := p4'_rot_words
  have hω := MarkedInner.isLegal_rotate p4Mark'_legal
  have hB := hω.isConnectedSkew_compose hR
  have hB' := (MarkedInner.isLegal_rotate hω).isConnectedSkew_compose (isConnectedSkew_rotate hR)
  refine coframeOf_gapped (Yp := fun k => k % 4 ≠ 2) (Yq := fun k => k % 4 ≠ 3) hω (by norm_num)
    hR hA (by rw [MarkedInner.width_rotate]; exact p4Mark'_width) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    (by intro k _ h; omega) (by intro k _ h; omega) (by omega) (by omega)
    (diagU_coeff_gapU hB _ hx1 (fun k h1 h2 => by rw [hs1] at h2; exact (hf k h1 h2).1)
      (fun k h1 h2 => by rw [hs1] at h2; exact (hf k h1 h2).2) hy1 (by omega))
    (diagU_coeff_gapU hB' _ hx2 (fun k h1 h2 => by rw [hs2] at h2; exact (ht k h1 h2).1)
      (fun k h1 h2 => by rw [hs2] at h2; exact (ht k h1 h2).2) hy2 (by omega))
    (fun i hi => by rw [hs1]; omega)
    (fun i hi => by rw [hs2, span_rotate] at *; omega)

end SkewRestorationClock.Probes
