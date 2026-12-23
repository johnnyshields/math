/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/P4W2Coframe.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Probes.CoframeRational
import SkewRestorationClock.Strip.WordsPairsNew

/-!
# The coframe input at the mark of the `p = 4`, `w = 2` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`lem:strip`).

The mark `markP4W2` has width two and port label `Y` in both reads.  Over the row strip `(5)` (span `22`) its
forward words follow the patterns `X_k = 1 ↔ k % 4 ≠ 1`, `Y_k = 1 ↔ k % 4 ≠ 2` below `21`, its turned words
`X_k = 1 ↔ k % 4 ≠ 0 ∧ k ≠ 1`, `Y_k = 1 ↔ k % 4 ≠ 1` below `22`; the phases are `s = 1` (forward) and `s' = 2`
(turned).  `p4w2_coframe` is `CoframeOf markP4W2 (skewOf [5] []) A 4` for every connected outer `A` of span at
most `4`, by `coframeOf_rational`.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Domino PowerSeries

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem p4w2_row_words :
    IsConnectedSkew (skewOf [5] []) ∧
    span (markP4W2.compose (skewOf [5] [])) = 22 ∧
    span (markP4W2.rotate.compose (rotate (skewOf [5] []))) = 22 ∧
    wordX (markP4W2.compose (skewOf [5] [])) 0 = 0 ∧
    (∀ k, 1 ≤ k → k < 21 →
      ((wordX (markP4W2.compose (skewOf [5] [])) k = 1 ↔ k % 4 ≠ 1) ∧
        (wordY (markP4W2.compose (skewOf [5] [])) k = 1 ↔ k % 4 ≠ 2))) ∧
    (∀ k, 21 ≤ k → k ≤ 22 → wordY (markP4W2.compose (skewOf [5] [])) k = 0) ∧
    (∀ i, 21 ≤ i → i < 22 → wordX (markP4W2.compose (skewOf [5] [])) i = 0) ∧
    wordX (markP4W2.rotate.compose (rotate (skewOf [5] []))) 0 = 0 ∧
    (∀ k, 1 ≤ k → k < 22 →
      ((wordX (markP4W2.rotate.compose (rotate (skewOf [5] []))) k = 1 ↔ (k % 4 ≠ 0 ∧ k ≠ 1)) ∧
        (wordY (markP4W2.rotate.compose (rotate (skewOf [5] []))) k = 1 ↔ k % 4 ≠ 1))) ∧
    (∀ k, 22 ≤ k → k ≤ 22 → wordY (markP4W2.rotate.compose (rotate (skewOf [5] []))) k = 0) := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem p4w2_tails :
    ¬ (0 < markP4W2.dLo 0 ∨ markP4W2.dHi 0 < 0) ∧ (0 < markP4W2.dLo 1 ∨ markP4W2.dHi 1 < 0) ∧
    ¬ (0 < markP4W2.rotate.dLo 0 ∨ markP4W2.rotate.dHi 0 < 0) ∧
    ¬ (0 < markP4W2.rotate.dLo 1 ∨ markP4W2.rotate.dHi 1 < 0) := by
  decide +kernel

theorem p4w2_phase : ∀ s0 t0 : ℕ, markP4W2.HasPhases (s0 : ℤ) (t0 : ℤ) → s0 = 1 := by
  intro s0 t0 h
  rcases h with ⟨hW, -, -⟩ | ⟨-, hP⟩
  · exact absurd hW (by decide +kernel)
  · obtain ⟨h1, h2, -, -, hl, -⟩ := hP
    have e : (markP4W2.widthZ : ℤ) = 2 := by
      show ((markP4W2.width : ℕ) : ℤ) = 2
      rw [markP4W2_width]; rfl
    rw [e] at h2 hl
    obtain ⟨-, t1, -, -⟩ := p4w2_tails
    have a1 := hl 1 (by norm_num) (by norm_num)
    unfold MarkedInner.TailLower at a1
    have := a1.1 t1
    omega

theorem p4w2_phase' : ∀ s0 t0 : ℕ, markP4W2.rotate.HasPhases (s0 : ℤ) (t0 : ℤ) → s0 = 2 := by
  intro s0 t0 h
  rcases h with ⟨hW, -, -⟩ | ⟨-, hP⟩
  · exact absurd hW (by decide +kernel)
  · obtain ⟨h1, h2, -, -, hl, -⟩ := hP
    have e : (markP4W2.rotate.widthZ : ℤ) = 2 := by
      show ((markP4W2.rotate.width : ℕ) : ℤ) = 2
      rw [MarkedInner.width_rotate, markP4W2_width]; rfl
    rw [e] at h2 hl
    obtain ⟨-, -, -, t1⟩ := p4w2_tails
    have a1 := hl 1 (by norm_num) (by norm_num)
    unfold MarkedInner.TailLower at a1
    have := mt a1.2 t1
    omega

theorem p4w2_coframe {A : Diagram} (hA : IsConnectedSkew A) (hspA : span A ≤ 4) :
    CoframeOf markP4W2 (skewOf [5] []) A 4 := by
  obtain ⟨hR, hs1, hs2, hx1, hf, hye, hxe, hx2, ht, hye'⟩ := p4w2_row_words
  have hω := markP4W2_legal
  have hB := hω.isConnectedSkew_compose hR
  have hB' := (MarkedInner.isLegal_rotate hω).isConnectedSkew_compose (isConnectedSkew_rotate hR)
  refine coframeOf_rational (p := 4) (s := 1) (e := 1) (s' := 2) (e' := 0) (K := 21) (K' := 22)
    (Yp := fun k => k % 4 ≠ 2) (Xp := fun k => k % 4 ≠ 1)
    (Yq := fun k => k % 4 ≠ 1) (Xq := fun k => k % 4 ≠ 0 ∧ k ≠ 1) hω (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hR hA (by decide) (by decide) p4w2_phase p4w2_phase'
    (by decide) (by decide) (Or.inl ⟨rfl, rfl, by decide, by decide⟩) (fun i => by omega)
    (by intro k _ h h'; omega) (by decide) (by decide)
    (Or.inr ⟨rfl, rfl, by decide, by decide⟩) (fun i => by omega)
    (by intro k _ h h'; omega) ?_ ?_ (fun i hi => by omega) (by omega)
    (fun i hi => by rw [span_rotate] at hi; omega) (by omega)
  · intro k hk
    exact diagU_coeff_ratU hB _ _ (by omega) (by omega) hx1 (fun k h1 h2 => (hf k h1 h2).1)
      (fun k h1 h2 => (hf k h1 h2).2) hye hxe
      (by intro i hi hx; omega) k hk
  · intro k hk
    exact diagU_coeff_ratU hB' _ _ (by omega) (by omega) hx2 (fun k h1 h2 => (ht k h1 h2).1)
      (fun k h1 h2 => (ht k h1 h2).2) hye' (by intro i hi hi'; omega)
      (by intro i hi hx; omega) k hk

end SkewRestorationClock.Probes
