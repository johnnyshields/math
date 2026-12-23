/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/N6Coframe.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Probes.Q4Coframe

/-!
# The coframe input at the mark of the `p = 4`, `w = 2` pair, row strip of length seven

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`lem:strip`).

The row strip `(7)` (span `30`) of `markP4W2` and of its half-turn has the word patterns of the row strip `(5)`
below `29` (forward) and `30` (turned).  `n6_coframe` and `n6_coframe_rot` are `CoframeOf` for every connected
outer of span at most `6` (the outers of the `N = 26` pair), by `coframeOf_rational`.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Domino PowerSeries

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem n6_row_words :
    IsConnectedSkew (skewOf [7] []) ∧
    span (markP4W2.compose (skewOf [7] [])) = 30 ∧
    span (markP4W2.rotate.compose (rotate (skewOf [7] []))) = 30 ∧
    wordX (markP4W2.compose (skewOf [7] [])) 0 = 0 ∧
    (∀ k, 1 ≤ k → k < 29 →
      ((wordX (markP4W2.compose (skewOf [7] [])) k = 1 ↔ k % 4 ≠ 1) ∧
        (wordY (markP4W2.compose (skewOf [7] [])) k = 1 ↔ k % 4 ≠ 2))) ∧
    (∀ k, 29 ≤ k → k ≤ 30 → wordY (markP4W2.compose (skewOf [7] [])) k = 0) ∧
    (∀ i, 29 ≤ i → i < 30 → wordX (markP4W2.compose (skewOf [7] [])) i = 0) ∧
    wordX (markP4W2.rotate.compose (rotate (skewOf [7] []))) 0 = 0 ∧
    (∀ k, 1 ≤ k → k < 30 →
      ((wordX (markP4W2.rotate.compose (rotate (skewOf [7] []))) k = 1 ↔ (k % 4 ≠ 0 ∧ k ≠ 1)) ∧
        (wordY (markP4W2.rotate.compose (rotate (skewOf [7] []))) k = 1 ↔ k % 4 ≠ 1))) ∧
    (∀ k, 30 ≤ k → k ≤ 30 → wordY (markP4W2.rotate.compose (rotate (skewOf [7] []))) k = 0) := by
  decide +kernel

theorem n6_coframe {A : Diagram} (hA : IsConnectedSkew A) (hspA : span A ≤ 6) :
    CoframeOf markP4W2 (skewOf [7] []) A 4 := by
  obtain ⟨hR, hs1, hs2, hx1, hf, hye, hxe, hx2, ht, hye'⟩ := n6_row_words
  have hω := markP4W2_legal
  have hB := hω.isConnectedSkew_compose hR
  have hB' := (MarkedInner.isLegal_rotate hω).isConnectedSkew_compose (isConnectedSkew_rotate hR)
  refine coframeOf_rational (p := 4) (s := 1) (e := 1) (s' := 2) (e' := 0) (K := 29) (K' := 30)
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

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem n6_rot_words :
    IsConnectedSkew (rotate (skewOf [7] [])) ∧
    span (markP4W2.rotate.compose (rotate (skewOf [7] []))) = 30 ∧
    span (markP4W2.rotate.rotate.compose (rotate (rotate (skewOf [7] [])))) = 30 ∧
    wordX (markP4W2.rotate.compose (rotate (skewOf [7] []))) 0 = 0 ∧
    (∀ k, 1 ≤ k → k < 30 →
      ((wordX (markP4W2.rotate.compose (rotate (skewOf [7] []))) k = 1 ↔ (k % 4 ≠ 0 ∧ k ≠ 1)) ∧
        (wordY (markP4W2.rotate.compose (rotate (skewOf [7] []))) k = 1 ↔ k % 4 ≠ 1))) ∧
    (∀ k, 30 ≤ k → k ≤ 30 →
      wordY (markP4W2.rotate.compose (rotate (skewOf [7] []))) k = 0) ∧
    wordX (markP4W2.rotate.rotate.compose (rotate (rotate (skewOf [7] [])))) 0 = 0 ∧
    (∀ k, 1 ≤ k → k < 29 →
      ((wordX (markP4W2.rotate.rotate.compose (rotate (rotate (skewOf [7] [])))) k = 1 ↔ k % 4 ≠ 1) ∧
        (wordY (markP4W2.rotate.rotate.compose (rotate (rotate (skewOf [7] [])))) k = 1 ↔
          k % 4 ≠ 2))) ∧
    (∀ k, 29 ≤ k → k ≤ 30 →
      wordY (markP4W2.rotate.rotate.compose (rotate (rotate (skewOf [7] [])))) k = 0) ∧
    (∀ i, 29 ≤ i → i < 30 →
      wordX (markP4W2.rotate.rotate.compose (rotate (rotate (skewOf [7] [])))) i = 0) := by
  decide +kernel

theorem n6_coframe_rot {A : Diagram} (hA : IsConnectedSkew A) (hspA : span A ≤ 6) :
    CoframeOf markP4W2.rotate (rotate (skewOf [7] [])) A 4 := by
  obtain ⟨hR, hs1, hs2, hx1, hf, hye, hx2, ht, hye', hxe'⟩ := n6_rot_words
  have hω := MarkedInner.isLegal_rotate markP4W2_legal
  have hB := hω.isConnectedSkew_compose hR
  have hB' := (MarkedInner.isLegal_rotate hω).isConnectedSkew_compose (isConnectedSkew_rotate hR)
  refine coframeOf_rational (p := 4) (s := 2) (e := 0) (s' := 1) (e' := 1) (K := 30) (K' := 29)
    (Yp := fun k => k % 4 ≠ 1) (Xp := fun k => k % 4 ≠ 0 ∧ k ≠ 1)
    (Yq := fun k => k % 4 ≠ 2) (Xq := fun k => k % 4 ≠ 1) hω (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hR hA (by decide) (by decide) p4w2_phase' p4w2_phase''
    (by decide) (by decide) (Or.inr ⟨rfl, rfl, by decide, by decide⟩) (fun i => by omega)
    (by intro k _ h h'; omega) (by decide) (by decide)
    (Or.inl ⟨rfl, rfl, by decide, by decide⟩) (fun i => by omega)
    (by intro k _ h h'; omega) ?_ ?_ (fun i hi => by omega) (by omega)
    (fun i hi => by rw [span_rotate] at hi; omega) (by omega)
  · intro k hk
    exact diagU_coeff_ratU hB _ _ (by omega) (by omega) hx1 (fun k h1 h2 => (hf k h1 h2).1)
      (fun k h1 h2 => (hf k h1 h2).2) hye (by intro i hi hi'; omega)
      (by intro i hi hx; omega) k hk
  · intro k hk
    exact diagU_coeff_ratU hB' _ _ (by omega) (by omega) hx2 (fun k h1 h2 => (ht k h1 h2).1)
      (fun k h1 h2 => (ht k h1 h2).2) hye' hxe'
      (by intro i hi hx; omega) k hk

end SkewRestorationClock.Probes
