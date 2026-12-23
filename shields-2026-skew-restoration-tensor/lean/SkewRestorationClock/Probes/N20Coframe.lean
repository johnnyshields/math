/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/N20Coframe.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Probes.CoframeRational
import SkewRestorationClock.Cell.Pair20Grid

/-!
# The coframe input at the mark of the `N = 20` pair (`p = 3`, `w = 2`)

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`lem:strip`).

The translated mark `pairMark'` has width two and port label `Y` in both reads.  Over the row strip `(7)`
(span `23`) its forward words follow `X_k = 1 ↔ k % 3 ≠ 1`, `Y_k = 1 ↔ k % 3 ≠ 2` below `22`, its turned words
`X_k = 1 ↔ k % 3 ≠ 0 ∧ k ≠ 1`, `Y_k = 1 ↔ k % 3 ≠ 1` below `23`; the phases are `s = 1` (forward) and `s' = 2`
(turned).  `pair_coframe` and `pair_coframe_rot` are `CoframeOf` for every connected outer of span at most `6`, by
`coframeOf_rational`.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Domino SkewRestorationClock.Cell PowerSeries

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem pair_row_words :
    IsConnectedSkew (skewOf [7] []) ∧ IsConnectedSkew (rotate (skewOf [7] [])) ∧
    span (pairMark'.compose (skewOf [7] [])) = 23 ∧
    span (pairMark'.rotate.compose (rotate (skewOf [7] []))) = 23 ∧
    span (pairMark'.rotate.rotate.compose (rotate (rotate (skewOf [7] [])))) = 23 ∧
    wordX (pairMark'.compose (skewOf [7] [])) 0 = 0 ∧
    (∀ k, 1 ≤ k → k < 22 →
      ((wordX (pairMark'.compose (skewOf [7] [])) k = 1 ↔ k % 3 ≠ 1) ∧
        (wordY (pairMark'.compose (skewOf [7] [])) k = 1 ↔ k % 3 ≠ 2))) ∧
    (∀ k, 22 ≤ k → k ≤ 23 → wordY (pairMark'.compose (skewOf [7] [])) k = 0) ∧
    (∀ i, 22 ≤ i → i < 23 → wordX (pairMark'.compose (skewOf [7] [])) i = 0) ∧
    wordX (pairMark'.rotate.compose (rotate (skewOf [7] []))) 0 = 0 ∧
    (∀ k, 1 ≤ k → k < 23 →
      ((wordX (pairMark'.rotate.compose (rotate (skewOf [7] []))) k = 1 ↔ (k % 3 ≠ 0 ∧ k ≠ 1)) ∧
        (wordY (pairMark'.rotate.compose (rotate (skewOf [7] []))) k = 1 ↔ k % 3 ≠ 1))) ∧
    (∀ k, 23 ≤ k → k ≤ 23 → wordY (pairMark'.rotate.compose (rotate (skewOf [7] []))) k = 0) ∧
    wordX (pairMark'.rotate.rotate.compose (rotate (rotate (skewOf [7] [])))) 0 = 0 ∧
    (∀ k, 1 ≤ k → k < 22 →
      ((wordX (pairMark'.rotate.rotate.compose (rotate (rotate (skewOf [7] [])))) k = 1 ↔
          k % 3 ≠ 1) ∧
        (wordY (pairMark'.rotate.rotate.compose (rotate (rotate (skewOf [7] [])))) k = 1 ↔
          k % 3 ≠ 2))) ∧
    (∀ k, 22 ≤ k → k ≤ 23 →
      wordY (pairMark'.rotate.rotate.compose (rotate (rotate (skewOf [7] [])))) k = 0) ∧
    (∀ i, 22 ≤ i → i < 23 →
      wordX (pairMark'.rotate.rotate.compose (rotate (rotate (skewOf [7] [])))) i = 0) := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem pair_tails :
    ¬ (0 < pairMark'.dLo 0 ∨ pairMark'.dHi 0 < 0) ∧ (0 < pairMark'.dLo 1 ∨ pairMark'.dHi 1 < 0) ∧
    ¬ (0 < pairMark'.rotate.dLo 0 ∨ pairMark'.rotate.dHi 0 < 0) ∧
    ¬ (0 < pairMark'.rotate.dLo 1 ∨ pairMark'.rotate.dHi 1 < 0) ∧
    ¬ (0 < pairMark'.rotate.rotate.dLo 0 ∨ pairMark'.rotate.rotate.dHi 0 < 0) ∧
    (0 < pairMark'.rotate.rotate.dLo 1 ∨ pairMark'.rotate.rotate.dHi 1 < 0) := by
  decide +kernel

theorem pair_phase : ∀ s0 t0 : ℕ, pairMark'.HasPhases (s0 : ℤ) (t0 : ℤ) → s0 = 1 := by
  intro s0 t0 h
  rcases h with ⟨hW, -, -⟩ | ⟨-, hP⟩
  · exact absurd hW (by decide +kernel)
  · obtain ⟨h1, h2, -, -, hl, -⟩ := hP
    have e : (pairMark'.widthZ : ℤ) = 2 := by
      show ((pairMark'.width : ℕ) : ℤ) = 2
      rw [pairMark'_width]; rfl
    rw [e] at h2 hl
    obtain ⟨-, t1, -⟩ := pair_tails
    have a1 := hl 1 (by norm_num) (by norm_num)
    unfold MarkedInner.TailLower at a1
    have := a1.1 t1
    omega

theorem pair_phase' : ∀ s0 t0 : ℕ, pairMark'.rotate.HasPhases (s0 : ℤ) (t0 : ℤ) → s0 = 2 := by
  intro s0 t0 h
  rcases h with ⟨hW, -, -⟩ | ⟨-, hP⟩
  · exact absurd hW (by decide +kernel)
  · obtain ⟨h1, h2, -, -, hl, -⟩ := hP
    have e : (pairMark'.rotate.widthZ : ℤ) = 2 := by
      show ((pairMark'.rotate.width : ℕ) : ℤ) = 2
      rw [MarkedInner.width_rotate, pairMark'_width]; rfl
    rw [e] at h2 hl
    obtain ⟨-, -, -, t1, -⟩ := pair_tails
    have a1 := hl 1 (by norm_num) (by norm_num)
    unfold MarkedInner.TailLower at a1
    have := mt a1.2 t1
    omega

theorem pair_phase'' : ∀ s0 t0 : ℕ, pairMark'.rotate.rotate.HasPhases (s0 : ℤ) (t0 : ℤ) → s0 = 1 := by
  intro s0 t0 h
  rcases h with ⟨hW, -, -⟩ | ⟨-, hP⟩
  · exact absurd hW (by decide +kernel)
  · obtain ⟨h1, h2, -, -, hl, -⟩ := hP
    have e : (pairMark'.rotate.rotate.widthZ : ℤ) = 2 := by
      show ((pairMark'.rotate.rotate.width : ℕ) : ℤ) = 2
      rw [MarkedInner.width_rotate, MarkedInner.width_rotate, pairMark'_width]; rfl
    rw [e] at h2 hl
    obtain ⟨-, -, -, -, -, t1⟩ := pair_tails
    have a1 := hl 1 (by norm_num) (by norm_num)
    unfold MarkedInner.TailLower at a1
    have := a1.1 t1
    omega

theorem pair_coframe {A : Diagram} (hA : IsConnectedSkew A) (hspA : span A ≤ 6) :
    CoframeOf pairMark' (skewOf [7] []) A 3 := by
  obtain ⟨hR, -, hs1, hs2, -, hx1, hf, hye, hxe, hx2, ht, hye', -⟩ := pair_row_words
  have hω := pairMark'_legal
  have hB := hω.isConnectedSkew_compose hR
  have hB' := (MarkedInner.isLegal_rotate hω).isConnectedSkew_compose (isConnectedSkew_rotate hR)
  refine coframeOf_rational (p := 3) (s := 1) (e := 1) (s' := 2) (e' := 0) (K := 22) (K' := 23)
    (Yp := fun k => k % 3 ≠ 2) (Xp := fun k => k % 3 ≠ 1)
    (Yq := fun k => k % 3 ≠ 1) (Xq := fun k => k % 3 ≠ 0 ∧ k ≠ 1) hω (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hR hA (by decide) (by decide) pair_phase pair_phase'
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

theorem pair_coframe_rot {A : Diagram} (hA : IsConnectedSkew A) (hspA : span A ≤ 6) :
    CoframeOf pairMark'.rotate (rotate (skewOf [7] [])) A 3 := by
  obtain ⟨-, hR, -, hs1, hs2, -, -, -, -, hx1, hf, hye, hx2, ht, hye', hxe'⟩ := pair_row_words
  have hω := MarkedInner.isLegal_rotate pairMark'_legal
  have hB := hω.isConnectedSkew_compose hR
  have hB' := (MarkedInner.isLegal_rotate hω).isConnectedSkew_compose (isConnectedSkew_rotate hR)
  refine coframeOf_rational (p := 3) (s := 2) (e := 0) (s' := 1) (e' := 1) (K := 23) (K' := 22)
    (Yp := fun k => k % 3 ≠ 1) (Xp := fun k => k % 3 ≠ 0 ∧ k ≠ 1)
    (Yq := fun k => k % 3 ≠ 2) (Xq := fun k => k % 3 ≠ 1) hω (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hR hA (by decide) (by decide) pair_phase' pair_phase''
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
