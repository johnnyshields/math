-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/MixedTwoCopyWords.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/MixedTwoCopyWords.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/MixedTwoCopyWords.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.TwoCopyWords
import SkewRibbonRecognition.Comparison.MixedFlags

/-!
# The closed words of `Row₂ ∘_μ J` for a case-(d) mark

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:two-copy-equation`, `ph:mixed-native`:
for a legal case-(d) mark `μ` of period `r`, width `v` and phases `0 ≤ t < s ≤ v`, the closed words
of the two-copy diagram `Z = Row₂ ∘_μ J` on `[0, 2r + v]`.  The row word has no variable slot and
repeats the native word at `natPos`.  The column word is native off the residues `t` and `s`; the
slots `j r + t` read the column word of `Row₂` (`1, 0, 0`) and the slots `j r + s` read one minus
its row word (`1, 1, 0`).

* `Xw_twoCopy_d`, `Yw_twoCopy_d`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing

section Mixed

variable {ω : MarkedInner} (hl : ω.IsLegal) (hc : ω.case = .d) {s t : ℤ} (hph : ω.HasPhases s t)
include hl hc hph

/-- **The row word of the two-copy diagram of a case-(d) mark.** -/
theorem Xw_twoCopy_d {k : ℤ} (h0 : 0 ≤ k) (h1 : k ≤ 2 * ω.period + ω.width) :
    Xw (twoCopy ω) k = if k ≤ ω.period then Xw ω.E k else Xw ω.E (k - ω.period) := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hspF : (span (twoCopy ω) : ℤ) = 2 * ω.period + ω.width := by
    unfold twoCopy; rw [MarkedInner.span_compose row2_connected hl, span_row2]
  have hf2 : 2 ≤ ω.period := by
    obtain ⟨-, -, -, hv1⟩ := mixed_phases hl hc hph
    omega
  have hsC : (span (ω.compose row2) : ℤ) = span (twoCopy ω) := rfl
  have hn := (hl.compose_native hph hf2 row2_connected k h0 (by omega)).1
  rw [hc] at hn
  have hn' := hn (by simp [holesB])
  change Xw (twoCopy ω) k = _ at hn'
  rw [hn', span_row2, natPos_two (by omega) h0]
  split_ifs <;> rfl

/-- **The column word of the two-copy diagram of a case-(d) mark.** -/
theorem Yw_twoCopy_d {k : ℤ} (h0 : 0 ≤ k) (h1 : k ≤ 2 * ω.period + ω.width) :
    Yw (twoCopy ω) k =
      if k % ω.period = t then (if k < ω.period then 1 else 0)
      else if k % ω.period = s then (if k ≤ ω.period + s then 1 else 0)
      else if k ≤ ω.period then Yw ω.E k else Yw ω.E (k - ω.period) := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  have hspF : (span (twoCopy ω) : ℤ) = 2 * ω.period + ω.width := by
    unfold twoCopy; rw [MarkedInner.span_compose row2_connected hl, span_row2]
  have hf2 : 2 ≤ ω.period := by omega
  have hsC : (span (ω.compose row2) : ℤ) = span (twoCopy ω) := rfl
  have hport : ∀ j : ℤ, 0 ≤ j → j ≤ 2 →
      (1 - Yw (twoCopy ω) (j * ω.period + s) = Xw row2 j) ∧
        Yw (twoCopy ω) (j * ω.period + t) = Yw row2 j := by
    intro j hj0 hj2
    have hp := hl.compose_ports hph row2_connected j hj0 (by rw [span_row2]; exact hj2)
    rw [hc] at hp
    simp only [portDecode, Prod.mk.injEq] at hp
    exact hp
  by_cases hkt : k % ω.period = t
  · obtain ⟨j, hj0, hj2, rfl⟩ := port_index ht0 (by omega) h0 (by omega) hkt
    rw [if_pos hkt]
    have := (hport j hj0 hj2).2
    rw [this]
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    · rw [Yw_zero, if_pos (by omega)]
    · rw [Yw_row2_one, if_neg (by omega)]
    · have := Yw_span (P := row2) (by rw [span_row2]; omega)
      rw [span_row2] at this
      rw [this, if_neg (by omega)]
  rw [if_neg hkt]
  by_cases hks : k % ω.period = s
  · obtain ⟨j, hj0, hj2, rfl⟩ := port_index (by omega) (by omega) h0 (by omega) hks
    rw [if_pos hks]
    have := (hport j hj0 hj2).1
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    · rw [Xw_zero] at this
      rw [if_pos (by omega)]; linarith
    · rw [Xw_row2_one] at this
      rw [if_pos (by omega)]; linarith
    · have h2 := Xw_span (P := row2) (by rw [span_row2]; omega)
      rw [span_row2] at h2
      rw [h2] at this
      rw [if_neg (by omega)]; linarith
  rw [if_neg hks]
  have hn := (hl.compose_native hph hf2 row2_connected k h0 (by omega)).2
  rw [hc] at hn
  have hn' := hn (by simp only [holesA, Finset.mem_insert, Finset.mem_singleton]; tauto)
  change Yw (twoCopy ω) k = _ at hn'
  rw [hn', span_row2, natPos_two (by omega) h0]
  split_ifs <;> rfl

end Mixed

end SkewRibbonRecognition.Comparison
