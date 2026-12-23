/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Probes.NoLargeReturn
import SkewRestorationClock.Probes.W0Final

/-!
# An instance of `privateReturnFinal_nolarge` at width zero

Formalizes `shields-2026-skew-restoration-clock.tex`, «Private return» (`lem:private-return`), at `w = 0`.

The mate is the composite `w0Mark ∘ (4)` of the empty mark of period `2` with a row of four cells (a ribbon, span `8`,
no positive component), and its own board is the source (a consistency instance of the hypotheses).  Every hypothesis
of `privateReturnFinal_nolarge` is produced; `nl_final` is its conclusion.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Domino
  SkewRestorationClock.Grid PowerSeries

abbrev nlB : Diagram := w0Mark.compose (skewOf [4] [])

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem nl_facts :
    span nlB = 8 ∧ (∀ k, k < 8 → heightB nlB k = 1) ∧ (∀ k, k < 4 → heightB (skewOf [4] []) k = 1) := by
  decide +kernel

theorem nl_connected : IsConnectedSkew nlB :=
  w0Mark_legal.isConnectedSkew_compose w0_row_words.1

set_option maxHeartbeats 3200000 in
theorem nl_final : ∃ LT : Matrix (Fin (Prof.span (cellProfile nlB).2 + 1))
    (Fin (Prof.span (cellProfile nlB).2 + 1)) LambdaField,
    PrivateReturnFinal (cellProfile nlB).2 w0Mark.E (Prof.properPaddedInverse (cellProfile nlB).2)
      1 1 2 0 4 (fun _ _ => False) := by
  refine ⟨Prof.properPaddedInverse (cellProfile nlB).2, ?_⟩
  have hcR : IsConnectedSkew (skewOf [4] []) := w0_row_words.1
  have hrow := w0_row_words.2.2.2.2.2.1
  have hspR := w0_row_words.2.2.2.2.1
  have hsp : Prof.span (cellProfile nlB).2 = 8 := by
    rw [span_cellProfile nl_connected]; exact nl_facts.1
  have base := composite_data_of_coframe (ω := w0Mark) (p := 2) (M := 4) (N := 4) (A := skewOf [4] [])
    (Rrow := skewOf [4] []) (w := 0) w0Mark_legal w0Mark_period (by norm_num) w0Mark_width
    (by norm_num) hcR hspR (by omega) hcR hspR le_rfl hrow w0_coframe
  obtain ⟨SFp, SFm, stp, stm, hsrcS⟩ := base
  have hH := Prof.isPaddedInverse_properPaddedInverse (P := (cellProfile nlB).2)
  have h0H := Prof.properPadded_zero_notMem (P := (cellProfile nlB).2)
  have hlastH := Prof.properPadded_last_notMem (P := (cellProfile nlB).2)
  refine privateReturnFinal_nolarge (cellProfile nlB).2 w0Mark.E hH h0H hlastH rfl (p := 2) (w := 0)
    (Mw := 4) (by norm_num) (by norm_num) (by rw [hsp]) SFp SFm stp stm ?_ hsrcS ?_ ?_ ?_
  · intro v _
    simp only [zero_mul, add_zero]
    rw [stp 3 (by norm_num)]
  · intro i hi
    interval_cases i
    · have := sourceCrossZero_headEnd_of_heights (ω := w0Mark) (p := 2) w0Mark_legal w0Mark_period
        (by norm_num) hcR (M := 4) (i := 0) hspR (by omega) (nl_facts.2.2 0 (by omega))
        (nl_facts.2.2 3 (by omega))
      rw [w0Mark_width] at this
      simpa using this
    · have := sourceCrossZero_headEnd_of_heights (ω := w0Mark) (p := 2) w0Mark_legal w0Mark_period
        (by norm_num) hcR (M := 4) (i := 1) hspR (by omega) (nl_facts.2.2 1 (by omega))
        (nl_facts.2.2 2 (by omega))
      rw [w0Mark_width] at this
      simpa using this
    · have := sourceCrossZero_headEnd_of_heights (ω := w0Mark) (p := 2) w0Mark_legal w0Mark_period
        (by norm_num) hcR (M := 4) (i := 2) hspR (by omega) (nl_facts.2.2 2 (by omega))
        (nl_facts.2.2 1 (by omega))
      rw [w0Mark_width] at this
      simpa using this
    · have := sourceCrossZero_headEnd_of_heights (ω := w0Mark) (p := 2) w0Mark_legal w0Mark_period
        (by norm_num) hcR (M := 4) (i := 3) hspR (by omega) (nl_facts.2.2 3 (by omega))
        (nl_facts.2.2 0 (by omega))
      rw [w0Mark_width] at this
      simpa using this
    · intro a b ha hb hd
      have := b.2
      omega
  · obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases w0Mark_legal
    obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts w0Mark_legal hph
    obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
    obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0
    have key := privateWindowWords_compose w0Mark_legal w0Mark_period (by norm_num) hph hcR
      (j := 0) (by omega)
    rw [w0Mark_width] at key
    intro r hr1 hr2
    obtain ⟨k1, k2⟩ := key r hr1 hr2
    obtain ⟨d1, d2⟩ := words_of_cellProfile nl_connected (rfl : cellProfile nlB = ⟨_, (cellProfile nlB).2⟩)
      (0 * 2 + r)
    exact ⟨d1.trans k1, d2.trans k2⟩
  · intro A B hc
    obtain ⟨v, hv⟩ := nl_connected.exists_translate_cells
    have hA : 1 ≤ A := cols_pos _ (posComp_a hc).1
    have hB : B < Prof.span (cellProfile nlB).2 := rows_lt_span _ (posComp_b hc).1
    obtain ⟨h0, hpos, hend⟩ := heights_of_isPosComp (cellProfile nlB).2 (B := nlB) ⟨v, hv⟩ hA hB hc
    have hab := hc.1
    have := hpos A le_rfl hab
    have h1 := nl_facts.2.1 A (by omega)
    omega

end SkewRestorationClock.Probes
