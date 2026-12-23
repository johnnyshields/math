/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsPrivP3Reading.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Strip.WordsPrivP3Src
import SkewRestorationClock.Strip.WordsPrivP3Eng
import SkewRestorationClock.Probes.ReadingSelf
import SkewRestorationClock.Probes.TrialLayout4

/-!
# The reading layouts of the mate at the `p = 3`, `w = 1`, `N = 22` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`).

The proper board of `p3Mate` is cut at `d` when the composite `markP3W1 ∘ matP3A` has closed-word
height `1` at `d - 1`.  This holds at the free windows `3 j + 2`, `j ∈ {0, 1, 2, 3, 5, 6}`, and at
the ends `12`, `17` of the large interval `[12, 16]`, and the turned board is cut at the reflections
`23 - d`.  With `StripHyp` (`p3e_stripHyp`) and `readingLayout_self`: `p3_Lp` for the forward
reading
(large `trialLarge 1 p3A (fun _ => cellD)`) and `p3_Lm` for the turned reading (large `p3Large'`);
`p3_hlayM` is `LargeExtremes` of the turned projection (`LargePosCompsRefl` for `p3Large'`), and
`p3_hrefl` the reflection relation of the two layouts.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Grid
  SkewRestorationClock.Probes PowerSeries

theorem p3_cut_heights : ∀ d < 23, (d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 6 ∨ d = 8 ∨ d = 9 ∨ d = 11 ∨
    d = 12 ∨ d = 17 ∨ d = 18 ∨ d = 20 ∨ d = 21) →
    heightB (markP3W1.compose matP3A) (d - 1) = 1 := by
  decide +kernel

theorem p3_isCut_composite (d : ℕ) (hd : d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 6 ∨ d = 8 ∨ d = 9 ∨ d = 11 ∨
    d = 12 ∨ d = 17 ∨ d = 18 ∨ d = 20 ∨ d = 21) :
    IsCut (Prof.properPaddedInverse (cellProfile (markP3W1.compose matP3A)).2) d := by
  have hC := markP3W1_legal.isConnectedSkew_compose outers_connected.2.2.2.1
  have hsp : Prof.span (cellProfile (markP3W1.compose matP3A)).2 = 22 := by
    rw [Domino.span_cellProfile hC]; exact p3w1_matA_words.1
  refine isCut_properPadded_generic _ (by omega) (by omega) ?_
  rw [Domino.heightB_cellProfile hC (by rw [p3w1_matA_words.1]; omega)]
  exact p3_cut_heights d (by omega) hd

theorem p3_isCut (d : ℕ) (hd : d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 6 ∨ d = 8 ∨ d = 9 ∨ d = 11 ∨
    d = 12 ∨ d = 17 ∨ d = 18 ∨ d = 20 ∨ d = 21) :
    IsCut (Prof.properPaddedInverse p3Mate) d :=
  p3_cast (Q := fun c => IsCut (Prof.properPaddedInverse c.2) d) (p3_isCut_composite d hd)

theorem p3_isCut_antiT (d : ℕ) (hd : 23 - d = 2 ∨ 23 - d = 3 ∨ 23 - d = 5 ∨ 23 - d = 6 ∨
    23 - d = 8 ∨ 23 - d = 9 ∨ 23 - d = 11 ∨ 23 - d = 12 ∨ 23 - d = 17 ∨ 23 - d = 18 ∨
    23 - d = 20 ∨ 23 - d = 21) (hle : d ≤ 23) :
    IsCut (antiT (Prof.properPaddedInverse p3Mate)) d := by
  have hsp := p3Mate_span
  refine isCut_antiT_of (Prof.properPaddedInverse p3Mate) (by omega) ?_
  have e : Prof.span p3Mate + 1 - d = 23 - d := by rw [p3Mate_span]
  rw [e]
  exact p3_isCut _ hd

theorem p3_large_cases {a l : ℕ} (h : trialLarge 1 p3A (fun _ => cellD) a l) : a = 4 ∧ l = 1 := by
  obtain ⟨i, hi, rfl, rfl⟩ := h
  simp [p3A, cellD_span]

theorem p3_large'_cases {a l : ℕ} (h : p3Large' a l) : a = 2 ∧ l = 1 := by
  obtain ⟨hle, h⟩ := h
  obtain ⟨h1, h2⟩ := p3_large_cases h
  omega

theorem p3_hrefl : ∀ a' l', p3Large' a' l' ↔
    (a' + l' ≤ 7 ∧ trialLarge 1 p3A (fun _ => cellD) (7 - a' - l') l') := fun _ _ => Iff.rfl

/-- **`Lp`**: the layout of the forward reading of the mate. -/
theorem p3_Lp : ReadingLayout (projOp (Prof.span p3Mate) (Prof.properPaddedInverse p3Mate) jtSeries)
    (compN (Prof.properPaddedInverse p3Mate)) 3 1 7 (trialLarge 1 p3A (fun _ => cellD)) := by
  refine readingLayout_self _ (by norm_num) (by norm_num) (by norm_num) (by rw [p3Mate_span])
    p3e_stripHyp.1 ?_ ?_ ?_
  · intro j hj hf
    have hj4 : j ≠ 4 := fun h => hf 4 1 ⟨0, by omega, by simp [p3A], by simp [cellD_span]⟩
      (by omega)
    intro k l hk hl
    have hd : j * 3 + (1 + 1) = 2 ∨ j * 3 + (1 + 1) = 5 ∨ j * 3 + (1 + 1) = 8 ∨
        j * 3 + (1 + 1) = 11 ∨ j * 3 + (1 + 1) = 17 ∨ j * 3 + (1 + 1) = 20 := by omega
    exact ext_cut_of_isCut _ _ (p3_isCut _ (by omega)) k l hk hl
  · intro a l hl
    obtain ⟨rfl, rfl⟩ := p3_large_cases hl
    exact ⟨ext_cut_of_isCut _ _ (p3_isCut 12 (by omega)),
      ext_cut_of_isCut _ _ (p3_isCut 17 (by omega))⟩
  · intro a l hl
    obtain ⟨rfl, rfl⟩ := p3_large_cases hl
    norm_num

/-- **`Lm`**: the layout of the turned reading of the mate. -/
theorem p3_Lm : ReadingLayout (projOp (Prof.span p3Mate)
      (antiT (Prof.properPaddedInverse p3Mate)) jtSeries)
    (compN (antiT (Prof.properPaddedInverse p3Mate))) 3 1 7 p3Large' := by
  refine readingLayout_self _ (by norm_num) (by norm_num) (by norm_num) (by rw [p3Mate_span])
    p3e_stripHyp.2 ?_ ?_ ?_
  · intro j hj hf
    have hj2 : j ≠ 2 := fun h => hf 2 1
      ⟨by omega, ⟨0, by omega, by simp [p3A], by simp [cellD_span]⟩⟩ (by omega)
    intro k l hk hl
    have hd : 23 - (j * 3 + (1 + 1)) = 21 ∨ 23 - (j * 3 + (1 + 1)) = 18 ∨
        23 - (j * 3 + (1 + 1)) = 12 ∨ 23 - (j * 3 + (1 + 1)) = 9 ∨
        23 - (j * 3 + (1 + 1)) = 6 ∨ 23 - (j * 3 + (1 + 1)) = 3 := by omega
    exact ext_cut_of_isCut _ _ (p3_isCut_antiT _ (by omega) (by omega)) k l hk hl
  · intro a l hl
    obtain ⟨rfl, rfl⟩ := p3_large'_cases hl
    exact ⟨ext_cut_of_isCut _ _ (p3_isCut_antiT 6 (by omega) (by omega)),
      ext_cut_of_isCut _ _ (p3_isCut_antiT 11 (by omega) (by omega))⟩
  · intro a l hl
    obtain ⟨rfl, rfl⟩ := p3_large'_cases hl
    norm_num

theorem p3_hlayM : LargeExtremes (projOp (Prof.span p3Mate)
    (antiT (Prof.properPaddedInverse p3Mate)) jtSeries) p3Large' 3 1 := by
  have hsym : LargePosCompsRefl p3Mate p3Large' 3 1 := by
    intro A B hc hs
    obtain ⟨hA, hB⟩ : A = 12 ∧ B = 16 := by
      obtain ⟨i, hi, e1, e2⟩ := p3_kids A B hc hs
      simp [p3A] at e1 e2
      omega
    subst hA; subst hB
    refine ⟨2, 1, ⟨by omega, 0, by omega, by simp [p3A], by simp [cellD_span]⟩, ?_, ?_⟩ <;>
      simp [p3Mate_span]
  exact largeExtremes_projOp_antiT _ (by norm_num) hsym

end SkewRestorationClock.Strip
