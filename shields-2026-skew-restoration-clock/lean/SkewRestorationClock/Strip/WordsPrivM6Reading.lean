/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Strip.WordsPrivM6Src
import SkewRestorationClock.Strip.WordsPrivM6Eng
import SkewRestorationClock.Probes.ReadingSelf
import SkewRestorationClock.Probes.TrialLayout4

/-!
# The reading layouts of the mate at the `p = 4`, `w = 1`, `N = 25` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`).

The proper board of `m6Mate` is cut at `d` when the composite `markP4W1 ∘ m6MateOuter` has
closed-word height `1` at `d - 1`; this holds at `d ∈ {2, 4, 10, 12, 18, 20, 22, 24}`: the free
windows `4 j + 2` (`j ∈ {0, 2, 4, 5}`), the ends `4`, `12`, `10`, `18` of the two large intervals,
and the reflections `26 - d` of the cuts of the turned layout.  With `StripHyp` (`m6e_stripHyp`) and
`readingLayout_self`: `m6_Lp` for the forward reading (large
`trialLarge 2 m6A (fun _ => cellD)`), `m6_Lm` for the turned reading (large `m6Large'`),
`m6_hlayM`, `m6_hrefl`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Grid
  SkewRestorationClock.Probes PowerSeries

theorem m6_cut_heights : ∀ d < 26, (d = 2 ∨ d = 4 ∨ d = 10 ∨ d = 12 ∨ d = 18 ∨ d = 20 ∨
    d = 22 ∨ d = 24) → heightB (markP4W1.compose m6MateOuter) (d - 1) = 1 := by
  decide +kernel

theorem m6_isCut_composite (d : ℕ) (hd : d = 2 ∨ d = 4 ∨ d = 10 ∨ d = 12 ∨ d = 18 ∨ d = 20 ∨
    d = 22 ∨ d = 24) :
    IsCut (Prof.properPaddedInverse (cellProfile (markP4W1.compose m6MateOuter)).2) d := by
  have hC := markP4W1_legal.isConnectedSkew_compose m6_outers.2.1
  have hs : span (markP4W1.compose m6MateOuter) = 25 := by
    rw [span_compose_nat markP4W1_legal markP4W1_period m6_outers.2.1, m6_outers.2.2.2,
      markP4W1_width]
  have hsp : Prof.span (cellProfile (markP4W1.compose m6MateOuter)).2 = 25 := by
    rw [Domino.span_cellProfile hC]; exact hs
  refine isCut_properPadded_generic _ (by omega) (by omega) ?_
  rw [Domino.heightB_cellProfile hC (by rw [hs]; omega)]
  exact m6_cut_heights d (by omega) hd

theorem m6_isCut (d : ℕ) (hd : d = 2 ∨ d = 4 ∨ d = 10 ∨ d = 12 ∨ d = 18 ∨ d = 20 ∨
    d = 22 ∨ d = 24) : IsCut (Prof.properPaddedInverse m6Mate) d :=
  m6_cast (Q := fun c => IsCut (Prof.properPaddedInverse c.2) d) (m6_isCut_composite d hd)

theorem m6_isCut_antiT (d : ℕ) (hd : 26 - d = 2 ∨ 26 - d = 4 ∨ 26 - d = 10 ∨ 26 - d = 12 ∨
    26 - d = 18 ∨ 26 - d = 20 ∨ 26 - d = 22 ∨ 26 - d = 24) (hle : d ≤ 26) :
    IsCut (antiT (Prof.properPaddedInverse m6Mate)) d := by
  have hsp := m6Mate_span
  refine isCut_antiT_of (Prof.properPaddedInverse m6Mate) (by omega) ?_
  have e : Prof.span m6Mate + 1 - d = 26 - d := by rw [m6Mate_span]
  rw [e]
  exact m6_isCut _ hd

theorem m6_large_cases {a l : ℕ} (h : trialLarge 2 m6A (fun _ => cellD) a l) :
    (a = 1 ∧ l = 1) ∨ (a = 3 ∧ l = 1) := by
  obtain ⟨i, hi, rfl, rfl⟩ := h
  interval_cases i <;> simp [m6A, cellD_span]

theorem m6_large'_cases {a l : ℕ} (h : m6Large' a l) : (a = 4 ∧ l = 1) ∨ (a = 2 ∧ l = 1) := by
  obtain ⟨hle, h⟩ := h
  rcases m6_large_cases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; omega
  · right; omega

theorem m6_hrefl : ∀ a' l', m6Large' a' l' ↔
    (a' + l' ≤ 6 ∧ trialLarge 2 m6A (fun _ => cellD) (6 - a' - l') l') := fun _ _ => Iff.rfl

/-- **`Lp`**: the layout of the forward reading of the mate. -/
theorem m6_Lp : ReadingLayout (projOp (Prof.span m6Mate) (Prof.properPaddedInverse m6Mate) jtSeries)
    (compN (Prof.properPaddedInverse m6Mate)) 4 1 6 (trialLarge 2 m6A (fun _ => cellD)) := by
  refine readingLayout_self _ (by norm_num) (by norm_num) (by norm_num) (by rw [m6Mate_span])
    m6e_stripHyp.1 ?_ ?_ ?_
  · intro j hj hf
    have hj1 : j ≠ 1 := fun h => hf 1 1 ⟨0, by omega, by simp [m6A], by simp [cellD_span]⟩
      (by omega)
    have hj3 : j ≠ 3 := fun h => hf 3 1 ⟨1, by omega, by simp [m6A], by simp [cellD_span]⟩
      (by omega)
    intro k l hk hl
    have hd : j * 4 + (1 + 1) = 2 ∨ j * 4 + (1 + 1) = 10 ∨ j * 4 + (1 + 1) = 18 ∨
        j * 4 + (1 + 1) = 22 := by omega
    exact ext_cut_of_isCut _ _ (m6_isCut _ (by omega)) k l hk hl
  · intro a l hl
    rcases m6_large_cases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ext_cut_of_isCut _ _ (m6_isCut 4 (by omega)),
        ext_cut_of_isCut _ _ (m6_isCut 10 (by omega))⟩
    · exact ⟨ext_cut_of_isCut _ _ (m6_isCut 12 (by omega)),
        ext_cut_of_isCut _ _ (m6_isCut 18 (by omega))⟩
  · intro a l hl
    rcases m6_large_cases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num

/-- **`Lm`**: the layout of the turned reading of the mate. -/
theorem m6_Lm : ReadingLayout (projOp (Prof.span m6Mate)
      (antiT (Prof.properPaddedInverse m6Mate)) jtSeries)
    (compN (antiT (Prof.properPaddedInverse m6Mate))) 4 1 6 m6Large' := by
  refine readingLayout_self _ (by norm_num) (by norm_num) (by norm_num) (by rw [m6Mate_span])
    m6e_stripHyp.2 ?_ ?_ ?_
  · intro j hj hf
    have hj2 : j ≠ 2 := fun h => hf 2 1
      ⟨by omega, ⟨1, by omega, by simp [m6A], by simp [cellD_span]⟩⟩ (by omega)
    have hj4 : j ≠ 4 := fun h => hf 4 1
      ⟨by omega, ⟨0, by omega, by simp [m6A], by simp [cellD_span]⟩⟩ (by omega)
    intro k l hk hl
    have hd : 26 - (j * 4 + (1 + 1)) = 24 ∨ 26 - (j * 4 + (1 + 1)) = 20 ∨
        26 - (j * 4 + (1 + 1)) = 12 ∨ 26 - (j * 4 + (1 + 1)) = 4 := by omega
    exact ext_cut_of_isCut _ _ (m6_isCut_antiT _ (by omega) (by omega)) k l hk hl
  · intro a l hl
    rcases m6_large'_cases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ext_cut_of_isCut _ _ (m6_isCut_antiT 16 (by omega) (by omega)),
        ext_cut_of_isCut _ _ (m6_isCut_antiT 22 (by omega) (by omega))⟩
    · exact ⟨ext_cut_of_isCut _ _ (m6_isCut_antiT 8 (by omega) (by omega)),
        ext_cut_of_isCut _ _ (m6_isCut_antiT 14 (by omega) (by omega))⟩
  · intro a l hl
    rcases m6_large'_cases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num

theorem m6_hlayM : LargeExtremes (projOp (Prof.span m6Mate)
    (antiT (Prof.properPaddedInverse m6Mate)) jtSeries) m6Large' 4 1 := by
  have hsym : LargePosCompsRefl m6Mate m6Large' 4 1 := by
    intro A B hc hs
    obtain ⟨i, hi, e1, e2⟩ := m6_kids A B hc hs
    interval_cases i
    · simp [m6A] at e1 e2
      subst e1; subst e2
      refine ⟨4, 1, ⟨by omega, 0, by omega, by simp [m6A], by simp [cellD_span]⟩, ?_, ?_⟩ <;>
        simp [m6Mate_span]
    · simp [m6A] at e1 e2
      subst e1; subst e2
      refine ⟨2, 1, ⟨by omega, 1, by omega, by simp [m6A], by simp [cellD_span]⟩, ?_, ?_⟩ <;>
        simp [m6Mate_span]
  exact largeExtremes_projOp_antiT _ (by norm_num) hsym

end SkewRestorationClock.Strip
