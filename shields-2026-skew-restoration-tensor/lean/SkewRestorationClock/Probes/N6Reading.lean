/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/N6Reading.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Probes.N6Coframe
import SkewRestorationClock.Probes.P4Reading
import SkewRestorationClock.Probes.Q4Reading
import SkewRestorationClock.Strip.WordsPairP4W2M6

/-!
# Both readings of the mate of the `p = 4`, `w = 2`, `N = 26` pair against its two-child trial

Formalizes `shields-2026-skew-restoration-clock.tex`, «Private return» (`lem:private-return`).

The mate is the composite `markP4W2 ∘ m6MateOuter` (span `26`); its components `[4, 10]`, `[12, 18]` of span
`p + w` have the words of `markP4W2 ∘ cell`, so the trial has two cell children at the coarse positions `1`
and `3`.  `n6_Lp` is the forward reading (large intervals `(1, 1)`, `(3, 1)`), `n6_Lm` the turned reading
(`(4, 1)`, `(2, 1)`), from the forward reading of the half-turn.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Domino
  SkewRestorationClock.Grid PowerSeries

/-- The coarse positions of the two children. -/
def n6A (i : ℕ) : ℕ := if i = 0 then 1 else 3

/-- The coarse positions of the reflected children. -/
def n6A' (i : ℕ) : ℕ := if i = 0 then 2 else 4

theorem n6_layout : TrialLayout 2 6 n6A (fun _ => cellD) where
  pos := by norm_num
  conn := fun _ _ => cellD_connected
  start := fun i hi => by interval_cases i <;> simp [n6A]
  fin := fun i hi => by interval_cases i <;> simp [n6A, cellD_span]
  disj := fun i j hij hj => by
    have hi : i = 0 := by omega
    have hj' : j = 1 := by omega
    subst hi; subst hj'
    simp [n6A, cellD_span]

theorem n6_layout' : TrialLayout 2 6 n6A' (fun _ => cellD) where
  pos := by norm_num
  conn := fun _ _ => cellD_connected
  start := fun i hi => by interval_cases i <;> simp [n6A']
  fin := fun i hi => by interval_cases i <;> simp [n6A', cellD_span]
  disj := fun i j hij hj => by
    have hi : i = 0 := by omega
    have hj' : j = 1 := by omega
    subst hi; subst hj'
    simp [n6A', cellD_span]

/-- The composite mate. -/
abbrev n6B : Diagram := markP4W2.compose m6MateOuter

/-- The half-turn of the composite mate. -/
abbrev n6B' : Diagram := markP4W2.rotate.compose (rotate m6MateOuter)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem n6_facts :
    IsConnectedSkew m6MateOuter ∧ span m6MateOuter = 6 ∧ span n6B = 26 ∧ span n6B' = 26 ∧
    (∀ j, j ≤ 6 → wordX n6B (4 + j) = wordX (markP4W2.compose cellD) j ∧
      wordY n6B (4 + j) = wordY (markP4W2.compose cellD) j) ∧
    (∀ j, j ≤ 6 → wordX n6B (12 + j) = wordX (markP4W2.compose cellD) j ∧
      wordY n6B (12 + j) = wordY (markP4W2.compose cellD) j) ∧
    (∀ j, j ≤ 6 → wordX n6B' (8 + j) = wordX (markP4W2.rotate.compose cellD) j ∧
      wordY n6B' (8 + j) = wordY (markP4W2.rotate.compose cellD) j) ∧
    (∀ j, j ≤ 6 → wordX n6B' (16 + j) = wordX (markP4W2.rotate.compose cellD) j ∧
      wordY n6B' (16 + j) = wordY (markP4W2.rotate.compose cellD) j) ∧
    heightB n6B 2 = 1 ∧ heightB n6B 3 = 1 ∧ heightB n6B 10 = 1 ∧ heightB n6B 11 = 1 ∧
    heightB n6B 18 = 1 ∧ heightB n6B 22 = 1 ∧
    heightB n6B' 2 = 1 ∧ heightB n6B' 6 = 1 ∧ heightB n6B' 7 = 1 ∧ heightB n6B' 14 = 1 ∧
    heightB n6B' 15 = 1 ∧ heightB n6B' 22 = 1 := by
  decide +kernel

theorem n6_B_connected : IsConnectedSkew n6B :=
  markP4W2_legal.isConnectedSkew_compose (by decide +kernel)

theorem n6_B'_connected : IsConnectedSkew n6B' :=
  (MarkedInner.isLegal_rotate markP4W2_legal).isConnectedSkew_compose
    (isConnectedSkew_rotate (by decide +kernel))

/-- **The forward reading of the mate**: the large intervals of the trial are `(1, 1)`, `(3, 1)`. -/
theorem n6_Lp :
    ReadingLayout (projOp (Prof.span (cellProfile n6B).2) (bdL n6B) jtSeries) (compN (bdL n6B)) 4 2 6
      (trialLarge 2 n6A (fun _ => cellD)) := by
  obtain ⟨hA, hsA, hsB, -, hw1, hw2, -, -, h2, h3, h10, h11, h18, h22, -⟩ := n6_facts
  have hB := n6_B_connected
  have hT := trialOuter_connected n6_layout
  have hcR : IsConnectedSkew (skewOf [7] []) := (n6_row_words).1
  have c3 : IsCut (bdL n6B) 3 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h2)
  have c4 : IsCut (bdL n6B) 4 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h3)
  have c11 : IsCut (bdL n6B) 11 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h10)
  have c12 : IsCut (bdL n6B) 12 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h11)
  have c19 : IsCut (bdL n6B) 19 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h18)
  have c23 : IsCut (bdL n6B) 23 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h22)
  have hwr : markP4W2.width = 2 := markP4W2_width
  have := readingLayout_of_trial_mate (ω := markP4W2) (r := 2) (N := 7) (Rrow := skewOf [7] [])
    (A := m6MateOuter) (p := 4) (M := 6) markP4W2_legal markP4W2_period (by norm_num)
    (by rw [hwr]) n6_layout hA hsA hcR (by decide +kernel) (by omega)
    (by decide +kernel) (n6_coframe hA (by omega))
    (n6_coframe hT (by rw [trialOuter_span n6_layout])) ?_ ?_ ?_
  · rw [hwr] at this; exact this
  · intro i hi j hj
    simp only [cellD_span, hwr] at hj
    rw [← wordX_cellProfile hB, ← wordY_cellProfile hB]
    interval_cases i
    · simpa [n6A] using hw1 j (by omega)
    · simpa [n6A] using hw2 j (by omega)
  · intro i hi
    simp only [cellD_span, hwr]
    interval_cases i
    · exact ⟨by simpa [n6A] using c4, by simpa [n6A] using c11⟩
    · exact ⟨by simpa [n6A] using c12, by simpa [n6A] using c19⟩
  · intro j hj hnl
    have hj1 : j ≠ 1 := fun h => hnl 1 1 ⟨0, by omega, by simp [n6A], by simp [cellD_span]⟩
      (by subst h; omega)
    have hj3 : j ≠ 3 := fun h => hnl 3 1 ⟨1, by omega, by simp [n6A], by simp [cellD_span]⟩
      (by subst h; omega)
    simp only [hwr]
    have : j = 0 ∨ j = 2 ∨ j = 4 ∨ j = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact c3
    · exact c11
    · exact c19
    · exact c23

/-- **The forward reading of the half-turn of the mate**: the large intervals are `(2, 1)`, `(4, 1)`. -/
theorem n6_Lp' :
    ReadingLayout (projOp (Prof.span (cellProfile n6B').2) (bdL n6B') jtSeries) (compN (bdL n6B'))
      4 2 6 (trialLarge 2 n6A' (fun _ => cellD)) := by
  obtain ⟨hA, hsA, -, hsB', -, -, hw1, hw2, -, -, -, -, -, -, h2, h6, h7, h14, h15, h22⟩ := n6_facts
  have hB := n6_B'_connected
  have hAr := isConnectedSkew_rotate hA
  have hT := trialOuter_connected n6_layout'
  have hcR : IsConnectedSkew (rotate (skewOf [7] [])) := (n6_rot_words).1
  have c3 : IsCut (bdL n6B') 3 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h2)
  have c7 : IsCut (bdL n6B') 7 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h6)
  have c8 : IsCut (bdL n6B') 8 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h7)
  have c15 : IsCut (bdL n6B') 15 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h14)
  have c16 : IsCut (bdL n6B') 16 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h15)
  have c23 : IsCut (bdL n6B') 23 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h22)
  have hwr : markP4W2.rotate.width = 2 := by rw [MarkedInner.width_rotate]; exact markP4W2_width
  have hspA : span (rotate m6MateOuter) = 6 := by rw [span_rotate]; exact hsA
  have := readingLayout_of_trial_mate (ω := markP4W2.rotate) (r := 2) (N := 7)
    (Rrow := rotate (skewOf [7] [])) (A := rotate m6MateOuter) (p := 4) (M := 6)
    (MarkedInner.isLegal_rotate markP4W2_legal)
    (by rw [MarkedInner.period_rotate]; exact markP4W2_period) (by norm_num) (by rw [hwr])
    n6_layout' hAr hspA hcR (by decide +kernel) (by omega) (by decide +kernel)
    (n6_coframe_rot hAr (by omega))
    (n6_coframe_rot hT (by rw [trialOuter_span n6_layout'])) ?_ ?_ ?_
  · rw [hwr] at this; exact this
  · intro i hi j hj
    simp only [cellD_span, hwr] at hj
    rw [← wordX_cellProfile hB, ← wordY_cellProfile hB]
    interval_cases i
    · simpa [n6A'] using hw1 j (by omega)
    · simpa [n6A'] using hw2 j (by omega)
  · intro i hi
    simp only [cellD_span, hwr]
    interval_cases i
    · exact ⟨by simpa [n6A'] using c8, by simpa [n6A'] using c15⟩
    · exact ⟨by simpa [n6A'] using c16, by simpa [n6A'] using c23⟩
  · intro j hj hnl
    have hj1 : j ≠ 2 := fun h => hnl 2 1 ⟨0, by omega, by simp [n6A'], by simp [cellD_span]⟩
      (by subst h; omega)
    have hj3 : j ≠ 4 := fun h => hnl 4 1 ⟨1, by omega, by simp [n6A'], by simp [cellD_span]⟩
      (by subst h; omega)
    simp only [hwr]
    have : j = 0 ∨ j = 1 ∨ j = 3 ∨ j = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact c3
    · exact c7
    · exact c15
    · exact c23

/-- **The turned reading of the mate**. -/
theorem n6_Lm :
    ReadingLayout (projOp (Prof.span (cellProfile n6B).2) (antiT (bdL n6B)) jtSeries)
      (compN (antiT (bdL n6B))) 4 2 6 (trialLarge 2 n6A' (fun _ => cellD)) := by
  refine readingLayout_antiT_of_rotate n6_B_connected ?_
  have e : rotate n6B = n6B' := (MarkedInner.rotate_compose (by decide +kernel : IsConnectedSkew m6MateOuter).2.1 markP4W2).symm
  rw [e]
  exact n6_Lp'

end SkewRestorationClock.Probes
