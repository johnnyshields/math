/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/N20Reading.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Probes.N20Coframe
import SkewRestorationClock.Probes.P4Reading
import SkewRestorationClock.Probes.Wp1Engine
import SkewRestorationClock.Strip.WordsPairN20

/-!
# Both readings of the mate of the `N = 20` pair (`p = 3`, `w = 2`) against its two-child trial

Formalizes `shields-2026-skew-restoration-clock.tex`, «Private return» (`lem:private-return`).

The mate is the composite `pairMark' ∘ matOuter` (span `20`, `M = 6`); its components `[6, 11]`, `[12, 17]` of
span `p + w` have the words of `pairMark' ∘ cell`, so the trial has two cell children at the coarse positions `2`
and `4`.  Here `w = p - 1`: the private window is empty, and the readings come from the `w + 1 ≤ p` form of the
engine.  `pr_Lp` is the forward reading (large `(2, 1)`, `(4, 1)`), `pr_Lm` the turned reading (`(3, 1)`,
`(1, 1)`).

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Domino
  SkewRestorationClock.Grid SkewRestorationClock.Cell PowerSeries

/-- The coarse positions of the two children. -/
def prA (i : ℕ) : ℕ := if i = 0 then 2 else 4

/-- The coarse positions of the reflected children. -/
def prA' (i : ℕ) : ℕ := if i = 0 then 1 else 3

theorem pr_layout : TrialLayout 2 6 prA (fun _ => cellD) where
  pos := by norm_num
  conn := fun _ _ => cellD_connected
  start := fun i hi => by interval_cases i <;> simp [prA]
  fin := fun i hi => by interval_cases i <;> simp [prA, cellD_span]
  disj := fun i j hij hj => by
    have hi : i = 0 := by omega
    have hj' : j = 1 := by omega
    subst hi; subst hj'
    simp [prA, cellD_span]

theorem pr_layout' : TrialLayout 2 6 prA' (fun _ => cellD) where
  pos := by norm_num
  conn := fun _ _ => cellD_connected
  start := fun i hi => by interval_cases i <;> simp [prA']
  fin := fun i hi => by interval_cases i <;> simp [prA', cellD_span]
  disj := fun i j hij hj => by
    have hi : i = 0 := by omega
    have hj' : j = 1 := by omega
    subst hi; subst hj'
    simp [prA', cellD_span]

/-- The composite mate. -/
abbrev prB : Diagram := pairMark'.compose matOuter

/-- The half-turn of the composite mate. -/
abbrev prB' : Diagram := pairMark'.rotate.compose (rotate matOuter)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem pr_facts :
    IsConnectedSkew matOuter ∧ span matOuter = 6 ∧ span prB = 20 ∧ span prB' = 20 ∧
    (∀ j, j ≤ 5 → wordX prB (6 + j) = wordX (pairMark'.compose cellD) j ∧
      wordY prB (6 + j) = wordY (pairMark'.compose cellD) j) ∧
    (∀ j, j ≤ 5 → wordX prB (12 + j) = wordX (pairMark'.compose cellD) j ∧
      wordY prB (12 + j) = wordY (pairMark'.compose cellD) j) ∧
    (∀ j, j ≤ 5 → wordX prB' (3 + j) = wordX (pairMark'.rotate.compose cellD) j ∧
      wordY prB' (3 + j) = wordY (pairMark'.rotate.compose cellD) j) ∧
    (∀ j, j ≤ 5 → wordX prB' (9 + j) = wordX (pairMark'.rotate.compose cellD) j ∧
      wordY prB' (9 + j) = wordY (pairMark'.rotate.compose cellD) j) ∧
    heightB prB 2 = 1 ∧ heightB prB 5 = 1 ∧ heightB prB 11 = 1 ∧ heightB prB 17 = 1 ∧
    heightB prB' 2 = 1 ∧ heightB prB' 8 = 1 ∧ heightB prB' 14 = 1 ∧ heightB prB' 17 = 1 := by
  decide +kernel

theorem pr_B_connected : IsConnectedSkew prB :=
  pairMark'_legal.isConnectedSkew_compose matOuter_connected

theorem pr_B'_connected : IsConnectedSkew prB' :=
  (MarkedInner.isLegal_rotate pairMark'_legal).isConnectedSkew_compose
    (isConnectedSkew_rotate matOuter_connected)

/-- **The forward reading of the mate**: the large intervals of the trial are `(2, 1)`, `(4, 1)`. -/
theorem pr_Lp :
    ReadingLayout (projOp (Prof.span (cellProfile prB).2) (bdL prB) jtSeries) (compN (bdL prB)) 3 2 6
      (trialLarge 2 prA (fun _ => cellD)) := by
  obtain ⟨hA, hsA, hsB, -, hw1, hw2, -, -, h2, h5, h11, h17, -⟩ := pr_facts
  have hB := pr_B_connected
  have hT := trialOuter_connected pr_layout
  have hcR : IsConnectedSkew (skewOf [7] []) := (pair_row_words).1
  have c3 : IsCut (bdL prB) 3 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h2)
  have c6 : IsCut (bdL prB) 6 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h5)
  have c12 : IsCut (bdL prB) 12 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h11)
  have c18 : IsCut (bdL prB) 18 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h17)
  have hwr : pairMark'.width = 2 := pairMark'_width
  have := readingLayout_of_trial_mate_wp1 (ω := pairMark') (r := 2) (N := 7)
    (Rrow := skewOf [7] []) (A := matOuter) (p := 3) (M := 6) pairMark'_legal pairMark'_period
    (by norm_num) (by rw [hwr]) pr_layout hA hsA hcR (by decide +kernel) (by omega)
    (by decide +kernel) (pair_coframe hA (by omega))
    (pair_coframe hT (by rw [trialOuter_span pr_layout])) ?_ ?_ ?_
  · rw [hwr] at this; exact this
  · intro i hi j hj
    simp only [cellD_span, hwr] at hj
    rw [← wordX_cellProfile hB, ← wordY_cellProfile hB]
    interval_cases i
    · simpa [prA] using hw1 j (by omega)
    · simpa [prA] using hw2 j (by omega)
  · intro i hi
    simp only [cellD_span, hwr]
    interval_cases i
    · exact ⟨by simpa [prA] using c6, by simpa [prA] using c12⟩
    · exact ⟨by simpa [prA] using c12, by simpa [prA] using c18⟩
  · intro j hj hnl
    have hj1 : j ≠ 2 := fun h => hnl 2 1 ⟨0, by omega, by simp [prA], by simp [cellD_span]⟩
      (by subst h; omega)
    have hj3 : j ≠ 4 := fun h => hnl 4 1 ⟨1, by omega, by simp [prA], by simp [cellD_span]⟩
      (by subst h; omega)
    simp only [hwr]
    have : j = 0 ∨ j = 1 ∨ j = 3 ∨ j = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact c3
    · exact c6
    · exact c12
    · exact c18

/-- **The forward reading of the half-turn of the mate**: the large intervals are `(1, 1)`, `(3, 1)`. -/
theorem pr_Lp' :
    ReadingLayout (projOp (Prof.span (cellProfile prB').2) (bdL prB') jtSeries) (compN (bdL prB'))
      3 2 6 (trialLarge 2 prA' (fun _ => cellD)) := by
  obtain ⟨hA, hsA, -, hsB', -, -, hw1, hw2, -, -, -, -, h2, h8, h14, h17⟩ := pr_facts
  have hB := pr_B'_connected
  have hAr := isConnectedSkew_rotate hA
  have hT := trialOuter_connected pr_layout'
  have hcR : IsConnectedSkew (rotate (skewOf [7] [])) := (pair_row_words).2.1
  have c3 : IsCut (bdL prB') 3 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h2)
  have c9 : IsCut (bdL prB') 9 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h8)
  have c15 : IsCut (bdL prB') 15 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h14)
  have c18 : IsCut (bdL prB') 18 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h17)
  have hwr : pairMark'.rotate.width = 2 := by rw [MarkedInner.width_rotate]; exact pairMark'_width
  have hspA : span (rotate matOuter) = 6 := by rw [span_rotate]; exact hsA
  have := readingLayout_of_trial_mate_wp1 (ω := pairMark'.rotate) (r := 2) (N := 7)
    (Rrow := rotate (skewOf [7] [])) (A := rotate matOuter) (p := 3) (M := 6)
    (MarkedInner.isLegal_rotate pairMark'_legal)
    (by rw [MarkedInner.period_rotate]; exact pairMark'_period) (by norm_num) (by rw [hwr])
    pr_layout' hAr hspA hcR (by decide +kernel) (by omega) (by decide +kernel)
    (pair_coframe_rot hAr (by omega))
    (pair_coframe_rot hT (by rw [trialOuter_span pr_layout'])) ?_ ?_ ?_
  · rw [hwr] at this; exact this
  · intro i hi j hj
    simp only [cellD_span, hwr] at hj
    rw [← wordX_cellProfile hB, ← wordY_cellProfile hB]
    interval_cases i
    · simpa [prA'] using hw1 j (by omega)
    · simpa [prA'] using hw2 j (by omega)
  · intro i hi
    simp only [cellD_span, hwr]
    interval_cases i
    · exact ⟨by simpa [prA'] using c3, by simpa [prA'] using c9⟩
    · exact ⟨by simpa [prA'] using c9, by simpa [prA'] using c15⟩
  · intro j hj hnl
    have hj1 : j ≠ 1 := fun h => hnl 1 1 ⟨0, by omega, by simp [prA'], by simp [cellD_span]⟩
      (by subst h; omega)
    have hj3 : j ≠ 3 := fun h => hnl 3 1 ⟨1, by omega, by simp [prA'], by simp [cellD_span]⟩
      (by subst h; omega)
    simp only [hwr]
    have : j = 0 ∨ j = 2 ∨ j = 4 ∨ j = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact c3
    · exact c9
    · exact c15
    · exact c18

/-- **The turned reading of the mate**. -/
theorem pr_Lm :
    ReadingLayout (projOp (Prof.span (cellProfile prB).2) (antiT (bdL prB)) jtSeries)
      (compN (antiT (bdL prB))) 3 2 6 (trialLarge 2 prA' (fun _ => cellD)) := by
  refine readingLayout_antiT_of_rotate pr_B_connected ?_
  have e : rotate prB = prB' := (MarkedInner.rotate_compose matOuter_connected.2.1 pairMark').symm
  rw [e]
  exact pr_Lp'

end SkewRestorationClock.Probes
