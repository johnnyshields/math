/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Probes.W0Data
import SkewRestorationClock.Probes.P4Final

/-!
# Both readings of the width-zero mate against its trial

Formalizes `shields-2026-skew-restoration-clock.tex`, «Private return» (`lem:private-return`), at `w = 0`.

The mate `w0B = w0Mark ∘ matP4` (span `8`, `M = 4`, `p = 2`) has the large component `[2, 4]` of span `p`, with the
words of `w0Mark ∘ cell`; the trial has the child `(1, 1)`.  `w0_Lp` is the forward reading, `w0_Lm` the turned one
(reflected child `(2, 1)`).

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Domino
  SkewRestorationClock.Grid PowerSeries

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem w0_facts :
    IsConnectedSkew matP4 ∧ IsConnectedSkew srcP4 ∧ span matP4 = 4 ∧ span srcP4 = 4 ∧
    span w0B = 8 ∧ span w0B' = 8 ∧ span w0S = 8 ∧
    (∀ j, j ≤ 2 → wordX w0B (2 + j) = wordX (w0Mark.compose cellD) j ∧
      wordY w0B (2 + j) = wordY (w0Mark.compose cellD) j) ∧
    (∀ j, j ≤ 2 → wordX w0B' (4 + j) = wordX (w0Mark.rotate.compose cellD) j ∧
      wordY w0B' (4 + j) = wordY (w0Mark.rotate.compose cellD) j) ∧
    heightB w0B 0 = 1 ∧ heightB w0B 1 = 1 ∧ heightB w0B 4 = 1 ∧ heightB w0B 6 = 1 ∧
    heightB w0B' 0 = 1 ∧ heightB w0B' 2 = 1 ∧ heightB w0B' 3 = 1 ∧ heightB w0B' 6 = 1 ∧
    heightB srcP4 0 = 1 ∧ heightB srcP4 3 = 1 ∧ heightB matP4 0 = 1 ∧ heightB matP4 3 = 1 := by
  decide +kernel

theorem w0_B_connected : IsConnectedSkew w0B :=
  w0Mark_legal.isConnectedSkew_compose w0_facts.1

theorem w0_B'_connected : IsConnectedSkew w0B' :=
  (MarkedInner.isLegal_rotate w0Mark_legal).isConnectedSkew_compose
    (isConnectedSkew_rotate w0_facts.1)

/-- **The forward reading of the width-zero mate**: the large interval of the trial is `(1, 1)`. -/
theorem w0_Lp :
    ReadingLayout (projOp (Prof.span (cellProfile w0B).2) (bdL w0B) jtSeries) (compN (bdL w0B)) 2 0 4
      (trialLarge 1 (fun _ => 1) (fun _ => cellD)) := by
  obtain ⟨hA, -, hsA, -, hsB, -, -, hw, -, h0, h1, h4, h6, -⟩ := w0_facts
  have hB := w0_B_connected
  have hT := trialOuter_connected p4_layout
  have hTs := trialOuter_span p4_layout
  have hcR : IsConnectedSkew (skewOf [4] []) := w0_row_words.1
  have c1 : IsCut (bdL w0B) 1 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h0)
  have c2 : IsCut (bdL w0B) 2 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h1)
  have c5 : IsCut (bdL w0B) 5 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h4)
  have c7 : IsCut (bdL w0B) 7 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h6)
  have hwr : w0Mark.width = 0 := w0Mark_width
  have := readingLayout_of_trial_mate (ω := w0Mark) (r := 1) (N := 4) (Rrow := skewOf [4] [])
    (A := matP4) (p := 2) (M := 4) w0Mark_legal w0Mark_period (by norm_num)
    (by rw [hwr]) p4_layout hA hsA hcR w0_row_words.2.2.2.2.1 (by omega)
    w0_row_words.2.2.2.2.2.1 w0_coframe w0_coframe ?_ ?_ ?_
  · rw [hwr] at this; exact this
  · intro i hi j hj
    obtain rfl : i = 0 := by omega
    simp only [cellD_span, hwr] at hj
    rw [← wordX_cellProfile hB, ← wordY_cellProfile hB]
    simpa using hw j (by omega)
  · intro i hi
    obtain rfl : i = 0 := by omega
    simp only [cellD_span, hwr]
    exact ⟨c2, c5⟩
  · intro j hj hnl
    have hj1 : j ≠ 1 := fun h => hnl 1 1 ⟨0, by omega, rfl, by simp [cellD_span]⟩ (by subst h; omega)
    simp only [hwr]
    have : j = 0 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl
    · exact c1
    · exact c5
    · exact c7

/-- **The forward reading of the half-turn of the mate**: the large interval is `(2, 1)`. -/
theorem w0_Lp' :
    ReadingLayout (projOp (Prof.span (cellProfile w0B').2) (bdL w0B') jtSeries) (compN (bdL w0B'))
      2 0 4 (trialLarge 1 (fun _ => 2) (fun _ => cellD)) := by
  obtain ⟨hA, -, hsA, -, -, hsB', -, -, hw, -, -, -, -, h0, h2, h3, h6, -⟩ := w0_facts
  have hB := w0_B'_connected
  have hAr := isConnectedSkew_rotate hA
  have hT := trialOuter_connected p4_layout'
  have c1 : IsCut (bdL w0B') 1 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h0)
  have c3 : IsCut (bdL w0B') 3 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h2)
  have c4 : IsCut (bdL w0B') 4 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h3)
  have c7 : IsCut (bdL w0B') 7 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h6)
  have hwr : w0Mark.rotate.width = 0 := by rw [MarkedInner.width_rotate]; exact w0Mark_width
  have hspA : span (rotate matP4) = 4 := by rw [span_rotate]; exact hsA
  have := readingLayout_of_trial_mate (ω := w0Mark.rotate) (r := 1) (N := 4)
    (Rrow := rotate (skewOf [4] [])) (A := rotate matP4) (p := 2) (M := 4)
    (MarkedInner.isLegal_rotate w0Mark_legal)
    (by rw [MarkedInner.period_rotate]; exact w0Mark_period) (by norm_num) (by rw [hwr])
    p4_layout' hAr hspA w0_row_words.2.1 (by rw [span_rotate]; exact w0_row_words.2.2.2.2.1) (by omega)
    (wordY_rotate_row w0_row_words.1 w0_row_words.2.2.2.2.1 w0_row_words.2.2.2.2.2.1)
    w0_coframe_rot w0_coframe_rot ?_ ?_ ?_
  · rw [hwr] at this; exact this
  · intro i hi j hj
    obtain rfl : i = 0 := by omega
    simp only [cellD_span, hwr] at hj
    rw [← wordX_cellProfile hB, ← wordY_cellProfile hB]
    simpa using hw j (by omega)
  · intro i hi
    obtain rfl : i = 0 := by omega
    simp only [cellD_span, hwr]
    exact ⟨c4, c7⟩
  · intro j hj hnl
    have hj1 : j ≠ 2 := fun h => hnl 2 1 ⟨0, by omega, rfl, by simp [cellD_span]⟩ (by subst h; omega)
    simp only [hwr]
    have : j = 0 ∨ j = 1 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl
    · exact c1
    · exact c3
    · exact c7

/-- **The turned reading of the width-zero mate**: the large interval is `(2, 1)`. -/
theorem w0_Lm :
    ReadingLayout (projOp (Prof.span (cellProfile w0B).2) (antiT (bdL w0B)) jtSeries)
      (compN (antiT (bdL w0B))) 2 0 4 (trialLarge 1 (fun _ => 2) (fun _ => cellD)) := by
  refine readingLayout_antiT_of_rotate w0_B_connected ?_
  have e : rotate w0B = w0B' := (MarkedInner.rotate_compose w0_facts.1.2.1 w0Mark).symm
  rw [e]
  exact w0_Lp'

end SkewRestorationClock.Probes
