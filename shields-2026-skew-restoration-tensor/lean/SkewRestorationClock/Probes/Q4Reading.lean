/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/Q4Reading.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Probes.Q4Coframe
import SkewRestorationClock.Probes.P4Reading
import SkewRestorationClock.Strip.WordsPairP4W2Setting

/-!
# Both readings of the mate of the `p = 4`, `w = 2` pair against its trial

Formalizes `shields-2026-skew-restoration-clock.tex`, «Private return» (`lem:private-return`).

The mate is the composite `markP4W2 ∘ matP4` (span `18`); its component `[4, 10]` of span `6 = p + w` has the
words of `markP4W2 ∘ cell`, so the trial is `markP4W2 ∘ trialOuter 1 4 (1) (cell)`.  `q4_Lp` is the forward
reading (large interval `(1, 1)`), `q4_Lm` the turned reading (large interval `(2, 1)`), from the forward
reading of the half-turn.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Domino
  SkewRestorationClock.Grid PowerSeries

/-- The composite mate. -/
abbrev q4B : Diagram := markP4W2.compose matP4

/-- The half-turn of the composite mate. -/
abbrev q4B' : Diagram := markP4W2.rotate.compose (rotate matP4)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem q4_facts :
    IsConnectedSkew matP4 ∧ span matP4 = 4 ∧ span q4B = 18 ∧ span q4B' = 18 ∧
    (∀ j, j ≤ 6 → wordX q4B (4 + j) = wordX (markP4W2.compose cellD) j ∧
      wordY q4B (4 + j) = wordY (markP4W2.compose cellD) j) ∧
    (∀ j, j ≤ 6 → wordX q4B' (8 + j) = wordX (markP4W2.rotate.compose cellD) j ∧
      wordY q4B' (8 + j) = wordY (markP4W2.rotate.compose cellD) j) ∧
    heightB q4B 2 = 1 ∧ heightB q4B 3 = 1 ∧ heightB q4B 10 = 1 ∧ heightB q4B 14 = 1 ∧
    heightB q4B' 2 = 1 ∧ heightB q4B' 6 = 1 ∧ heightB q4B' 7 = 1 ∧ heightB q4B' 14 = 1 := by
  decide +kernel

theorem q4_B_connected : IsConnectedSkew q4B :=
  markP4W2_legal.isConnectedSkew_compose outers_connected.2.1

theorem q4_B'_connected : IsConnectedSkew q4B' :=
  (MarkedInner.isLegal_rotate markP4W2_legal).isConnectedSkew_compose
    (isConnectedSkew_rotate outers_connected.2.1)

/-- **The forward reading of the mate**: the large interval of the trial is `(1, 1)`. -/
theorem q4_Lp :
    ReadingLayout (projOp (Prof.span (cellProfile q4B).2) (bdL q4B) jtSeries) (compN (bdL q4B)) 4 2 4
      (trialLarge 1 (fun _ => 1) (fun _ => cellD)) := by
  obtain ⟨hA, hsA, hsB, -, hw, -, h2, h3, h10, h14, -⟩ := q4_facts
  have hB := q4_B_connected
  have hT := trialOuter_connected p4_layout
  have hcR : IsConnectedSkew (skewOf [5] []) := p4w2_row_words.1
  have c4 : IsCut (bdL q4B) 4 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h3)
  have c11 : IsCut (bdL q4B) 11 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h10)
  have c3 : IsCut (bdL q4B) 3 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h2)
  have c15 : IsCut (bdL q4B) 15 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h14)
  have hwr : markP4W2.width = 2 := markP4W2_width
  have := readingLayout_of_trial_mate (ω := markP4W2) (r := 1) (N := 5) (Rrow := skewOf [5] [])
    (A := matP4) (p := 4) (M := 4) markP4W2_legal markP4W2_period (by norm_num)
    (by rw [hwr]) p4_layout outers_connected.2.1 hsA hcR (by decide +kernel) (by omega)
    (by decide +kernel) (p4w2_coframe outers_connected.2.1 (by omega))
    (p4w2_coframe hT (by rw [trialOuter_span p4_layout])) ?_ ?_ ?_
  · rw [hwr] at this; exact this
  · intro i hi j hj
    obtain rfl : i = 0 := by omega
    simp only [cellD_span, hwr] at hj
    rw [← wordX_cellProfile hB, ← wordY_cellProfile hB]
    simpa using hw j (by omega)
  · intro i hi
    obtain rfl : i = 0 := by omega
    simp only [cellD_span, hwr]
    exact ⟨c4, c11⟩
  · intro j hj hnl
    have hj1 : j ≠ 1 := fun h => hnl 1 1 ⟨0, by omega, rfl, by simp [cellD_span]⟩ (by subst h; omega)
    simp only [hwr]
    have : j = 0 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl
    · exact c3
    · exact c11
    · exact c15

/-- **The forward reading of the half-turn of the mate**: the large interval is `(2, 1)`. -/
theorem q4_Lp' :
    ReadingLayout (projOp (Prof.span (cellProfile q4B').2) (bdL q4B') jtSeries) (compN (bdL q4B')) 4 2 4
      (trialLarge 1 (fun _ => 2) (fun _ => cellD)) := by
  obtain ⟨hA, hsA, -, hsB', -, hw, -, -, -, -, h2, h6, h7, h14⟩ := q4_facts
  have hB := q4_B'_connected
  have hAr := isConnectedSkew_rotate outers_connected.2.1
  have hT := trialOuter_connected p4_layout'
  have hcR : IsConnectedSkew (rotate (skewOf [5] [])) := p4w2_rot_words.1
  have c8 : IsCut (bdL q4B') 8 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h7)
  have c15 : IsCut (bdL q4B') 15 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h14)
  have c3 : IsCut (bdL q4B') 3 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h2)
  have c7 : IsCut (bdL q4B') 7 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h6)
  have hwr : markP4W2.rotate.width = 2 := by rw [MarkedInner.width_rotate]; exact markP4W2_width
  have hspA : span (rotate matP4) = 4 := by rw [span_rotate]; exact hsA
  have := readingLayout_of_trial_mate (ω := markP4W2.rotate) (r := 1) (N := 5)
    (Rrow := rotate (skewOf [5] [])) (A := rotate matP4) (p := 4) (M := 4)
    (MarkedInner.isLegal_rotate markP4W2_legal)
    (by rw [MarkedInner.period_rotate]; exact markP4W2_period) (by norm_num) (by rw [hwr])
    p4_layout' hAr hspA hcR (by decide +kernel) (by omega) (by decide +kernel)
    (p4w2_coframe_rot hAr (by omega))
    (p4w2_coframe_rot hT (by rw [trialOuter_span p4_layout'])) ?_ ?_ ?_
  · rw [hwr] at this; exact this
  · intro i hi j hj
    obtain rfl : i = 0 := by omega
    simp only [cellD_span, hwr] at hj
    rw [← wordX_cellProfile hB, ← wordY_cellProfile hB]
    simpa using hw j (by omega)
  · intro i hi
    obtain rfl : i = 0 := by omega
    simp only [cellD_span, hwr]
    exact ⟨c8, c15⟩
  · intro j hj hnl
    have hj1 : j ≠ 2 := fun h => hnl 2 1 ⟨0, by omega, rfl, by simp [cellD_span]⟩ (by subst h; omega)
    simp only [hwr]
    have : j = 0 ∨ j = 1 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl
    · exact c3
    · exact c7
    · exact c15

/-- **The turned reading of the mate**: the large interval is `(2, 1)`. -/
theorem q4_Lm :
    ReadingLayout (projOp (Prof.span (cellProfile q4B).2) (antiT (bdL q4B)) jtSeries)
      (compN (antiT (bdL q4B))) 4 2 4 (trialLarge 1 (fun _ => 2) (fun _ => cellD)) := by
  refine readingLayout_antiT_of_rotate q4_B_connected ?_
  have e : rotate q4B = q4B' := (MarkedInner.rotate_compose outers_connected.2.1.2.1 markP4W2).symm
  rw [e]
  exact q4_Lp'

end SkewRestorationClock.Probes
