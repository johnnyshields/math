/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/P4FlipReading.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Probes.P4Final
import SkewRestorationClock.Strip.WordsPairP4Flip

/-!
# Both readings of the flipped mate of the `p = 4`, `w = 1` pair against its trial

Formalizes `shields-2026-skew-restoration-clock.tex`, «Private return» (`lem:private-return`).

With the roles exchanged the mate is `p4Src = p4Mark' ∘ p4OuterS`, whose component `[8, 13]` of span `5` has the words
of `p4Mark' ∘ cell`; the trial has its child at the coarse position `2`.  `pf_Lp` is the forward reading (large
interval `(2, 1)`), `pf_Lm` the turned reading (`(1, 1)`).

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Domino
  SkewRestorationClock.Grid SkewRestorationClock.Cell PowerSeries

/-- The composite flipped mate. -/
abbrev pfB : Diagram := p4Mark'.compose p4OuterS

/-- The half-turn of the flipped mate. -/
abbrev pfB' : Diagram := p4Mark'.rotate.compose (rotate p4OuterS)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem pf_facts :
    IsConnectedSkew p4OuterS ∧ span p4OuterS = 4 ∧ span pfB = 17 ∧ span pfB' = 17 ∧
    (∀ j, j ≤ 5 → wordX pfB (8 + j) = wordX (p4Mark'.compose cellD) j ∧
      wordY pfB (8 + j) = wordY (p4Mark'.compose cellD) j) ∧
    (∀ j, j ≤ 5 → wordX pfB' (4 + j) = wordX (p4Mark'.rotate.compose cellD) j ∧
      wordY pfB' (4 + j) = wordY (p4Mark'.rotate.compose cellD) j) ∧
    heightB pfB 1 = 1 ∧ heightB pfB 5 = 1 ∧ heightB pfB 7 = 1 ∧ heightB pfB 13 = 1 ∧
    heightB pfB' 1 = 1 ∧ heightB pfB' 3 = 1 ∧ heightB pfB' 9 = 1 ∧ heightB pfB' 13 = 1 := by
  decide +kernel

theorem pf_B_connected : IsConnectedSkew pfB :=
  p4Mark'_legal.isConnectedSkew_compose p4OuterS_connected

theorem pf_B'_connected : IsConnectedSkew pfB' :=
  (MarkedInner.isLegal_rotate p4Mark'_legal).isConnectedSkew_compose
    (isConnectedSkew_rotate p4OuterS_connected)

/-- **The forward reading of the flipped mate**: the large interval of the trial is `(2, 1)`. -/
theorem pf_Lp :
    ReadingLayout (projOp (Prof.span (cellProfile pfB).2) (bdL pfB) jtSeries) (compN (bdL pfB)) 4 1 4
      (trialLarge 1 (fun _ => 2) (fun _ => cellD)) := by
  obtain ⟨hA, hsA, hsB, -, hw, -, h1, h5, h7, h13, -⟩ := pf_facts
  have hB := pf_B_connected
  have hT := trialOuter_connected p4_layout'
  have hTs := trialOuter_span p4_layout'
  have hcR : IsConnectedSkew (skewOf [5] []) := p4'_row_words.1
  have c8 : IsCut (bdL pfB) 8 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h7)
  have c14 : IsCut (bdL pfB) 14 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h13)
  have c2 : IsCut (bdL pfB) 2 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h1)
  have c6 : IsCut (bdL pfB) 6 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h5)
  have := readingLayout_of_trial_mate (ω := p4Mark') (r := 1) (N := 5) (Rrow := skewOf [5] [])
    (A := p4OuterS) (p := 4) (M := 4)
    p4Mark'_legal p4Mark'_period (by norm_num) (by rw [p4Mark'_width]; norm_num) p4_layout'
    hA hsA hcR (by decide +kernel) (by omega) (by decide +kernel)
    (p4'_coframe hA (by omega)) (p4'_coframe hT (by omega)) ?_ ?_ ?_
  · rw [p4Mark'_width] at this; exact this
  · intro i hi j hj
    obtain rfl : i = 0 := by omega
    simp only [cellD_span, p4Mark'_width] at hj
    rw [← wordX_cellProfile hB, ← wordY_cellProfile hB]
    simpa using hw j (by omega)
  · intro i hi
    obtain rfl : i = 0 := by omega
    simp only [cellD_span, p4Mark'_width]
    exact ⟨c8, c14⟩
  · intro j hj hnl
    have hj1 : j ≠ 2 := fun h => hnl 2 1 ⟨0, by omega, rfl, by simp [cellD_span]⟩ (by subst h; omega)
    simp only [p4Mark'_width]
    have : j = 0 ∨ j = 1 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl
    · exact c2
    · exact c6
    · exact c14

/-- **The forward reading of the half-turn of the flipped mate**: the large interval is `(1, 1)`. -/
theorem pf_Lp' :
    ReadingLayout (projOp (Prof.span (cellProfile pfB').2) (bdL pfB') jtSeries) (compN (bdL pfB'))
      4 1 4 (trialLarge 1 (fun _ => 1) (fun _ => cellD)) := by
  obtain ⟨hA, hsA, -, hsB', -, hw, -, -, -, -, h1, h3, h9, h13⟩ := pf_facts
  have hB := pf_B'_connected
  have hAr := isConnectedSkew_rotate hA
  have hT := trialOuter_connected p4_layout
  have hcR : IsConnectedSkew (rotate (skewOf [5] [])) := p4'_rot_words.1
  have c4 : IsCut (bdL pfB') 4 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h3)
  have c10 : IsCut (bdL pfB') 10 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h9)
  have c2 : IsCut (bdL pfB') 2 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h1)
  have c14 : IsCut (bdL pfB') 14 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h13)
  have hwr : p4Mark'.rotate.width = 1 := by rw [MarkedInner.width_rotate]; exact p4Mark'_width
  have hspA : span (rotate p4OuterS) = 4 := by rw [span_rotate]; exact hsA
  have := readingLayout_of_trial_mate (ω := p4Mark'.rotate) (r := 1) (N := 5)
    (Rrow := rotate (skewOf [5] [])) (A := rotate p4OuterS) (p := 4) (M := 4)
    (MarkedInner.isLegal_rotate p4Mark'_legal) (by rw [MarkedInner.period_rotate]; exact p4Mark'_period)
    (by norm_num) (by rw [hwr]; norm_num) p4_layout hAr hspA hcR (by decide +kernel) (by omega)
    (by decide +kernel) (p4'_coframe_rot hAr (by omega)) (p4'_coframe_rot hT (by rw [trialOuter_span p4_layout])) ?_ ?_ ?_
  · rw [hwr] at this; exact this
  · intro i hi j hj
    obtain rfl : i = 0 := by omega
    simp only [cellD_span, hwr] at hj
    rw [← wordX_cellProfile hB, ← wordY_cellProfile hB]
    simpa using hw j (by omega)
  · intro i hi
    obtain rfl : i = 0 := by omega
    simp only [cellD_span, hwr]
    exact ⟨c4, c10⟩
  · intro j hj hnl
    have hj1 : j ≠ 1 := fun h => hnl 1 1 ⟨0, by omega, rfl, by simp [cellD_span]⟩ (by subst h; omega)
    simp only [hwr]
    have : j = 0 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl
    · exact c2
    · exact c10
    · exact c14

/-- **The turned reading of the flipped mate**: the large interval is `(1, 1)`. -/
theorem pf_Lm :
    ReadingLayout (projOp (Prof.span (cellProfile pfB).2) (antiT (bdL pfB)) jtSeries)
      (compN (antiT (bdL pfB))) 4 1 4 (trialLarge 1 (fun _ => 1) (fun _ => cellD)) := by
  refine readingLayout_antiT_of_rotate pf_B_connected ?_
  have e : rotate pfB = pfB' := (MarkedInner.rotate_compose p4OuterS_connected.2.1 p4Mark').symm
  rw [e]
  exact pf_Lp'

end SkewRestorationClock.Probes
