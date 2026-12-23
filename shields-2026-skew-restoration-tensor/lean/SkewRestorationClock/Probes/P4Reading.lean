/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/P4Reading.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Probes.P4Mate

/-!
# Both readings of the mate of the `p = 4`, `w = 1` pair against its trial

Formalizes `shields-2026-skew-restoration-clock.tex`, «Private return» (`lem:private-return`).

The mate `p4Mate` is the composite `p4Mark' ∘ p4OuterM`; its single component of span `5 = p + w` at
`[4, 9]` has the words of `p4Mark' ∘ cell`, so the trial is `p4Mark' ∘ trialOuter 1 4 (1) (cell)`.  The forward
reading of the mate has the large interval `(1, 1)` (`p4_Lp`).  The turned reading is the forward reading of
the half-turn `p4Mark'.rotate ∘ rotate p4OuterM`, whose component `[8, 13]` is the large interval `(2, 1)`
(`p4_Lm`), transported to `antiT` by `readingLayout_antiT_of_rotate`.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Domino
  SkewRestorationClock.Grid SkewRestorationClock.Cell PowerSeries

/-- A cut of the proper board where the height vanishes. -/
theorem isCut_bdL_of_height {B : Diagram} (hB : IsConnectedSkew B) {d : ℕ} (hd1 : 1 ≤ d)
    (hd : d ≤ span B) (hh : heightB B (d - 1) = 1) : IsCut (bdL B) d := by
  have hs := span_cellProfile hB
  refine isCut_properPadded_generic _ hd1 (by omega) ?_
  rw [Domino.heightB_cellProfile hB (by omega)]
  exact hh

/-- The composite mate. -/
abbrev p4B : Diagram := p4Mark'.compose p4OuterM

/-- The half-turn of the composite mate. -/
abbrev p4B' : Diagram := p4Mark'.rotate.compose (rotate p4OuterM)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem p4_facts :
    IsConnectedSkew p4OuterM ∧ span p4OuterM = 4 ∧ span p4B = 17 ∧ span p4B' = 17 ∧
    (∀ j, j ≤ 5 → wordX p4B (4 + j) = wordX (p4Mark'.compose cellD) j ∧
      wordY p4B (4 + j) = wordY (p4Mark'.compose cellD) j) ∧
    (∀ j, j ≤ 5 → wordX p4B' (8 + j) = wordX (p4Mark'.rotate.compose cellD) j ∧
      wordY p4B' (8 + j) = wordY (p4Mark'.rotate.compose cellD) j) ∧
    heightB p4B 1 = 1 ∧ heightB p4B 3 = 1 ∧ heightB p4B 9 = 1 ∧ heightB p4B 13 = 1 ∧
    heightB p4B' 1 = 1 ∧ heightB p4B' 5 = 1 ∧ heightB p4B' 7 = 1 ∧ heightB p4B' 13 = 1 := by
  decide +kernel

theorem p4_B_connected : IsConnectedSkew p4B :=
  p4Mark'_legal.isConnectedSkew_compose p4OuterM_connected

theorem p4_B'_connected : IsConnectedSkew p4B' :=
  (MarkedInner.isLegal_rotate p4Mark'_legal).isConnectedSkew_compose
    (isConnectedSkew_rotate p4OuterM_connected)

theorem p4_layout : TrialLayout 1 4 (fun _ => 1) (fun _ => cellD) where
  pos := by omega
  conn := fun _ _ => cellD_connected
  start := fun _ _ => le_rfl
  fin := fun i hi => by simp [cellD_span]
  disj := fun i j hij hj => by omega

theorem p4_layout' : TrialLayout 1 4 (fun _ => 2) (fun _ => cellD) where
  pos := by omega
  conn := fun _ _ => cellD_connected
  start := fun _ _ => by omega
  fin := fun i hi => by simp [cellD_span]
  disj := fun i j hij hj => by omega

/-- **The forward reading of the mate**: the large interval of the trial is `(1, 1)`. -/
theorem p4_Lp :
    ReadingLayout (projOp (Prof.span (cellProfile p4B).2) (bdL p4B) jtSeries) (compN (bdL p4B)) 4 1 4
      (trialLarge 1 (fun _ => 1) (fun _ => cellD)) := by
  obtain ⟨hA, hsA, hsB, -, hw, -, h1, h3, h9, h13, -⟩ := p4_facts
  have hB := p4_B_connected
  have hT := trialOuter_connected p4_layout
  have hTs := trialOuter_span p4_layout
  have hcR : IsConnectedSkew (skewOf [5] []) := p4'_row_words.1
  have c4 : IsCut (bdL p4B) 4 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h3)
  have c10 : IsCut (bdL p4B) 10 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h9)
  have c2 : IsCut (bdL p4B) 2 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h1)
  have c14 : IsCut (bdL p4B) 14 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h13)
  refine readingLayout_of_trial_mate (ω := p4Mark') (r := 1) (N := 5) (Rrow := skewOf [5] [])
    p4Mark'_legal p4Mark'_period (by norm_num) (by rw [p4Mark'_width]; norm_num) p4_layout
    p4OuterM_connected hsA hcR (by decide) (by omega) (by decide)
    (p4'_coframe p4OuterM_connected (by omega)) (p4'_coframe hT (by omega)) ?_ ?_ ?_
  · intro i hi j hj
    obtain rfl : i = 0 := by omega
    simp only [cellD_span, p4Mark'_width] at hj
    rw [← wordX_cellProfile hB, ← wordY_cellProfile hB]
    simpa using hw j (by omega)
  · intro i hi
    obtain rfl : i = 0 := by omega
    simp only [cellD_span, p4Mark'_width]
    exact ⟨c4, c10⟩
  · intro j hj hnl
    have hj1 : j ≠ 1 := fun h => hnl 1 1 ⟨0, by omega, rfl, by simp [cellD_span]⟩ (by subst h; omega)
    simp only [p4Mark'_width]
    have : j = 0 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl
    · exact c2
    · exact c10
    · exact c14

/-- **The forward reading of the half-turn of the mate**: the large interval is `(2, 1)`. -/
theorem p4_Lp' :
    ReadingLayout (projOp (Prof.span (cellProfile p4B').2) (bdL p4B') jtSeries) (compN (bdL p4B')) 4 1 4
      (trialLarge 1 (fun _ => 2) (fun _ => cellD)) := by
  obtain ⟨hA, hsA, -, hsB', -, hw, -, -, -, -, h1, h5, h7, h13⟩ := p4_facts
  have hB := p4_B'_connected
  have hAr := isConnectedSkew_rotate p4OuterM_connected
  have hT := trialOuter_connected p4_layout'
  have hTs := trialOuter_span p4_layout'
  have hcR : IsConnectedSkew (rotate (skewOf [5] [])) := p4'_rot_words.1
  have c8 : IsCut (bdL p4B') 8 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h7)
  have c14 : IsCut (bdL p4B') 14 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h13)
  have c2 : IsCut (bdL p4B') 2 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h1)
  have c6 : IsCut (bdL p4B') 6 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h5)
  have hwr : p4Mark'.rotate.width = 1 := by rw [MarkedInner.width_rotate]; exact p4Mark'_width
  have hspA : span (rotate p4OuterM) = 4 := by rw [span_rotate]; exact hsA
  have := readingLayout_of_trial_mate (ω := p4Mark'.rotate) (r := 1) (N := 5)
    (Rrow := rotate (skewOf [5] [])) (A := rotate p4OuterM) (p := 4) (M := 4)
    (MarkedInner.isLegal_rotate p4Mark'_legal) (by rw [MarkedInner.period_rotate]; exact p4Mark'_period)
    (by norm_num) (by rw [hwr]; norm_num) p4_layout' hAr hspA hcR (by decide) (by omega) (by decide)
    (p4'_coframe_rot hAr (by omega)) (p4'_coframe_rot hT (by omega)) ?_ ?_ ?_
  · rw [hwr] at this; exact this
  · intro i hi j hj
    obtain rfl : i = 0 := by omega
    simp only [cellD_span, hwr] at hj
    rw [← wordX_cellProfile hB, ← wordY_cellProfile hB]
    simpa using hw j (by omega)
  · intro i hi
    obtain rfl : i = 0 := by omega
    simp only [cellD_span, hwr]
    exact ⟨c8, c14⟩
  · intro j hj hnl
    have hj1 : j ≠ 2 := fun h => hnl 2 1 ⟨0, by omega, rfl, by simp [cellD_span]⟩ (by subst h; omega)
    simp only [hwr]
    have : j = 0 ∨ j = 1 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl
    · exact c2
    · exact c6
    · exact c14

/-- **The turned reading of the mate**: the large interval is `(2, 1)`. -/
theorem p4_Lm :
    ReadingLayout (projOp (Prof.span (cellProfile p4B).2) (antiT (bdL p4B)) jtSeries)
      (compN (antiT (bdL p4B))) 4 1 4 (trialLarge 1 (fun _ => 2) (fun _ => cellD)) := by
  refine readingLayout_antiT_of_rotate p4_B_connected ?_
  have e : rotate p4B = p4B' := (MarkedInner.rotate_compose p4OuterM_connected.2.1 p4Mark').symm
  rw [e]
  exact p4_Lp'

end SkewRestorationClock.Probes
