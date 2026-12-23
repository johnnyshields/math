/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Probes.N20Coframe
import SkewRestorationClock.Probes.P4Reading
import SkewRestorationClock.Probes.Wp1Engine
import SkewRestorationClock.Strip.WordsPairN20

/-!
# Both readings of the flipped mate of the `N = 20` pair (`p = 3`, `w = 2`) against its two-child trial

Formalizes `shields-2026-skew-restoration-clock.tex`, «Private return» (`lem:private-return`).

The mate is the composite `pairMark' ∘ srcOuter` (the source of the pair; span `20`, `M = 6`); its components `[3, 8]`,
`[9, 14]` of span `p + w` have the words of `pairMark' ∘ cell`, so the trial has two cell children at the coarse
positions `1` and `3`.  Here `w = p - 1`: the private window is empty, and the readings come from the `w + 1 ≤ p` form of the
engine.  `pg_Lp` is the forward reading (large `(1, 1)`, `(3, 1)`), `pg_Lm` the turned reading (`(4, 1)`, `(2, 1)`).

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Domino
  SkewRestorationClock.Grid SkewRestorationClock.Cell PowerSeries

/-- The coarse positions of the two children. -/
def gA (i : ℕ) : ℕ := if i = 0 then 1 else 3

/-- The coarse positions of the reflected children. -/
def gA' (i : ℕ) : ℕ := if i = 0 then 2 else 4

theorem pg_layout : TrialLayout 2 6 gA (fun _ => cellD) where
  pos := by norm_num
  conn := fun _ _ => cellD_connected
  start := fun i hi => by interval_cases i <;> simp [gA]
  fin := fun i hi => by interval_cases i <;> simp [gA, cellD_span]
  disj := fun i j hij hj => by
    have hi : i = 0 := by omega
    have hj' : j = 1 := by omega
    subst hi; subst hj'
    simp [gA, cellD_span]

theorem pg_layout' : TrialLayout 2 6 gA' (fun _ => cellD) where
  pos := by norm_num
  conn := fun _ _ => cellD_connected
  start := fun i hi => by interval_cases i <;> simp [gA']
  fin := fun i hi => by interval_cases i <;> simp [gA', cellD_span]
  disj := fun i j hij hj => by
    have hi : i = 0 := by omega
    have hj' : j = 1 := by omega
    subst hi; subst hj'
    simp [gA', cellD_span]

/-- The composite mate. -/
abbrev gB : Diagram := pairMark'.compose srcOuter

/-- The half-turn of the composite mate. -/
abbrev gB' : Diagram := pairMark'.rotate.compose (rotate srcOuter)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem pg_facts :
    IsConnectedSkew srcOuter ∧ span srcOuter = 6 ∧ span gB = 20 ∧ span gB' = 20 ∧
    (∀ j, j ≤ 5 → wordX gB (3 + j) = wordX (pairMark'.compose cellD) j ∧
      wordY gB (3 + j) = wordY (pairMark'.compose cellD) j) ∧
    (∀ j, j ≤ 5 → wordX gB (9 + j) = wordX (pairMark'.compose cellD) j ∧
      wordY gB (9 + j) = wordY (pairMark'.compose cellD) j) ∧
    (∀ j, j ≤ 5 → wordX gB' (6 + j) = wordX (pairMark'.rotate.compose cellD) j ∧
      wordY gB' (6 + j) = wordY (pairMark'.rotate.compose cellD) j) ∧
    (∀ j, j ≤ 5 → wordX gB' (12 + j) = wordX (pairMark'.rotate.compose cellD) j ∧
      wordY gB' (12 + j) = wordY (pairMark'.rotate.compose cellD) j) ∧
    heightB gB 2 = 1 ∧ heightB gB 8 = 1 ∧ heightB gB 14 = 1 ∧ heightB gB 17 = 1 ∧
    heightB gB' 2 = 1 ∧ heightB gB' 5 = 1 ∧ heightB gB' 11 = 1 ∧ heightB gB' 17 = 1 := by
  decide +kernel

theorem pg_B_connected : IsConnectedSkew gB :=
  pairMark'_legal.isConnectedSkew_compose srcOuter_connected

theorem pg_B'_connected : IsConnectedSkew gB' :=
  (MarkedInner.isLegal_rotate pairMark'_legal).isConnectedSkew_compose
    (isConnectedSkew_rotate srcOuter_connected)

/-- **The forward reading of the flipped mate**: the large intervals are `(1, 1)`, `(3, 1)`. -/
theorem pg_Lp :
    ReadingLayout (projOp (Prof.span (cellProfile gB).2) (bdL gB) jtSeries) (compN (bdL gB)) 3 2 6
      (trialLarge 2 gA (fun _ => cellD)) := by
  obtain ⟨hA, hsA, hsB, -, hw1, hw2, -, -, h2, h8, h14, h17, -⟩ := pg_facts
  have hB := pg_B_connected
  have hT := trialOuter_connected pg_layout
  have hcR : IsConnectedSkew (skewOf [7] []) := (pair_row_words).1
  have c3 : IsCut (bdL gB) 3 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h2)
  have c9 : IsCut (bdL gB) 9 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h8)
  have c15 : IsCut (bdL gB) 15 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h14)
  have c18 : IsCut (bdL gB) 18 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h17)
  have hwr : pairMark'.width = 2 := pairMark'_width
  have := readingLayout_of_trial_mate_wp1 (ω := pairMark') (r := 2) (N := 7)
    (Rrow := skewOf [7] []) (A := srcOuter) (p := 3) (M := 6) pairMark'_legal pairMark'_period
    (by norm_num) (by rw [hwr]) pg_layout hA hsA hcR (by decide +kernel) (by omega)
    (by decide +kernel) (pair_coframe hA (by omega))
    (pair_coframe hT (by rw [trialOuter_span pg_layout])) ?_ ?_ ?_
  · rw [hwr] at this; exact this
  · intro i hi j hj
    simp only [cellD_span, hwr] at hj
    rw [← wordX_cellProfile hB, ← wordY_cellProfile hB]
    interval_cases i
    · simpa [gA] using hw1 j (by omega)
    · simpa [gA] using hw2 j (by omega)
  · intro i hi
    simp only [cellD_span, hwr]
    interval_cases i
    · exact ⟨by simpa [gA] using c3, by simpa [gA] using c9⟩
    · exact ⟨by simpa [gA] using c9, by simpa [gA] using c15⟩
  · intro j hj hnl
    have hj1 : j ≠ 1 := fun h => hnl 1 1 ⟨0, by omega, by simp [gA], by simp [cellD_span]⟩
      (by subst h; omega)
    have hj3 : j ≠ 3 := fun h => hnl 3 1 ⟨1, by omega, by simp [gA], by simp [cellD_span]⟩
      (by subst h; omega)
    simp only [hwr]
    have : j = 0 ∨ j = 2 ∨ j = 4 ∨ j = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact c3
    · exact c9
    · exact c15
    · exact c18

/-- **The forward reading of the half-turn of the flipped mate**: the large intervals are `(2, 1)`, `(4, 1)`. -/
theorem pg_Lp' :
    ReadingLayout (projOp (Prof.span (cellProfile gB').2) (bdL gB') jtSeries) (compN (bdL gB'))
      3 2 6 (trialLarge 2 gA' (fun _ => cellD)) := by
  obtain ⟨hA, hsA, -, hsB', -, -, hw1, hw2, -, -, -, -, h2, h5, h11, h17⟩ := pg_facts
  have hB := pg_B'_connected
  have hAr := isConnectedSkew_rotate hA
  have hT := trialOuter_connected pg_layout'
  have hcR : IsConnectedSkew (rotate (skewOf [7] [])) := (pair_row_words).2.1
  have c3 : IsCut (bdL gB') 3 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h2)
  have c6 : IsCut (bdL gB') 6 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h5)
  have c12 : IsCut (bdL gB') 12 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h11)
  have c18 : IsCut (bdL gB') 18 := isCut_bdL_of_height hB (by omega) (by omega) (by simpa using h17)
  have hwr : pairMark'.rotate.width = 2 := by rw [MarkedInner.width_rotate]; exact pairMark'_width
  have hspA : span (rotate srcOuter) = 6 := by rw [span_rotate]; exact hsA
  have := readingLayout_of_trial_mate_wp1 (ω := pairMark'.rotate) (r := 2) (N := 7)
    (Rrow := rotate (skewOf [7] [])) (A := rotate srcOuter) (p := 3) (M := 6)
    (MarkedInner.isLegal_rotate pairMark'_legal)
    (by rw [MarkedInner.period_rotate]; exact pairMark'_period) (by norm_num) (by rw [hwr])
    pg_layout' hAr hspA hcR (by decide +kernel) (by omega) (by decide +kernel)
    (pair_coframe_rot hAr (by omega))
    (pair_coframe_rot hT (by rw [trialOuter_span pg_layout'])) ?_ ?_ ?_
  · rw [hwr] at this; exact this
  · intro i hi j hj
    simp only [cellD_span, hwr] at hj
    rw [← wordX_cellProfile hB, ← wordY_cellProfile hB]
    interval_cases i
    · simpa [gA'] using hw1 j (by omega)
    · simpa [gA'] using hw2 j (by omega)
  · intro i hi
    simp only [cellD_span, hwr]
    interval_cases i
    · exact ⟨by simpa [gA'] using c6, by simpa [gA'] using c12⟩
    · exact ⟨by simpa [gA'] using c12, by simpa [gA'] using c18⟩
  · intro j hj hnl
    have hj1 : j ≠ 2 := fun h => hnl 2 1 ⟨0, by omega, by simp [gA'], by simp [cellD_span]⟩
      (by subst h; omega)
    have hj3 : j ≠ 4 := fun h => hnl 4 1 ⟨1, by omega, by simp [gA'], by simp [cellD_span]⟩
      (by subst h; omega)
    simp only [hwr]
    have : j = 0 ∨ j = 1 ∨ j = 3 ∨ j = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact c3
    · exact c6
    · exact c12
    · exact c18

/-- **The turned reading of the flipped mate**. -/
theorem pg_Lm :
    ReadingLayout (projOp (Prof.span (cellProfile gB).2) (antiT (bdL gB)) jtSeries)
      (compN (antiT (bdL gB))) 3 2 6 (trialLarge 2 gA' (fun _ => cellD)) := by
  refine readingLayout_antiT_of_rotate pg_B_connected ?_
  have e : rotate gB = gB' := (MarkedInner.rotate_compose srcOuter_connected.2.1 pairMark').symm
  rw [e]
  exact pg_Lp'

end SkewRestorationClock.Probes
