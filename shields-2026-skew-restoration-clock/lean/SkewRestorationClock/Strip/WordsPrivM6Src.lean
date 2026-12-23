/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Strip.WordsPrivM6Base
import SkewRestorationClock.Strip.WordsPairStripEnds
import SkewRestorationClock.Strip.WordsPrivP3Src

/-!
# The source crossing entries of the mate at the `p = 4`, `w = 1`, `N = 25` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`).

With the mate as its own source board: `m6_hsrcS` is `SourceCrossZero` at every head start
`i p` (`sourceCrossZero_headStart` for the outer `m6MateOuter`), `m6_hsrcE` at the head ends
`i p + w + 1` of the free heads `0` (and the vacuous `6`).  The large intervals of the trial are
`[1, 2]`, `[3, 4]`, of the turned layout `[4, 5]`, `[2, 3]` (`m6Large'`, the reflection).

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Grid
  SkewRestorationClock.Probes PowerSeries

theorem m6_outer_heights : ∀ k < 7, (k = 0 ∨ k = 5) → heightB m6MateOuter k = 1 := by
  decide +kernel

/-- `SourceCrossZero` of both readings of `markP4W1 ∘ m6MateOuter` at a head start. -/
theorem m6_hsrcS_composite {i : ℕ} (hi : i ≤ 6) :
    SourceCrossZero (projOp (Prof.span (cellProfile (markP4W1.compose m6MateOuter)).2)
        (bdL (markP4W1.compose m6MateOuter)) jtSeries)
      (projOp (Prof.span (cellProfile (markP4W1.compose m6MateOuter)).2)
        (antiT (bdL (markP4W1.compose m6MateOuter))) jtSeries) (i * 4) 4 := by
  obtain ⟨s0, t0, s1, t1, Hc, Hc', hph, hph', hσ, hσ', hHc, hHc', hLs⟩ := p4w1_uniform
  obtain ⟨hR, hspR, hRrow⟩ := row7_facts
  have hA := m6_outers.2.1
  have hspA := m6_outers.2.2.2
  obtain ⟨⟨Lc, hLc⟩, ⟨Lc', hLc'⟩⟩ := hLs m6MateOuter hA (by rw [hspA])
  have hω := markP4W1_legal
  have hωr := MarkedInner.isLegal_rotate hω
  have hpr : markP4W1.rotate.period = ((4 : ℕ) : ℤ) := by
    simpa [MarkedInner.period_rotate] using markP4W1_period
  have hAr := isConnectedSkew_rotate hA
  have hRr := isConnectedSkew_rotate hR
  have e1 := strip_formula_unitU (m := 6) (N := 7) hω markP4W1_period (by norm_num) hph hA hR
    hspA hspR (by norm_num) hRrow hσ hHc hLc
  have e2 := strip_formula_unitU (m := 6) (N := 7) hωr hpr (by norm_num) hph' hAr hRr
    (by rw [span_rotate, hspA]) (by rw [span_rotate, hspR]) (by norm_num)
    (wordY_rotate_row hR hspR hRrow) hσ' hHc' hLc'
  rw [diagU_rotate_compose_gen hω hA, diagU_rotate_compose_gen hω hR] at e2
  exact sourceCrossZero_headStart (M := 6) (N := 7) hω markP4W1_period (by norm_num) hA hR hspA
    hspR (by norm_num) hRrow (unitU_flags _ hLc).1 (unitU_flags _ hLc').1 e1 e2 hi

/-- **`SourceCrossZero` of the mate's own board at every head start.** -/
theorem m6_hsrcS : ∀ i ≤ 6,
    SourceCrossZero (projOp (Prof.span m6Mate) (Prof.properPaddedInverse m6Mate) jtSeries)
      (projOp (Prof.span m6Mate) (antiT (Prof.properPaddedInverse m6Mate)) jtSeries) (i * 4) 4 :=
  fun i hi => m6_cast (Q := fun c =>
    SourceCrossZero (projOp (Prof.span c.2) (Prof.properPaddedInverse c.2) jtSeries)
      (projOp (Prof.span c.2) (antiT (Prof.properPaddedInverse c.2)) jtSeries) (i * 4) 4)
    (m6_hsrcS_composite hi)

/-- The free heads of the layouts. -/
theorem m6_free_cases {i : ℕ} (hi : i ≤ 6)
    (h : ¬ ((∃ a' l', trialLarge 2 m6A (fun _ => cellD) a' l' ∧ a' ≤ i ∧ i ≤ a' + l') ∨
      (∃ a' l', m6Large' a' l' ∧ a' ≤ i ∧ i ≤ a' + l'))) :
    i = 0 ∨ i = 6 := by
  by_contra hne
  apply h
  have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨1, 1, ⟨0, by omega, by simp [m6A], by simp [cellD_span]⟩, by omega, by omega⟩
  · exact Or.inl ⟨1, 1, ⟨0, by omega, by simp [m6A], by simp [cellD_span]⟩, by omega, by omega⟩
  · exact Or.inl ⟨3, 1, ⟨1, by omega, by simp [m6A], by simp [cellD_span]⟩, by omega, by omega⟩
  · exact Or.inl ⟨3, 1, ⟨1, by omega, by simp [m6A], by simp [cellD_span]⟩, by omega, by omega⟩
  · exact Or.inr ⟨4, 1, ⟨by omega, 0, by omega, by simp [m6A], by simp [cellD_span]⟩,
      by omega, by omega⟩

/-- **`SourceCrossZero` at the head end of the free head `0`**, composite form. -/
theorem m6_hsrcE_composite :
    SourceCrossZero (projOp (Prof.span (cellProfile (markP4W1.compose m6MateOuter)).2)
        (bdL (markP4W1.compose m6MateOuter)) jtSeries)
      (projOp (Prof.span (cellProfile (markP4W1.compose m6MateOuter)).2)
        (antiT (bdL (markP4W1.compose m6MateOuter))) jtSeries) (0 * 4 + (1 + 1)) 4 := by
  have e : 0 * 4 + (1 + 1) = 0 * 4 + markP4W1.width + 1 := by rw [markP4W1_width]
  rw [e]
  exact sourceCrossZero_headEnd_of_heights markP4W1_legal markP4W1_period (by norm_num)
    m6_outers.2.1 (M := 6) m6_outers.2.2.2 (by omega)
    (m6_outer_heights 0 (by omega) (Or.inl rfl)) (m6_outer_heights (6 - 1 - 0) (by omega)
      (Or.inr rfl))

/-- **`SourceCrossZero` at the head ends of the free heads of the mate's board.** -/
theorem m6_hsrcE : ∀ i ≤ 6,
    ¬ ((∃ a' l', trialLarge 2 m6A (fun _ => cellD) a' l' ∧ a' ≤ i ∧ i ≤ a' + l') ∨
      (∃ a' l', m6Large' a' l' ∧ a' ≤ i ∧ i ≤ a' + l')) →
    SourceCrossZero (projOp (Prof.span m6Mate) (Prof.properPaddedInverse m6Mate) jtSeries)
      (projOp (Prof.span m6Mate) (antiT (Prof.properPaddedInverse m6Mate)) jtSeries)
      (i * 4 + (1 + 1)) 4 := by
  intro i hi hnc
  rcases m6_free_cases hi hnc with h | h
  · subst h
    exact m6_cast (Q := fun c =>
      SourceCrossZero (projOp (Prof.span c.2) (Prof.properPaddedInverse c.2) jtSeries)
        (projOp (Prof.span c.2) (antiT (Prof.properPaddedInverse c.2)) jtSeries)
          (0 * 4 + (1 + 1)) 4) m6_hsrcE_composite
  · subst h
    intro a b ha hb hd
    have hbm := b.2
    have hsp : Prof.span m6Mate = 25 := m6Mate_span
    omega

end SkewRestorationClock.Strip
