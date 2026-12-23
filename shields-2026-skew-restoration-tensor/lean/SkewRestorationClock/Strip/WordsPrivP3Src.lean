/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsPrivP3Src.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Strip.WordsPrivP3Base
import SkewRestorationClock.Grid.StripSource

/-!
# The source crossing entries of the mate at the `p = 3`, `w = 1`, `N = 22` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`).

With the mate as its own source board, `p3_hsrcS` is `SourceCrossZero` at every head start `i p`
(`sourceCrossZero_headStart` for the outer `matP3A`, from the strip identities of the coarse
letters of `p3w1_uniform`), and `p3_hsrcE` is `SourceCrossZero` at the head ends `i p + w + 1`
of the free heads (`sourceCrossZero_headEnd_of_heights`: the outer `matP3A` has height `1` at `i`
and at `6 - i`).
The large intervals of the trial are `[4, 5]`, of the turned layout `[2, 3]`; the free heads are
`0, 1, 6, 7`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Grid
  SkewRestorationClock.Probes PowerSeries

/-- The signal of the half-turned composite is the turned unit of the composite. -/
theorem diagU_rotate_compose_gen {ω : MarkedInner} (hω : ω.IsLegal) {A : Diagram}
    (hA : IsConnectedSkew A) :
    diagU (ω.rotate.compose (rotate A)) =
      unitU (Prof.span (cellProfile (ω.compose A)).2) (antiT (bdL (ω.compose A))) jtSeries := by
  rw [MarkedInner.rotate_compose hA.2.1 ω, diagU_rotate (hω.isConnectedSkew_compose hA)]

theorem matP3A_heights : ∀ k < 8, (k = 0 ∨ k = 1 ∨ k = 5 ∨ k = 6) → heightB matP3A k = 1 := by
  decide +kernel

/-- `SourceCrossZero` of both readings of the composite `markP3W1 ∘ matP3A` at a head start. -/
theorem p3_hsrcS_composite {i : ℕ} (hi : i ≤ 7) :
    SourceCrossZero (projOp (Prof.span (cellProfile (markP3W1.compose matP3A)).2)
        (bdL (markP3W1.compose matP3A)) jtSeries)
      (projOp (Prof.span (cellProfile (markP3W1.compose matP3A)).2)
        (antiT (bdL (markP3W1.compose matP3A))) jtSeries) (i * 3) 3 := by
  obtain ⟨s0, t0, s1, t1, Hc, Hc', hph, hph', hσ, hσ', hHc, hHc', hLs⟩ := p3w1_uniform
  obtain ⟨hR, hspR, hRrow⟩ := row8_facts
  have hA := outers_connected.2.2.2.1
  have hspA := outers_span.2.2.2.1
  obtain ⟨⟨Lc, hLc⟩, ⟨Lc', hLc'⟩⟩ := hLs matP3A hA (by rw [hspA])
  have hω := markP3W1_legal
  have hωr := MarkedInner.isLegal_rotate hω
  have hpr : markP3W1.rotate.period = ((3 : ℕ) : ℤ) := by
    simpa [MarkedInner.period_rotate] using markP3W1_period
  have hAr := isConnectedSkew_rotate hA
  have hRr := isConnectedSkew_rotate hR
  have e1 := strip_formula_unitU (m := 7) (N := 8) hω markP3W1_period (by norm_num) hph hA hR
    hspA hspR (by norm_num) hRrow hσ hHc hLc
  have e2 := strip_formula_unitU (m := 7) (N := 8) hωr hpr (by norm_num) hph' hAr hRr
    (by rw [span_rotate, hspA]) (by rw [span_rotate, hspR]) (by norm_num)
    (wordY_rotate_row hR hspR hRrow) hσ' hHc' hLc'
  rw [diagU_rotate_compose_gen hω hA, diagU_rotate_compose_gen hω hR] at e2
  exact sourceCrossZero_headStart (M := 7) (N := 8) hω markP3W1_period (by norm_num) hA hR hspA
    hspR (by norm_num) hRrow (unitU_flags _ hLc).1 (unitU_flags _ hLc').1 e1 e2 hi

/-- **`SourceCrossZero` of the mate's own board at every head start.** -/
theorem p3_hsrcS : ∀ i ≤ 7,
    SourceCrossZero (projOp (Prof.span p3Mate) (Prof.properPaddedInverse p3Mate) jtSeries)
      (projOp (Prof.span p3Mate) (antiT (Prof.properPaddedInverse p3Mate)) jtSeries) (i * 3) 3 :=
  fun i hi => p3_cast (Q := fun c =>
    SourceCrossZero (projOp (Prof.span c.2) (Prof.properPaddedInverse c.2) jtSeries)
      (projOp (Prof.span c.2) (antiT (Prof.properPaddedInverse c.2)) jtSeries) (i * 3) 3)
    (p3_hsrcS_composite hi)

/-- The free heads of the layouts. -/
theorem p3_free_cases {i : ℕ} (hi : i ≤ 7)
    (h : ¬ ((∃ a' l', trialLarge 1 p3A (fun _ => cellD) a' l' ∧ a' ≤ i ∧ i ≤ a' + l') ∨
      (∃ a' l', p3Large' a' l' ∧ a' ≤ i ∧ i ≤ a' + l'))) :
    i = 0 ∨ i = 1 ∨ i = 6 ∨ i = 7 := by
  by_contra hne
  apply h
  have : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · exact Or.inr ⟨2, 1, ⟨by omega, 0, by omega, by simp [p3A], by simp [cellD_span]⟩,
      by omega, by omega⟩
  · exact Or.inr ⟨2, 1, ⟨by omega, 0, by omega, by simp [p3A], by simp [cellD_span]⟩,
      by omega, by omega⟩
  · exact Or.inl ⟨4, 1, ⟨0, by omega, by simp [p3A], by simp [cellD_span]⟩, by omega, by omega⟩
  · exact Or.inl ⟨4, 1, ⟨0, by omega, by simp [p3A], by simp [cellD_span]⟩, by omega, by omega⟩

/-- **`SourceCrossZero` at the head end `i p + w + 1` of a free head**, composite form. -/
theorem p3_hsrcE_composite {i : ℕ} (hi : i = 0 ∨ i = 1 ∨ i = 6) :
    SourceCrossZero (projOp (Prof.span (cellProfile (markP3W1.compose matP3A)).2)
        (bdL (markP3W1.compose matP3A)) jtSeries)
      (projOp (Prof.span (cellProfile (markP3W1.compose matP3A)).2)
        (antiT (bdL (markP3W1.compose matP3A))) jtSeries) (i * 3 + (1 + 1)) 3 := by
  have e : i * 3 + (1 + 1) = i * 3 + markP3W1.width + 1 := by rw [markP3W1_width]
  rw [e]
  exact sourceCrossZero_headEnd_of_heights markP3W1_legal markP3W1_period (by norm_num)
    outers_connected.2.2.2.1 (M := 7) outers_span.2.2.2.1 (by omega)
    (matP3A_heights i (by omega) (by omega))
    (matP3A_heights (7 - 1 - i) (by omega) (by rcases hi with rfl | rfl | rfl <;> simp))

/-- **`SourceCrossZero` at the head end `i p + w + 1` of the free heads of the mate's board.** -/
theorem p3_hsrcE : ∀ i ≤ 7,
    ¬ ((∃ a' l', trialLarge 1 p3A (fun _ => cellD) a' l' ∧ a' ≤ i ∧ i ≤ a' + l') ∨
      (∃ a' l', p3Large' a' l' ∧ a' ≤ i ∧ i ≤ a' + l')) →
    SourceCrossZero (projOp (Prof.span p3Mate) (Prof.properPaddedInverse p3Mate) jtSeries)
      (projOp (Prof.span p3Mate) (antiT (Prof.properPaddedInverse p3Mate)) jtSeries)
      (i * 3 + (1 + 1)) 3 := by
  intro i hi hnc
  rcases p3_free_cases hi hnc with h | h | h | h
  all_goals try subst h
  · exact p3_cast (Q := fun c =>
      SourceCrossZero (projOp (Prof.span c.2) (Prof.properPaddedInverse c.2) jtSeries)
        (projOp (Prof.span c.2) (antiT (Prof.properPaddedInverse c.2)) jtSeries)
          (0 * 3 + (1 + 1)) 3)
      (p3_hsrcE_composite (Or.inl rfl))
  · exact p3_cast (Q := fun c =>
      SourceCrossZero (projOp (Prof.span c.2) (Prof.properPaddedInverse c.2) jtSeries)
        (projOp (Prof.span c.2) (antiT (Prof.properPaddedInverse c.2)) jtSeries)
          (1 * 3 + (1 + 1)) 3)
      (p3_hsrcE_composite (Or.inr (Or.inl rfl)))
  · exact p3_cast (Q := fun c =>
      SourceCrossZero (projOp (Prof.span c.2) (Prof.properPaddedInverse c.2) jtSeries)
        (projOp (Prof.span c.2) (antiT (Prof.properPaddedInverse c.2)) jtSeries)
          (6 * 3 + (1 + 1)) 3)
      (p3_hsrcE_composite (Or.inr (Or.inr rfl)))
  · intro a b ha hb hd
    have hbm := b.2
    have hsp : Prof.span p3Mate = 22 := p3Mate_span
    omega

end SkewRestorationClock.Strip
