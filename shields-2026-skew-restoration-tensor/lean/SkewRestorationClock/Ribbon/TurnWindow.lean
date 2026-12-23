/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/TurnWindow.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.SourceEstimate
import SkewRestorationClock.Ribbon.TurnSpan

/-!
# The starts of the turned board in a reflected window

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`lem:private-count`): "The last private square is the turn of the opposite first one."

For a board `e` with cuts at `x₀ ≤ x₁`, the turned board has the cuts at `m + 1 - x₁`,
`m + 1 - x₀`, and the starts of a color of span `σ` in the window `[x₀, x₁)` of `e` correspond
one to one to the starts of the turned board in the reflected window `[m + 1 - x₁, m + 1 - x₀)`
(`card_turn_window`, via `t = m - σ - a`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators

variable {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}

open Classical in
/-- **The number of starts in a cut window is the number of starts of the turned board in the
reflected window.** -/
theorem card_turn_window
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {s : Lambda} {σ : ℕ}
    (hs : Prime s) (hCS : ColorSpan s σ) {x₀ x₁ : ℕ} (h01 : x₀ ≤ x₁) (hx₁ : x₁ ≤ m + 1)
    (hc0 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < x₀ → ((e c : Fin (m + 1)) : ℕ) < x₀)
    (hc1 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < x₁ → ((e c : Fin (m + 1)) : ℕ) < x₁) :
    ((startsColor (turnPair e) s).filter fun t => m + 1 - x₁ ≤ t ∧ t < m + 1 - x₀).card =
      ((startsColor e s).filter fun t => x₀ ≤ t ∧ t < x₁).card := by
  have hT0 := fun (c : I.map Fin.revPerm.toEmbedding) (hc : ((c : Fin (m + 1)) : ℕ) < m + 1 - x₀) =>
    turn_cut e (D := x₀) (k := m + 1 - x₀) (by omega) hc0 c hc
  refine Finset.card_bij (fun t _ => m - σ - t) (fun t ht => ?_) (fun t ht t' ht' h => ?_)
    (fun a ha => ?_)
  · simp only [Finset.mem_filter] at ht ⊢
    have hend := start_add_lt_of_cut (turnPair_mono e he) (turnPair_weak e hweak) hs hCS ht.1 hT0
      ht.2.2
    obtain ⟨a, ha, hle, hta⟩ := (startsColor_turn_iff he hweak hs hCS t).mp ht.1
    refine ⟨?_, by omega, by omega⟩
    rwa [show m - σ - t = a by omega]
  · simp only [Finset.mem_filter] at ht ht'
    have h1 := start_add_lt_of_cut (turnPair_mono e he) (turnPair_weak e hweak) hs hCS ht.1 hT0
      ht.2.2
    have h2 := start_add_lt_of_cut (turnPair_mono e he) (turnPair_weak e hweak) hs hCS ht'.1 hT0
      ht'.2.2
    omega
  · simp only [Finset.mem_filter] at ha
    have hend := start_add_lt_of_cut he hweak hs hCS ha.1 hc1 ha.2.2
    refine ⟨m - σ - a, ?_, by omega⟩
    simp only [Finset.mem_filter]
    refine ⟨?_, by omega, by omega⟩
    rw [startsColor_turn_iff he hweak hs hCS]
    exact ⟨a, ha.1, by omega, rfl⟩

end SkewRestorationClock.Ribbon
