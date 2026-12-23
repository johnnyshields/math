/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/PrivateSets.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.NeutralBeyond
import SkewRestorationClock.Ribbon.PrivateAssembly

/-!
# The first private window of the reading `-`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `lem:private-count`): "The opposite private square has count `m` by
repetition and reflection": in the first private window `[w + 1, P)`, `P = p`, the starts of the color
of span `σ` of the turned board are `C_* - u`, `C_* = P + w - σ`, for the starts `u` of the board
(`private_window_reflect`).  The start `u` repeats on the last private window `[J + w + 1, J + P)`,
`J = (M - 1) p`, and is reflected to `m - σ - (J + u)`.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators

variable {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}

/-- **The starts of the first private window of the reading `-`.** -/
theorem private_window_reflect
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {s₀ : Lambda} {σ : ℕ}
    (hs₀ : Prime s₀) (hCS : ColorSpan s₀ σ) {w L J : ℕ} (hm : m = J + (w + 1 + L + 1) + w)
    (hcutP : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < w + 1 + L + 1 →
      ((e c : Fin (m + 1)) : ℕ) < w + 1 + L + 1)
    (hcutD : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < J + (w + 1) →
      ((e c : Fin (m + 1)) : ℕ) < J + (w + 1))
    (hrep : ∀ y, y < L + 1 → (w + 1 + y ∈ startsColor e s₀ ↔ J + (w + 1) + y ∈ startsColor e s₀)) :
    (∀ u ∈ startsColor e s₀, w + 1 ≤ u → u < w + 1 + L + 1 →
      ∃ t ∈ startsColor (turnPair e) s₀, w + 1 ≤ t ∧ t < w + 1 + L + 1 ∧
        t + u = (w + 1 + L + 1) + w - σ) ∧
    (∀ t ∈ startsColor (turnPair e) s₀, w + 1 ≤ t → t < w + 1 + L + 1 →
      ∃ u ∈ startsColor e s₀, w + 1 ≤ u ∧ u < w + 1 + L + 1 ∧
        t + u = (w + 1 + L + 1) + w - σ) := by
  constructor
  · intro u hu h1 h2
    have hend := start_add_lt_of_cut he hweak hs₀ hCS hu hcutP h2
    have hu' : J + u ∈ startsColor e s₀ := by
      have := (hrep (u - (w + 1)) (by omega)).mp (by rwa [show w + 1 + (u - (w + 1)) = u by omega])
      rwa [show J + (w + 1) + (u - (w + 1)) = J + u by omega] at this
    refine ⟨(w + 1 + L + 1) + w - σ - u, ?_, by omega, by omega, by omega⟩
    rw [startsColor_turn_iff he hweak hs₀ hCS]
    exact ⟨J + u, hu', by omega, by omega⟩
  · intro t ht h1 h2
    rw [startsColor_turn_iff he hweak hs₀ hCS] at ht
    obtain ⟨a₀, ha₀, hle, rfl⟩ := ht
    have hge : J + (w + 1) ≤ a₀ := by
      by_contra hn
      have := start_add_lt_of_cut he hweak hs₀ hCS ha₀ hcutD (by omega)
      omega
    have hy : a₀ - (J + (w + 1)) < L + 1 := by omega
    have hu := (hrep _ hy).mpr (by rwa [show J + (w + 1) + (a₀ - (J + (w + 1))) = a₀ by omega])
    exact ⟨w + 1 + (a₀ - (J + (w + 1))), hu, by omega, by omega, by omega⟩

end SkewRestorationClock.Ribbon
