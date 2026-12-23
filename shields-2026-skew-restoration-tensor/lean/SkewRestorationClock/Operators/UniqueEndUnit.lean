/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/UniqueEndUnit.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.UniqueEndLoss
import SkewRestorationClock.Ribbon.Homog.UnitDrop

/-!
# The loss path at span zero (the unit color)

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`): "For units use the same tests with the actual indicator values in
place of residues."

`unique_end_loss_starts_unit` is `unique_end_loss_starts` for the unit color `s = 1`, `σ = 0`,
`c = w` (the starts of the color `1` are the isolated units, `startsColor e 1`): the reflection is
`turn_indicator_unit`, the terminal copy `terminal_copy_lost_unit` and `terminal_copy_retained_unit`.
The fit input is vacuous (`σ = 0`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Ribbon.Homog PowerSeries Finset

theorem unique_end_loss_starts_unit {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (p M w : ℕ) (hM : 2 ≤ M) (hm : m = M * p + w)
    (hcut : ∀ i, i ≤ M → ∀ c : C, ((c : Fin (m + 1)) : ℕ) < (M - i) * p →
      ((e c : Fin (m + 1)) : ℕ) < (M - i) * p)
    (hfirst : SignPath (range (w + 1))
      (fun l => startInd (startsColor e 1) p 1 l - startInd (startsColor e 1) p 0 l)
      (2 * startInd (startsColor e 1) p 1 0 - 1))
    (hz0 : (startInd (startsColor e 1) p 1 0 - startInd (startsColor e 1) p 0 0) ^ 2 =
      (2 * startInd (startsColor e 1) p 1 0 - 1) *
        (startInd (startsColor e 1) p 1 0 - startInd (startsColor e 1) p 0 0))
    (hint : ∀ i, 1 ≤ i → i + 1 < M →
      SignPath (range (w + 1))
        (fun l => startInd (startsColor e 1) p (i + 1) l - startInd (startsColor e 1) p i l)
        (2 * startInd (startsColor e 1) p 1 0 - 1))
    (hopp : ∀ k, 1 ≤ k → k ≤ w →
      startInd (startsColor (turnPair e) 1) p 1 k - startInd (startsColor (turnPair e) 1) p 0 k =
        -(startInd (startsColor e 1) p 1 k - startInd (startsColor e 1) p 0 k))
    (hcomp : startInd (startsColor (turnPair e) 1) p 1 0 =
      1 - startInd (startsColor e 1) p 1 0)
    (h0C : (0 : Fin (m + 1)) ∉ C) (hlastI : Fin.last m ∉ I) (hown : w ∈ startsColor e 1)
    (hcompl : ∀ i, 1 ≤ i → i < M → i * p ∉ startsColor e 1 → i * p ∈ startsColor (turnPair e) 1)
    (htot : TotalDrop e 1 p M w) :
    ∀ i < M, ∀ l ∈ range (w + 1), ¬ (i = M - 1 ∧ l = w) →
      startInd (startsColor e 1) p (i + 1) l = startInd (startsColor e 1) p i l := by
  classical
  have hc0 : 0 + w = w := by omega
  refine unique_end_loss_refl w w M hM (by omega) (startInd (startsColor e 1) p)
    (startInd (startsColor (turnPair e) 1) p) (fun i l => startInd_zero_or_one _ p i l)
    (fun i hi l hl hlw => absurd hlw (by omega)) hfirst hz0 hint (fun i hi l hl => ?_) hopp hcomp
    ?_ ?_ ?_ ?_
  · have := turn_indicator_unit he hweak (i := i) (j := M - i) (p := p) (w := w)
      (by rw [hm]; have : i * p + (M - i) * p = M * p := by rw [← add_mul]; congr 1; omega
          omega) (hcut i hi) (l := l) (by omega)
    unfold startInd
    have h2 : l ≤ w ∧ (M - i) * p + (w - l) ∈ startsColor e 1 ↔
        (M - i) * p + (w - l) ∈ startsColor e 1 := ⟨fun h => h.2, fun h => ⟨hl, h⟩⟩
    by_cases hh : (M - i) * p + (w - l) ∈ startsColor e 1
    · rw [if_pos (this.mpr (h2.mpr hh)), if_pos hh]
    · rw [if_neg (fun h' => hh (h2.mp (this.mp h'))), if_neg hh]
  · unfold startInd; rw [if_neg (by simpa using zero_notMem_startsColor 1 h0C)]
  · refine ⟨?_, ?_⟩
    · unfold startInd; rw [if_pos (by simpa using hown)]
    · unfold startInd
      rw [if_neg (terminal_copy_lost_unit he hweak hc0 hm (by simpa using hcut 0 (by omega))
        hlastI)]
  · intro hz
    have hzero : ∀ i, 1 ≤ i → i < M → i * p ∉ startsColor e 1 := fun i hi1 hiM h => by
      have := hz i hi1 hiM
      unfold startInd at this
      rw [if_pos (by simpa using h)] at this
      exact one_ne_zero this
    intro i hi1 hiM
    have := terminal_copy_retained_unit he hweak (c := w) hc0 hm
      (fun i hi c' hc' => by
        have := hcut (M - i) (by omega) c' (by rwa [show M - (M - i) = i by omega])
        rwa [show M - (M - i) = i by omega] at this) hzero hcompl i hi1 hiM
    unfold startInd; rw [if_pos this]
  · rw [sum_startInd, sum_startInd]
    have := htot
    unfold TotalDrop at this
    simp only [zero_mul, zero_add, zero_le, true_and] at this ⊢
    exact_mod_cast this

end SkewRestorationClock.Operators
