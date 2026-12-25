/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Clocks.Partners

/-!
# The second class, the blanks and the windows

The passage in `prop:stopped-period` from the first gridded class to the second by reflection,
the transport of the actual zero pads by a period, and the form of the partner steps consumed by
`TerminalInput`.
-/

namespace SkewExistenceAyb

variable {K : Type*} [Field K]

/-- **The second class by reflection.**  A step `d` of the list of grade `t` on a set of sites is
a step at every site whose reflected landing lies in that set. -/
theorem reflected_step {V : ℤ → ℤ → K} {M₀ : ℕ} (refl : ∀ v i, V v i = -V v (M₀ - v - i))
    {t d : ℤ} {S : Set ℤ} (step : ∀ w ∈ S, V t (w + d) = V t w) {w : ℤ}
    (hw : (M₀ : ℤ) - t - w - d ∈ S) : V t (w + d) = V t w := by
  have h := step _ hw
  rw [show (M₀ : ℤ) - t - w - d + d = M₀ - t - w by ring] at h
  rw [refl t (w + d), refl t w, show (M₀ : ℤ) - t - (w + d) = M₀ - t - w - d by ring, ← h]

/-- **The actual blanks** of a chronological table: a negative exponent. -/
theorem chronTab_blank (X : ℕ → ℕ → K) (M₀ : ℕ) {u i : ℤ} (h : i + u < 0 ∨ (M₀ : ℤ) < i) :
    chronTab X M₀ u i = 0 := by
  unfold chronTab
  rcases h with h | h
  · exact zent_neg_right X h
  · exact zent_neg_left X (by omega)

/-- **The blanks descend.**  A list with the period `E` on a set of sites vanishes at every site
of the set congruent to one where it vanishes. -/
theorem blank_of_period {F : ℤ → K} {S : Set ℤ} {E : ℤ}
    (per : ∀ w ∈ S, ∀ w' ∈ S, E ∣ w - w' → F w = F w') {w z : ℤ} (hw : w ∈ S) (hz : z ∈ S)
    (cong : E ∣ w - z) (blank : F z = 0) : F w = 0 :=
  (per w hw z hz cong).trans blank

/-- The partner steps of the second history, on any window below `R - s`. -/
theorem SecondPartnerData.periodReg {U V : ℤ → ℤ → K} {M₀ N H α β p h P R smax : ℕ}
    {T : Set ℤ} (D : SecondPartnerData U V M₀ N H α β p h P R smax T) {s R' : ℕ}
    (hs : s ≤ smax) (hR : R' + s ≤ R) : PeriodReg (V s) s p h R' :=
  periodReg_of_step D.period_grid fun w w0 wR r => D.step s hs w w0 (by omega) r

/-- The partner steps of the first history, on any window below `R - t`. -/
theorem FirstPartnerData.periodReg [CharZero K] {U V : ℤ → ℤ → K}
    {M₀ N H α β p q h P P₀ R tmax : ℕ} {hU : ℤ} {T : Set ℤ}
    (D : FirstPartnerData U V M₀ N H α β p q h P P₀ R tmax hU T) {t R' : ℕ}
    (ht : t ≤ tmax) (hR : R' + t ≤ R) : PeriodReg (U t) t p h R' :=
  periodReg_of_step D.period_grid fun w w0 wR r => D.step t ht w w0 (by omega) r

end SkewExistenceAyb
