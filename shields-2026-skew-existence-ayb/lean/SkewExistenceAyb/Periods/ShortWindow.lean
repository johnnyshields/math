/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# `lem:short-window-row`: reduction to the forward incoming comparisons

At a loss `j` write `w = i - j`, `w' = j - n - e` and `p = j - e`.  The increment
`P_{t+i}(A - j) - P_{t+i}(b - j)` of `eq:column-lists` is the difference `𝒥(t + w, p)` of the two
placements, and the reflection `j ↦ n + i + e - j` exchanges `w` and `w'`.  So the lemma follows
from the comparisons `𝒥 = 0` at incoming distance below `n` together with the comparisons at
`x = t + w` above the fresh position `t`.
-/

namespace SkewExistenceAyb

variable {K : Type*} [AddCommGroup K]

/-- `𝒥(x, p) = [C]_{A+x, A-p} - [C]_{b+x, b-p}`. -/
def placementDiff (C : ℤ → ℤ → K) (A b x p : ℤ) : K := C (A + x) (A - p) - C (b + x) (b - p)

/-- The increment of the list `P_u(h) = [C]_{h+u, h+e}` between `b - j` and `A - j`, at grade
`u = t + i`, is `𝒥(t + (i - j), j - e)`. -/
theorem increment_eq_placementDiff (C : ℤ → ℤ → K) (A b e t i j : ℤ) :
    C (A - j + (t + i)) (A - j + e) - C (b - j + (t + i)) (b - j + e)
      = placementDiff C A b (t + (i - j)) (j - e) := by
  unfold placementDiff
  congr 2 <;> ring

/-- **`lem:short-window-row`, conditional on `forward`.**  Here `n = t - R`.

* `reflected`: the reflection `j ↦ n + i + e - j` preserves the increment.
* `incoming`: `𝒥(x, p) = 0` for `R < x < t` and `0 < p < n`, the comparison of the two equal
  negative solutions.
* `forward`: `𝒥(t + w, i - w - e) = 0` for `0 < w < i`, the comparison which the equal
  compensated rows on the two gaps are to give.

Then every loss `e < j < n + i`, `j ≠ i`, `j ≠ n + e` has zero increment. -/
theorem short_window_row_of_forward (C : ℤ → ℤ → K) (A b d e t R i : ℤ) (Δ : ℤ → K)
    (hΔ : ∀ j, Δ j = C (A - j + (t + i)) (A - j + e) - C (b - j + (t + i)) (b - j + e))
    (reflected : ∀ j, e < j → j < t - R + i → Δ (t - R + i + e - j) = Δ j)
    (incoming : ∀ x p, R < x → x < t → 0 < p → p < t - R → placementDiff C A b x p = 0)
    (forward : ∀ w, 0 < w → w < i → e < i - w → i - w ≠ t - R + e →
      placementDiff C A b (t + w) (i - w - e) = 0)
    (he : 0 ≤ e) {j : ℤ} (lower : e < j) (upper : j < t - R + i) (off : ¬d ∣ i - j)
    (center : j ≠ t - R + e) : Δ j = 0 := by
  have hne : i - j ≠ 0 := fun h => off (h ▸ dvd_zero d)
  have key : ∀ k, Δ k = placementDiff C A b (t + (i - k)) (k - e) := fun k => by
    rw [hΔ, increment_eq_placementDiff]
  have fwd : ∀ k, e < k → 0 < i - k → k ≠ t - R + e → i - k < i → Δ k = 0 := by
    intro k hk hw hc hwi
    have h := forward (i - k) hw hwi (by omega) (by omega)
    rw [key]
    rwa [show i - (i - k) - e = k - e by ring] at h
  rcases lt_or_gt_of_ne hne with hw | hw
  · rcases lt_or_gt_of_ne (sub_ne_zero.2 (show j - (t - R) ≠ e by omega)) with hw' | hw'
    · rw [key]
      exact incoming _ _ (by omega) (by omega) (by omega) (by omega)
    · rw [← reflected j lower upper]
      exact fwd _ (by omega) (by omega) (by omega) (by omega)
  · exact fwd j lower hw center (by omega)

/-- In the forward case with `w' > 0`, that is `n + e < j < i`, the bounds under which the
compensated row on the turn applies: `e < R` and `p = j - e < q - R`. -/
theorem short_window_forward_bounds {d e q t R i j : ℤ} (he : 0 ≤ e)
    (hdt : d ∣ t) (htq : d ∣ q) (hR : 0 ≤ R) (hRt : R < t) (htlt : t < q) (hi : i < d)
    (hw' : t - R + e < j) (hj : j < i) : e < R ∧ j - e < q - R := by
  have h1 : d ≤ t := Int.le_of_dvd (by omega) hdt
  have h2 : d ≤ q - t := Int.le_of_dvd (by omega) (Int.dvd_sub htq hdt)
  omega

/-- The hypotheses of `short_window_row_of_forward` are satisfiable together with a loss. -/
example : ∃ (C : ℤ → ℤ → ℤ) (A b d e t R i j : ℤ), 0 ≤ e ∧ e < j ∧ j < t - R + i ∧ ¬d ∣ i - j ∧
    j ≠ t - R + e ∧ (∀ x p, placementDiff C A b x p = 0) :=
  ⟨0, 0, 0, 2, 0, 2, 0, 2, 1, le_rfl, by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ _ => by simp [placementDiff]⟩

end SkewExistenceAyb
