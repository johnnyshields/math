/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Periods.ShortWindow

/-!
# `lem:short-window-row`: the reflection of the visible increment

The hypothesis `reflected` of `short_window_row_of_forward` follows from skewness of the entries
about `c` and their period `b`, with `A = c - R`.
-/

namespace SkewExistenceAyb.History

variable {K : Type*} [AddCommGroup K]

/-- **The reflection `j ↦ n + i + e - j` preserves the increment**, `n = t - R`. -/
theorem increment_reflect (C : ℤ → ℤ → K) (b c e t R i j : ℤ)
    (skew : ∀ x y, C x y = -C (c - y) (c - x)) (period : ∀ x y, C (x + b) (y + b) = C x y) :
    let Δ : ℤ → K := fun k => C (c - R - k + (t + i)) (c - R - k + e)
      - C (b - k + (t + i)) (b - k + e)
    Δ (t - R + i + e - j) = Δ j := by
  intro Δ
  have p : ∀ x y, C (b + x) (b + y) = C x y := fun x y => by
    rw [add_comm b x, add_comm b y, period]
  have shift : ∀ k u v : ℤ, C (b - k + u) (b - k + v) = C (u - k) (v - k) := by
    intro k u v
    rw [show b - k + u = b + (u - k) by ring, show b - k + v = b + (v - k) by ring, p]
  have h₁ : C (c - R - (t - R + i + e - j) + (t + i)) (c - R - (t - R + i + e - j) + e)
      = -C (b - j + (t + i)) (b - j + e) := by
    rw [skew, shift]
    congr 2 <;> ring
  have h₂ : C (b - (t - R + i + e - j) + (t + i)) (b - (t - R + i + e - j) + e)
      = -C (c - R - j + (t + i)) (c - R - j + e) := by
    rw [shift, skew]
    congr 2 <;> ring
  change C _ _ - C _ _ = C _ _ - C _ _
  rw [h₁, h₂]
  abel

/-- **`lem:short-window-row` for skew periodic entries, conditional on `incoming` and
`forward`**: every loss `e < j < n + i`, `j ≠ n + e`, `d ∤ i - j` has zero increment. -/
theorem short_window_row_of_skew (C : ℤ → ℤ → K) (b c d e t R i : ℤ)
    (skew : ∀ x y, C x y = -C (c - y) (c - x)) (period : ∀ x y, C (x + b) (y + b) = C x y)
    (incoming : ∀ x p, R < x → x < t → 0 < p → p < t - R →
      placementDiff C (c - R) b x p = 0)
    (forward : ∀ w, 0 < w → w < i → e < i - w → i - w ≠ t - R + e →
      placementDiff C (c - R) b (t + w) (i - w - e) = 0)
    (he : 0 ≤ e) {j : ℤ} (lower : e < j) (upper : j < t - R + i) (off : ¬d ∣ i - j)
    (center : j ≠ t - R + e) :
    C (c - R - j + (t + i)) (c - R - j + e) = C (b - j + (t + i)) (b - j + e) :=
  sub_eq_zero.1 <| short_window_row_of_forward C (c - R) b d e t R i
    (fun k => C (c - R - k + (t + i)) (c - R - k + e) - C (b - k + (t + i)) (b - k + e))
    (fun _ => rfl) (fun k _ _ => increment_reflect C b c e t R i k skew period)
    incoming forward he lower upper off center

/-- The hypotheses on the entries are satisfiable by a nonzero table. -/
example : ∃ C : ℤ → ℤ → ℤ, (∀ x y, C x y = -C (0 - y) (0 - x)) ∧
    (∀ x y, C (x + 5) (y + 5) = C x y) ∧ C 1 0 ≠ 0 := by
  refine ⟨fun x y => ((x : ZMod 5).val : ℤ) - ((-y : ZMod 5).val : ℤ), fun x y => ?_,
    fun x y => ?_, by decide⟩
  · simp
  · have h : (5 : ZMod 5) = 0 := by decide
    simp [h]

end SkewExistenceAyb.History
