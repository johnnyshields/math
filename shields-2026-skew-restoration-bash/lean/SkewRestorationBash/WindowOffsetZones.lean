/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.StartShift

/-!
# Two windows with equal words and a constant height offset

If the closed words of a connected read agree on `[a₀, a₀ + d)` and `[b₀, b₀ + d)`, the heights of
the two windows differ by the constant `δ = h(b₀ - 1) - h(a₀ - 1)`.

* `δ = 0`: the starts shift (`start_shift_of_left_height`).
* `1 ≤ δ`: every height of the second window is at least two there, so the second window has no
  start at `b₀ + u`, `1 ≤ u ≤ d`.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

/-- **A constant height offset along two windows with equal words.** -/
theorem hwd_window_offset (D : Diagram) {a b d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hw : ∀ x < d, Xw D ((a + x : ℕ) : ℤ) = Xw D ((b + x : ℕ) : ℤ) ∧
      Yw D ((a + x : ℕ) : ℤ) = Yw D ((b + x : ℕ) : ℤ)) :
    ∀ u ≤ d, hwd D ((b : ℤ) + u - 1) = hwd D ((a : ℤ) + u - 1) +
      (hwd D ((b : ℤ) - 1) - hwd D ((a : ℤ) - 1)) := by
  intro u
  induction u with
  | zero => intro _; simp
  | succ u ih =>
    intro hu
    have h1 := ih (by omega)
    have h2 := hwd_succ D (k := (a : ℤ) + u - 1) (by omega)
    have h3 := hwd_succ D (k := (b : ℤ) + u - 1) (by omega)
    have e1 : (a : ℤ) + u - 1 + 1 = ((a + u : ℕ) : ℤ) := by push_cast; ring
    have e2 : (b : ℤ) + u - 1 + 1 = ((b + u : ℕ) : ℤ) := by push_cast; ring
    have e3 : (a : ℤ) + ((u + 1 : ℕ) : ℤ) - 1 = (a : ℤ) + u - 1 + 1 := by push_cast; ring
    have e4 : (b : ℤ) + ((u + 1 : ℕ) : ℤ) - 1 = (b : ℤ) + u - 1 + 1 := by push_cast; ring
    rw [e3, e4, h2, h3, h1]
    rw [e1, e2] at *
    have := hw u (by omega)
    rw [this.1, this.2]
    ring

/-- **No start in the second window when its heights are above those of the first.** -/
theorem window_no_start_of_pos_offset {N : ℕ} (R : NoTailRead N) (hR : IsConnectedSkew R.diagram)
    {D : CornerGluing.Diagram} {hD : CornerGluing.IsConnectedSkew D} {a₀ b₀ d : ℕ}
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀)
    (hw : ∀ x < d, Xw R.diagram ((a₀ + x : ℕ) : ℤ) = Xw R.diagram ((b₀ + x : ℕ) : ℤ) ∧
      Yw R.diagram ((a₀ + x : ℕ) : ℤ) = Yw R.diagram ((b₀ + x : ℕ) : ℤ))
    (hδ : hwd R.diagram ((a₀ : ℤ) - 1) < hwd R.diagram ((b₀ : ℤ) - 1))
    (haN : a₀ + d ≤ N + 1) (hbN : b₀ + d ≤ N + 1) {u : ℕ} (hu1 : 1 ≤ u) (hu : u ≤ d) :
    ((b₀ + u : ℕ) : ℤ) ∉ selectedNativeBirthStarts (hD := hD)
      (SkewRibbonPeriod.toCornerProfile (cellProfile R.diagram).2) := by
  intro hmem
  obtain ⟨v, hv, -, hcv⟩ := start_cut_before R hR hmem
  have hvu : v = b₀ + u := by exact_mod_cast hv
  have hspan : (span R.diagram : ℤ) = ((N + 1 : ℕ) : ℤ) := by
    rw [SkewRibbonPeriod.span_eq_xi_zero hR]; exact R.top
  have hoff := hwd_window_offset R.diagram ha₀ hb₀ hw u hu
  have hpos := hwd_pos hR (k := (a₀ : ℤ) + u - 1) (by omega) (by omega)
  rw [hvu] at hcv
  have e : b₀ + u = (b₀ + u - 1) + 1 := by omega
  rw [e] at hcv
  have hlt : b₀ + u - 1 < span R.diagram := by omega
  have h1 := (physical_square_cut_after_iff_word_height hR hlt).mp hcv
  have e2 : (((b₀ + u - 1 : ℕ)) : ℤ) = (b₀ : ℤ) + u - 1 := by omega
  rw [e2] at h1
  omega

end SkewRestorationBash
