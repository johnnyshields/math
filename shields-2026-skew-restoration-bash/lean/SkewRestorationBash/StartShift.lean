/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.StartsWindowShift

/-!
# Shifting a native birth start between two windows of equal words

If the closed words of a connected read agree on `[a₀, a₀ + d)` and `[b₀, b₀ + d)`, and the heights
agree just before the two windows, a native birth start whose whole block lies in the first window
is a start at the shifted position of the second.  A start has a square cut before it.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

/-- **The shift of a start between two windows whose heights agree at the left end.** -/
theorem start_shift_of_left_height {N : ℕ} (R : NoTailRead N) (hR : IsConnectedSkew R.diagram)
    {D : CornerGluing.Diagram} {hD : CornerGluing.IsConnectedSkew D} {a₀ b₀ d : ℕ}
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀)
    (h0 : hwd R.diagram ((a₀ : ℤ) - 1) = hwd R.diagram ((b₀ : ℤ) - 1))
    (hw : ∀ x < d, Xw R.diagram ((a₀ + x : ℕ) : ℤ) = Xw R.diagram ((b₀ + x : ℕ) : ℤ) ∧
      Yw R.diagram ((a₀ + x : ℕ) : ℤ) = Yw R.diagram ((b₀ + x : ℕ) : ℤ))
    (hbN : b₀ + d ≤ N + 1) {a : ℤ}
    (ha : a ∈ selectedNativeBirthStarts (hD := hD)
      (SkewRibbonPeriod.toCornerProfile (cellProfile R.diagram).2))
    (hlo : (a₀ : ℤ) ≤ a) (hhi : a + (CornerGluing.span D : ℤ) < (a₀ : ℤ) + d) :
    a + b₀ - a₀ ∈ selectedNativeBirthStarts (hD := hD)
      (SkewRibbonPeriod.toCornerProfile (cellProfile R.diagram).2) := by
  obtain ⟨i, j, hia, hi0, hja, hpl⟩ := selected_start_placed_span R hR ha
  have hjN : j.val - a₀ + b₀ < N + 1 := by omega
  have hiN : i.val - a₀ + b₀ < N + 1 := by omega
  have hpl' := placed_private_translate R hR (CornerGluing.cellSchur D hD.1) ha₀ hb₀ h0 hw
    (i := i) (j := j) (by omega) (by omega) ⟨i.val - a₀ + b₀, hiN⟩ ⟨j.val - a₀ + b₀, hjN⟩
    (by simp only; omega) (by simp only; omega) hpl
  have hmem := placed_prime_mem_starts (hD := hD) R hR ⟨i.val - a₀ + b₀, hiN⟩
    ⟨j.val - a₀ + b₀, hjN⟩ (by simp only; omega) hpl'
  have e : ((i.val - a₀ + b₀ : ℕ) : ℤ) = a + b₀ - a₀ := by omega
  simpa [e] using hmem

/-- **A start has a square cut before it.** -/
theorem start_cut_before {N : ℕ} (R : NoTailRead N) (hR : IsConnectedSkew R.diagram)
    {D : CornerGluing.Diagram} {hD : CornerGluing.IsConnectedSkew D} {a : ℤ}
    (ha : a ∈ selectedNativeBirthStarts (hD := hD)
      (SkewRibbonPeriod.toCornerProfile (cellProfile R.diagram).2)) :
    ∃ u : ℕ, (u : ℤ) = a ∧ 0 < u ∧ HasPhysicalSquareCutBefore R.diagram u := by
  obtain ⟨i, j, hia, hi0, hja, U, hU, hπ, hj, cL, cR, hW⟩ := selected_start_placed_span R hR ha
  exact ⟨i.val, hia, hi0, cL⟩

end SkewRestorationBash
