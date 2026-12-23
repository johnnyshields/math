/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PlacedWindowTranslate
import SkewRestorationBash.StartSeats
import SkewRestorationBash.SelectedPlacedCount

/-!
# Native birth starts shift between two windows with equal words

If the closed words of a connected read agree on `[a₀, a₀ + d)` and `[b₀, b₀ + d)` and the read has
square cuts before `a₀ + d` and `b₀ + d`, then a native birth start `a ∈ [a₀, a₀ + d)` is a start
exactly when `a + b₀ - a₀` is: the heights agree at the window ends, hence throughout, and a placed
copy inside one window is a placed copy inside the other.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

/-- **One direction of the shift of the starts.** -/
theorem start_window_shift_mem {N : ℕ} (R : NoTailRead N) (hR : IsConnectedSkew R.diagram)
    {D : CornerGluing.Diagram} {hD : CornerGluing.IsConnectedSkew D} {a₀ b₀ d : ℕ}
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀)
    (hw : ∀ x < d, Xw R.diagram ((a₀ + x : ℕ) : ℤ) = Xw R.diagram ((b₀ + x : ℕ) : ℤ) ∧
      Yw R.diagram ((a₀ + x : ℕ) : ℤ) = Yw R.diagram ((b₀ + x : ℕ) : ℤ))
    (hcA : HasPhysicalSquareCutBefore R.diagram (a₀ + d))
    (hcB : HasPhysicalSquareCutBefore R.diagram (b₀ + d)) (haN : a₀ + d ≤ N + 1)
    (hbN : b₀ + d ≤ N + 1)
    (hd : 0 < d) {a : ℤ}
    (ha : a ∈ selectedNativeBirthStarts (hD := hD)
      (SkewRibbonPeriod.toCornerProfile (cellProfile R.diagram).2))
    (hlo : (a₀ : ℤ) ≤ a) (hhi : a < (a₀ : ℤ) + d) :
    a + b₀ - a₀ ∈ selectedNativeBirthStarts (hD := hD)
      (SkewRibbonPeriod.toCornerProfile (cellProfile R.diagram).2) := by
  have hseat := selected_start_seat R hR ha hcA hhi
  obtain ⟨i, j, hia, hi0, hja, hpl⟩ := selected_start_placed_span R hR ha
  have hspan : (span R.diagram : ℤ) = ((N + 1 : ℕ) : ℤ) := by
    rw [SkewRibbonPeriod.span_eq_xi_zero hR]; exact R.top
  have hend : ∀ L : ℕ, HasPhysicalSquareCutBefore R.diagram L → 0 < L → L ≤ N + 1 →
      hwd R.diagram ((L : ℤ) - 1) = 1 := by
    intro L hL hL0 hLN
    have e : L = (L - 1) + 1 := by omega
    rw [e] at hL
    have := (physical_square_cut_after_iff_word_height hR (w := L - 1) (by omega)).mp hL
    have e2 : (((L - 1 : ℕ)) : ℤ) = (L : ℤ) - 1 := by omega
    rwa [e2] at this
  have h1 : hwd R.diagram ((a₀ : ℤ) + d - 1) = hwd R.diagram ((b₀ : ℤ) + d - 1) := by
    have e1 := hend (a₀ + d) hcA (by omega) haN
    have e2 := hend (b₀ + d) hcB (by omega) hbN
    push_cast at e1 e2
    rw [e1, e2]
  have hT := hwd_window_transport_back (D := R.diagram) ha₀ hb₀ h1 hw 0 (Nat.zero_le _)
  simp only [Nat.cast_zero, add_zero] at hT
  have hij : j.val + 1 ≤ a₀ + d := by omega
  have hjN : j.val - a₀ + b₀ < N + 1 := by omega
  have hiN : i.val - a₀ + b₀ < N + 1 := by omega
  have hpl' := placed_private_translate R hR (CornerGluing.cellSchur D hD.1) ha₀ hb₀ hT hw
    (i := i) (j := j) (by omega) hij ⟨i.val - a₀ + b₀, hiN⟩ ⟨j.val - a₀ + b₀, hjN⟩
    (by simp only; omega) (by simp only; omega) hpl
  have hmem := placed_prime_mem_starts (hD := hD) R hR ⟨i.val - a₀ + b₀, hiN⟩
    ⟨j.val - a₀ + b₀, hjN⟩ (by simp only; omega) hpl'
  have e : ((i.val - a₀ + b₀ : ℕ) : ℤ) = a + b₀ - a₀ := by omega
  simpa [e] using hmem

/-- **The shift of the starts between two windows with equal words.** -/
theorem start_window_shift_iff {N : ℕ} (R : NoTailRead N) (hR : IsConnectedSkew R.diagram)
    {D : CornerGluing.Diagram} {hD : CornerGluing.IsConnectedSkew D} {a₀ b₀ d : ℕ}
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀)
    (hw : ∀ x < d, Xw R.diagram ((a₀ + x : ℕ) : ℤ) = Xw R.diagram ((b₀ + x : ℕ) : ℤ) ∧
      Yw R.diagram ((a₀ + x : ℕ) : ℤ) = Yw R.diagram ((b₀ + x : ℕ) : ℤ))
    (hcA : HasPhysicalSquareCutBefore R.diagram (a₀ + d))
    (hcB : HasPhysicalSquareCutBefore R.diagram (b₀ + d)) (haN : a₀ + d ≤ N + 1)
    (hbN : b₀ + d ≤ N + 1) (hd : 0 < d) {a : ℤ} (hlo : (a₀ : ℤ) ≤ a) (hhi : a < (a₀ : ℤ) + d) :
    a ∈ selectedNativeBirthStarts (hD := hD)
        (SkewRibbonPeriod.toCornerProfile (cellProfile R.diagram).2) ↔
      a + b₀ - a₀ ∈ selectedNativeBirthStarts (hD := hD)
        (SkewRibbonPeriod.toCornerProfile (cellProfile R.diagram).2) := by
  constructor
  · intro h
    exact start_window_shift_mem R hR ha₀ hb₀ hw hcA hcB haN hbN hd h hlo hhi
  · intro h
    have := start_window_shift_mem (hD := hD) R hR hb₀ ha₀ (fun x hx => ⟨(hw x hx).1.symm,
      (hw x hx).2.symm⟩) hcB hcA hbN haN hd h (by omega) (by omega)
    have e : a + b₀ - a₀ + a₀ - b₀ = a := by ring
    simpa [e] using this

end SkewRestorationBash
