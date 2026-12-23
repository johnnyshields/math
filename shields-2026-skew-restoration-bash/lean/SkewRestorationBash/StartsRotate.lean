/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.WindowOffsetZones
import SkewRestorationBash.PlacedRotate

/-!
# The native birth starts of a read and of its half-turn

A start `a` of a connected read `R` of span `N + 1` for a prime of span `B` is the position of a
complete placed copy ending at `a + B`; the half-turn carries it to the copy ending at
`N + 1 - a` and starting at `N + 1 - a - B`.  So `a` is a start of `R` exactly when
`N + 1 - B - a` is a start of the half-turn, with no condition on a window.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

/-- **A start of the read is a start of the half-turn at the reflected position.** -/
theorem start_rotate_mem {N : ℕ} (R R' : NoTailRead N) (hR : IsConnectedSkew R.diagram)
    (hR' : IsConnectedSkew R'.diagram) (hrot : R'.diagram = rotate R.diagram)
    {D : CornerGluing.Diagram} {hD : CornerGluing.IsConnectedSkew D} {a : ℤ}
    (ha : a ∈ selectedNativeBirthStarts (hD := hD)
      (SkewRibbonPeriod.toCornerProfile (cellProfile R.diagram).2)) :
    ((N : ℤ) + 1 - (CornerGluing.span D : ℤ) - a) ∈ selectedNativeBirthStarts (hD := hD)
      (SkewRibbonPeriod.toCornerProfile (cellProfile R'.diagram).2) := by
  obtain ⟨i, j, hia, hi0, hja, hpl⟩ := selected_start_placed_span R hR ha
  have hjN : j.val < N + 1 := j.isLt
  have hpl2 := placed_private_rotate R R' hR hrot (CornerGluing.cellSchur D hD.1) (i := i) (j := j)
    hi0 ⟨N + 1 - j.val, by omega⟩ ⟨N + 1 - i.val, by omega⟩ (by simp only; omega)
    (by simp only; omega) hpl
  have hmem := placed_prime_mem_starts (hD := hD) R' hR' ⟨N + 1 - j.val, by omega⟩
    ⟨N + 1 - i.val, by omega⟩ (by simp only; omega) hpl2
  have e : (((N + 1 - j.val : ℕ)) : ℤ) = (N : ℤ) + 1 - (CornerGluing.span D : ℤ) - a := by
    have h1 : j.val ≤ N + 1 := by omega
    rw [Nat.cast_sub h1]
    push_cast
    omega
  rw [← e]
  exact hmem

/-- **The starts of a read and of its half-turn correspond.** -/
theorem start_rotate_iff {N : ℕ} (R R' : NoTailRead N) (hR : IsConnectedSkew R.diagram)
    (hR' : IsConnectedSkew R'.diagram) (hrot : R'.diagram = rotate R.diagram)
    {D : CornerGluing.Diagram} {hD : CornerGluing.IsConnectedSkew D} (a : ℤ) :
    a ∈ selectedNativeBirthStarts (hD := hD)
        (SkewRibbonPeriod.toCornerProfile (cellProfile R.diagram).2) ↔
      ((N : ℤ) + 1 - (CornerGluing.span D : ℤ) - a) ∈ selectedNativeBirthStarts (hD := hD)
        (SkewRibbonPeriod.toCornerProfile (cellProfile R'.diagram).2) := by
  constructor
  · exact start_rotate_mem R R' hR hR' hrot
  · intro h
    have hrot' : R.diagram = rotate R'.diagram := by rw [hrot, rotate_rotate]
    have := start_rotate_mem R' R hR' hR hrot' h
    have e : (N : ℤ) + 1 - (CornerGluing.span D : ℤ) - ((N : ℤ) + 1 - (CornerGluing.span D : ℤ) - a) =
        a := by ring
    rwa [e] at this

end SkewRestorationBash
