/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.StartSeats
import SkewRestorationBash.PlacedWindowTranslate
import SkewRestorationBash.PlacedRotate

/-!
# The first private window of the half-turn reflects the first private window

For a whole `R` of span `N + 1 = M p + w` whose private windows `[w + 1 + j p, (j + 1) p)` carry
the same closed words and begin at square cuts, and whose half-turn is `R'`, a native birth start
`a` of `R` in the first private window reflects to the start `p + w - B - a` of `R'` in its first
private window: translate the placed copy to the last private window, then half-turn it.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

/-- **A private start reflects.** -/
theorem private_start_reflect {N M p w : ℕ} (R R' : NoTailRead N)
    (hR : IsConnectedSkew R.diagram) (hR' : IsConnectedSkew R'.diagram)
    (hrot : R'.diagram = rotate R.diagram) (hN : N + 1 = M * p + w) (hwp : w < p) (hM : 0 < M)
    (hcut : ∀ j, j < M → HasPhysicalSquareCutBefore R.diagram (j * p + w + 1))
    (hwords : ∀ j, j < M → ∀ i, i < p - w - 1 →
      Xw R.diagram ((w + 1 + j * p + i : ℕ) : ℤ) = Xw R.diagram ((w + 1 + i : ℕ) : ℤ) ∧
        Yw R.diagram ((w + 1 + j * p + i : ℕ) : ℤ) = Yw R.diagram ((w + 1 + i : ℕ) : ℤ))
    {D : CornerGluing.Diagram} {hD : CornerGluing.IsConnectedSkew D} {a : ℤ}
    (ha : a ∈ selectedNativeBirthStarts (hD := hD)
      (SkewRibbonPeriod.toCornerProfile (cellProfile R.diagram).2))
    (hlo : (w : ℤ) + 1 ≤ a) (hhi : a + (CornerGluing.span D : ℤ) + 1 ≤ p) :
    (p : ℤ) + w - (CornerGluing.span D : ℤ) - a ∈ selectedNativeBirthStarts (hD := hD)
      (SkewRibbonPeriod.toCornerProfile (cellProfile R'.diagram).2) := by
  obtain ⟨i, j, hia, hi0, hja, hpl⟩ := selected_start_placed_span R hR ha
  have hspanR : (span R.diagram : ℤ) = ((N + 1 : ℕ) : ℤ) := by
    rw [SkewRibbonPeriod.span_eq_xi_zero hR]; exact R.top
  have hspanN : span R.diagram = N + 1 := by exact_mod_cast hspanR
  have hij : j.val = i.val + (CornerGluing.span D) := by omega
  have hip : w + 1 ≤ i.val := by omega
  have hjp : j.val + 1 ≤ p := by omega
  have hMp : M * p = (M - 1) * p + p := by
    obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    simp [Nat.add_mul]
  have hjN : j.val + (M - 1) * p < N + 1 := by omega
  have hiN : i.val + (M - 1) * p < N + 1 := by omega
  -- the cuts and the words of the two windows
  have hc0 := hcut 0 hM
  have hcM := hcut (M - 1) (by omega)
  simp only [zero_mul, zero_add] at hc0
  have hspR : w < span R.diagram := by omega
  have hh0 : hwd R.diagram (((w + 1 : ℕ) : ℤ) - 1) =
      hwd R.diagram (((w + 1 + (M - 1) * p : ℕ) : ℤ) - 1) := by
    have e1 : (((w + 1 : ℕ) : ℤ) - 1) = ((w : ℕ) : ℤ) := by push_cast; ring
    have e2 : (((w + 1 + (M - 1) * p : ℕ) : ℤ) - 1) = (((M - 1) * p + w : ℕ) : ℤ) := by
      push_cast; ring
    rw [e1, e2]
    have c2 : HasPhysicalSquareCutBefore R.diagram (((M - 1) * p + w) + 1) := by
      have := hcM
      rwa [show (M - 1) * p + w + 1 = (M - 1) * p + w + 1 from rfl] at this
    rw [(physical_square_cut_after_iff_word_height hR hspR).mp hc0,
      (physical_square_cut_after_iff_word_height hR (by omega)).mp c2]
  have hpl1 := placed_private_translate R hR (CornerGluing.cellSchur D hD.1) (a := w + 1)
    (b := w + 1 + (M - 1) * p) (d := p - w - 1) (by omega) (by omega) hh0
    (fun x hx => by
      have := hwords (M - 1) (by omega) x hx
      exact ⟨this.1.symm, this.2.symm⟩)
    (i := i) (j := j) hip (by omega) ⟨i.val + (M - 1) * p, hiN⟩ ⟨j.val + (M - 1) * p, hjN⟩
    (by simp only; omega) (by simp only; omega) hpl
  have hi1 : 0 < i.val + (M - 1) * p := by omega
  have hj1 : j.val + (M - 1) * p < N + 1 := hjN
  have hpl2 := placed_private_rotate R R' hR hrot (CornerGluing.cellSchur D hD.1)
    (i := ⟨i.val + (M - 1) * p, hiN⟩) (j := ⟨j.val + (M - 1) * p, hjN⟩) hi1
    ⟨N + 1 - (j.val + (M - 1) * p), by omega⟩ ⟨N + 1 - (i.val + (M - 1) * p), by omega⟩
    (by simp only; omega) (by simp only; omega) hpl1
  have hmem := placed_prime_mem_starts (hD := hD) R' hR' ⟨N + 1 - (j.val + (M - 1) * p), by omega⟩
    ⟨N + 1 - (i.val + (M - 1) * p), by omega⟩ (by simp only; omega) hpl2
  have e : (((N + 1 - (j.val + (M - 1) * p) : ℕ)) : ℤ) =
      (p : ℤ) + w - (CornerGluing.span D : ℤ) - a := by
    have : N + 1 - (j.val + (M - 1) * p) = p + w - j.val := by omega
    rw [this]
    have h1 : j.val ≤ p + w := by omega
    rw [Nat.cast_sub h1]
    push_cast
    omega
  rw [← e]
  exact hmem

end SkewRestorationBash
