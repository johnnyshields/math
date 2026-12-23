/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Probes.CoveredWindowBlock
import SkewRestorationClock.Ribbon.Stationary

/-!
# The traces of the greatest-displacement blocks at the covered windows

Formalizes `shields-2026-skew-restoration-clock.tex`, «Private return» (`lem:private-return`,
proof): "The paired principal sums agree and are stationary by the source strip ... the greatest
displacement trace telescopes again".

`covered_window_trace`: the form of `covered_window_block_eq` for the private windows
`(w + 1) + j p`, `j = a + i`, of a large interval starting at `A = a p`: for every shift `v` the
trace of `shiftMat · (the mate's projection block at the window j)` is the trace of `shiftMat ·
(the trial's block at the window 0)`, when the trial's blocks are stationary (`stp`).  The trace
does not depend on `j` or on the component.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewRestorationClock.Operators SkewRestorationClock.Ribbon PowerSeries Matrix

variable {K : Type*} [Field K] {m : ℕ}

theorem covered_window_trace (L LT : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (H U UT : K⟦X⟧)
    {a i p w Wd D : ℕ} (hp2 : w + 2 ≤ p) (hw : a * p + (Wd + 1) ≤ m + 1)
    (hc1 : IsCut L (a * p)) (hc2 : IsCut L (a * p + (Wd + 1)))
    (hd1 : IsCut LT (a * p)) (hd2 : IsCut LT (a * p + (Wd + 1)))
    (hL : blk L (a * p) (a * p) (Wd + 1) = blk LT (a * p) (a * p) (Wd + 1))
    (hUT : constantCoeff UT ≠ 0) (hwin : (w + 1) + i * p + (p - w - 2 + 1) ≤ Wd + 1)
    (hS0 : coeff 0 (U * UT⁻¹)⁻¹ = 1) (hR0 : coeff 0 (U * UT⁻¹) = 1)
    (hD1 : (i + 1) * p ≤ D) (hD2 : Wd + 1 ≤ D + (w + 1) + i * p)
    (hSg : ∀ d, d < D → ¬ p ∣ d → coeff d (U * UT⁻¹)⁻¹ = 0)
    (hRg : ∀ d, d < D → ¬ p ∣ d → coeff d (U * UT⁻¹) = 0)
    (hcross : ∀ i' i'' x y, i' < i'' → x ≤ Wd → y ≤ Wd →
      InWindow (w + 1) (p - w - 2 + 1) p i' x → InWindow (w + 1) (p - w - 2 + 1) p i'' y →
      ext (projOpOf LT H UT) (a * p + x) (a * p + y) = 0)
    (hstp : blk (projOpOf LT H UT) ((w + 1) + (a + i) * p) ((w + 1) + (a + i) * p)
        (p - w - 2 + 1) = blk (projOpOf LT H UT) (w + 1) (w + 1) (p - w - 2 + 1))
    (v : ℕ) :
    Matrix.trace (shiftMat (p - w - 2 + 1) v *
        blk (projOpOf L H U) ((w + 1) + (a + i) * p) ((w + 1) + (a + i) * p) (p - w - 2 + 1)) =
      Matrix.trace (shiftMat (p - w - 2 + 1) v *
        blk (projOpOf LT H UT) (w + 1) (w + 1) (p - w - 2 + 1)) := by
  have e : (w + 1) + (a + i) * p = a * p + ((w + 1) + i * p) := by ring
  have h := covered_window_block_eq L LT H U UT (A := a * p) (w := Wd) (a' := w + 1)
    (ℓ := p - w - 2 + 1) (i := i) (p := p) hw hc1 hc2 hd1 hd2 hL hUT (by omega) (by omega) hwin
    hS0 hR0 hD1 hD2 hSg hRg hcross
  rw [e] at hstp ⊢
  rw [h, hstp]

end SkewRestorationClock.Probes
