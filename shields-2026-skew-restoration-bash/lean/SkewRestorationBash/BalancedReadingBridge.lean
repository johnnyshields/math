/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.BalancedPlacedCounts

/-!
# The readings of the half-turned mate

The true reading of `rotate H` has the diagram `rotate (rotate H) = H`, so it is the false reading
of `H`; likewise the false reading of `rotate H` is the true reading of `H`.  Reads with equal
diagrams are equal, so all their placed counts agree.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing

theorem NoTailRead.ext_diagram {n : ℕ} {R R' : NoTailRead n} (h : R.diagram = R'.diagram) :
    R = R' := by
  cases R; cases R'
  simp only at h
  subst h
  rfl

/-- The true reading of the half-turned mate is the false reading of the mate. -/
theorem oneTailOriginalRead_rotate_true {N : ℕ} {H : Diagram} (hH : IsConnectedSkew H)
    (hNH : span H = N + 1) :
    oneTailOriginalRead (rotate H) (isConnectedSkew_rotate hH) (span_rotate.trans hNH) true =
      oneTailOriginalRead H hH hNH false := by
  apply NoTailRead.ext_diagram
  simp [oneTailOriginalRead, rotate_rotate]

/-- The false reading of the half-turned mate is the true reading of the mate. -/
theorem oneTailOriginalRead_rotate_false {N : ℕ} {H : Diagram} (hH : IsConnectedSkew H)
    (hNH : span H = N + 1) :
    oneTailOriginalRead (rotate H) (isConnectedSkew_rotate hH) (span_rotate.trans hNH) false =
      oneTailOriginalRead H hH hNH true := by
  apply NoTailRead.ext_diagram
  simp [oneTailOriginalRead]

end SkewRestorationBash
