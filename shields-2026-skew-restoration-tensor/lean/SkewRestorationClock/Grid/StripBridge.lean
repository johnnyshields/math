/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/StripBridge.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Strip.Shape

/-!
# `lem:extension` from the strip lemma

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:extension`) with the trial of «Inputs of a marked strip» (`lem:strip`).

`lem_extension_of_strip` is `Grid.lem_extension_core` for the board of the composition
`A ∘_ω E` (the mate's layout), the trial `U_{R ∘ L} · l(z^p)` of a row outer `R`
(`Strip.stripShape_of_strip` supplies `StripShape`), the flags `Y_c`, `X_c` of the coarse child
`[a, a + l]` of `A`.  What remains as hypotheses: the cut of the board at the end of the interval
(`hcut`), the equal cardinality and nonsingularity of the coarse square of the flags (`hcard`,
`hns`: independence of the coarse letters `c_j`), and the grid below the interval (`hbelow`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Strip PowerSeries

variable {ω : MarkedInner} {s t p : ℕ}

/-- **`lem:extension` from `lem:strip`.**  The ratio `U_{A∘E} / (U_{R∘L} l(z^p))` of the board of
the composition `A ∘_ω E` to the trial, gridded strictly before the blocks `[a, a + l]`, is gridded
through the end `(a + l) p + w` of the interval. -/
theorem lem_extension_of_strip (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {A R : Diagram} (hA : IsConnectedSkew A) (hR : IsConnectedSkew R)
    {M N a l : ℕ} (hspA : span A = M) (hspR : span R = N) (hMN : M < N) (ha : 0 < a)
    (hal : a + l < M) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {lc c : LambdaField⟦X⟧}
    (hσ : coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) ≠ 0)
    (hHc : ∀ i, coeff i c = coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
      coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)))
    (hlc : constantCoeff lc = 1)
    (hcut : IsCut (Prof.properPaddedInverse (cellProfile (ω.compose A)).2)
      ((a + l) * p + ω.width + 1))
    (hcard : ((Finset.range (l + 1)).filter fun j => wordY A (a + j) = 1).card =
      ((Finset.range (l + 1)).filter fun j => wordX A (a + j) = 1).card)
    (hns : CoarseNonsingular c ((Finset.range (l + 1)).filter fun j => wordY A (a + j) = 1)
      ((Finset.range (l + 1)).filter fun j => wordX A (a + j) = 1))
    (hbelow : GriddedBelow p (a * p) (diagU (ω.compose A) *
      (diagU (ω.compose R) * gridExpand p lc)⁻¹)) :
    GriddedBelow p ((a + l) * p + ω.width + 1) (diagU (ω.compose A) *
      (diagU (ω.compose R) * gridExpand p lc)⁻¹) := by
  have hp0 : p ≠ 0 := by omega
  obtain ⟨hsp, htp⟩ := phases_lt hω hp hph
  have hsA := span_compose_nat hω hp hA
  rw [hspA] at hsA
  have hMp : (a + l + 1) * p ≤ M * p := Nat.mul_le_mul_right p hal
  rw [Nat.add_mul, one_mul] at hMp
  have hsh := stripShape_of_strip (lc := lc) hω hp hf hph hA hR hspA hspR hMN ha hal hRrow hσ hHc
  have hg0 : constantCoeff (gridExpand p lc) = 1 := by
    have := coeff_gridExpand_mul_left (Nat.pos_of_ne_zero hp0) lc 0
    rw [zero_mul, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply] at this
    rw [this, hlc]
  have hT0 : constantCoeff (diagU (ω.compose R) * gridExpand p lc) = 1 := by
    rw [map_mul, constantCoeff_diagU, hg0, one_mul]
  have hspan : Prof.span (cellProfile (ω.compose A)).2 = M * p + ω.width := by
    rw [span_cellProfile (hω.isConnectedSkew_compose hA), hsA]
  exact lem_extension_core hp0 ha htp hsp (Prof.isPaddedInverse_properPaddedInverse _)
    (Prof.properPadded_zero_notMem _) (by rw [hspan]; omega) hcut hT0 hcard hns hlc hsh hbelow

end SkewRestorationClock.Grid
