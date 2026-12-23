/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleWindowFlags

/-!
# From the conclusion of a run to the equal label sets of a node

`gap_run_returns` concludes that the diagonal and upper triangle of `A₁ (s + i) - F₁` vanish for
every node `i ≤ L` of the run.  If `A₁ (s + i)` is the normalized block of the actual window `W` at
that node and `F₁` the normalized block of the reference window `U`, the equality of the diagonal and
upper entries gives the equal flag sets of the two windows (`window_flags_eq_of_upper_bands`), which
is the `hflags` input of `gapPositions_of_numerator`.
-/

namespace SkewRestorationBash

open SkewCornerDescent.Matrix

/-- **The equal label sets of a node from the run's conclusion.** -/
theorem window_flags_of_run_conclusion
    {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X} (c : SelectedCoordinate X hX)
    {N M d : ℕ} {I I₀ J J' : Type*}
    [Fintype I] [Fintype I₀] [Fintype J] [Fintype J'] [DecidableEq I] [DecidableEq I₀]
    [DecidableEq J] [DecidableEq J']
    {r s : J ↪ Fin (d + 1)} {r' s' : J' ↪ Fin (d + 1)}
    (W : ResidueChildWindow c N (d + 1) I J r s)
    (U : ResidueChildWindow c M (d + 1) I₀ J' r' s')
    (G : (Matrix (Fin N) (Fin N) (OtherField c.top))ˣ)
    (Gref : (Matrix (Fin M) (Fin M) (OtherField c.top))ˣ)
    (hG : (↑G : Matrix (Fin N) (Fin N) (OtherField c.top)).IsLowerTriangular)
    (hR : (↑Gref : Matrix (Fin M) (Fin M) (OtherField c.top)).IsLowerTriangular)
    (A F : Matrix (Fin (d + 1)) (Fin (d + 1)) (OtherField c.top))
    (hA : A = (normalizedInverse G W.negative).submatrix (strideWindow W.fits) (strideWindow W.fits))
    (hF : F = (normalizedInverse Gref U.negative).submatrix (strideWindow U.fits)
      (strideWindow U.fits))
    (hrun : ∀ a b : Fin (d + 1), a.val ≤ b.val → (A - F) a b = 0) :
    Set.range r = Set.range r' ∧ Set.range s = Set.range s' := by
  refine window_flags_eq_of_upper_bands c W U G Gref hG hR fun i j hij => ?_
  have h := hrun i j (Fin.le_def.mp hij)
  rw [Matrix.sub_apply, sub_eq_zero, hA, hF] at h
  exact h

end SkewRestorationBash
