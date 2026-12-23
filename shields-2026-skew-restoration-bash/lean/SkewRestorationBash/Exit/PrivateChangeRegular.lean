/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MarkedChangeEnergyLocals
import SkewRestorationBash.Exit.BiasEntryEq

/-!
# Offset-`B` entries of adjacent window changes are regular at a prime with a regular normalizer

For windows `A j = noTailWindow R (a j) (w' + 1)` of one read, with no entry of an adjacent change
above the offset `B > 0`, and a selected coordinate `c` for which the stride-one coefficient at the
offset `B` is the image of a regular element: every offset-`B` entry of every adjacent change is the
image of an element regular at `c`.  The energy identity of the traces gives that the residues of the
monic-cleared diagonal entries have sum of squares zero, and the residue field is formally real.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

/-- **Every offset-`B` entry of an adjacent window change is regular at a coordinate whose
stride-one coefficient is regular.** -/
theorem window_change_entry_regular_of_normalizer {D : CornerGluing.Diagram}
    {hD : CornerGluing.IsConnectedSkew D} (c : SelectedCoordinate D hD) {N M w' w : ℕ}
    (R : NoTailRead N) (hR : IsConnectedSkew R.diagram) (a : ℕ → ℕ)
    (ha : ∀ j < M, a j + (w' + 1) ≤ N + 1) (ha0 : ∀ j < M, 0 < a j)
    (hc0 : ∀ j < M, HasPhysicalSquareCutBefore R.diagram (a j))
    (hc1 : ∀ j < M, HasPhysicalSquareCutBefore R.diagram (a j + (w' + 1)))
    (cc : ℕ → ℕ → CohField)
    (obs : BalancedPrivateTraces (fun j => noTailWindow R (a j) (w' + 1)) cc M w)
    (B : ℕ) (hB0 : 0 < B) (hB : B < w' + 1)
    (hUpper : ∀ j, j + 1 < M → BalancedPrivateUpperCut B
      (noTailWindow R (a (j + 1)) (w' + 1) - noTailWindow R (a j) (w' + 1)))
    (z0 : c.RegularRing)
    (hz0 : positiveRawEmbedding (c.regularEmbedding z0) = cc 1 B)
    (j : ℕ) (hj : j + 1 < M) (i k : Fin (w' + 1)) (hik : k.val = i.val + B) :
    ∃ z, positiveRawEmbedding (c.regularEmbedding z) =
      (noTailWindow R (a (j + 1)) (w' + 1) - noTailWindow R (a j) (w' + 1)) i k := by
  classical
  have hzcloc : privatePhysicalLocal c (selectedBirthMonic c * z0) =
      privatePhysicalLocal c (selectedBirthMonic c) * cc 1 B := by
    rw [map_mul]
    congr 1
  have hres0 : c.regularResidue (selectedBirthMonic c * z0) = 0 := by
    rw [map_mul, selected_birth_monic_residue, zero_mul]
  have hloc : ∀ (j' : Fin (M - 1)) (i' : Fin (w' + 1)), ∃ z : c.RegularRing,
      privatePhysicalLocal c z = privatePhysicalLocal c (selectedBirthMonic c) *
        (ordinaryStrideShift CohField (w' + 1) B *
          (noTailWindow R (a (j'.val + 1)) (w' + 1) - noTailWindow R (a j'.val) (w' + 1))) i' i' := by
    intro j' i'
    have hj' := j'.isLt
    exact window_diag_locals c R hR (ha j'.val (by omega)) (ha (j'.val + 1) (by omega))
      (hc0 j'.val (by omega)) (hc1 j'.val (by omega)) (hc0 (j'.val + 1) (by omega))
      (hc1 (j'.val + 1) (by omega)) hB0 (hUpper j'.val (by omega)) i'
  obtain ⟨z, hz1, hz2⟩ := change_entry_residue_zero c
    (fun j' => noTailWindow R (a j') (w' + 1)) cc obs B hB hUpper (selectedBirthMonic c * z0)
    hzcloc hres0 hloc ⟨j, by omega⟩ i k hik
  obtain ⟨Num, hNum, -, -⟩ := window_entry_form R (ha j (by omega)) (ha (j + 1) hj)
    (hc0 j (by omega)) (hc1 j (by omega)) (hc0 (j + 1) hj) (hc1 (j + 1) hj)
    (hUpper j hj) i k hik
  obtain ⟨z', hz'⟩ := regular_of_residue_zero c
    (originalMap Num / originalMap (properJT R).det) z (by
      apply positiveRawEmbedding.injective
      rw [map_mul]
      change privatePhysicalLocal c z = privatePhysicalLocal c (selectedBirthMonic c) * _
      rw [hz1, hNum]) hz2
  exact ⟨z', by rw [hz', hNum]⟩

end SkewRestorationBash
