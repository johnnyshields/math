/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailFirstRowResidue

/-!
# The offset-\(d\) diagonal of the change from the cap window, at the selected prime

For the change between the window at a positive start \(b\) and the cap window at \(0\), each entry
on the offset-\(d\) diagonal, cleared by the monic of the prime, is regular at the prime, with
residue the negative of the placed-prime indicator of its corner at \(b\) minus that of its corner
in the cap window.  The cap window has no corner in the first row, so its indicator there is zero.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix
open SkewCoframeRigidity.Coframe (CohField)

/-- **The residue of a cap-to-window change on the offset-\(d\) diagonal.** -/
theorem cap_window_diag_residue {D : CornerGluing.Diagram}
    {hD : CornerGluing.IsConnectedSkew D} (c : SelectedCoordinate D hD) {N w b : ℕ}
    (H : NoTailRead N) (hH : IsConnectedSkew H.diagram) (hb : b + (w + 1) ≤ N + 1)
    (hb0 : 0 < b) (c₁ : HasPhysicalSquareCutBefore H.diagram (0 + (w + 1)))
    (b₀ : HasPhysicalSquareCutBefore H.diagram b)
    (b₁ : HasPhysicalSquareCutBefore H.diagram (b + (w + 1)))
    (hcut : BalancedPrivateUpperCut (CornerGluing.span D)
      (noTailWindow H b (w + 1) - noTailWindow H 0 (w + 1)))
    (i j : Fin (w + 1)) (hij : j.val = i.val + CornerGluing.span D) :
    ∃ z : c.RegularRing, privatePhysicalLocal c z =
        privatePhysicalLocal c (selectedBirthMonic c) *
          (noTailWindow H b (w + 1) - noTailWindow H 0 (w + 1)) i j ∧
      c.regularResidue z =
        -(((placedBit H (strideWindow hb i) (strideWindow hb j) (CornerGluing.cellSchur D hD.1) -
          (if i.val = 0 then 0 else
            placedBit H (strideWindow (show 0 + (w + 1) ≤ N + 1 by omega) i)
              (strideWindow (show 0 + (w + 1) ≤ N + 1 by omega) j)
              (CornerGluing.cellSchur D hD.1)) : ℤ)) : OtherField c.top) := by
  have hd0 : 0 + (w + 1) ≤ N + 1 := by omega
  have h0 : HasPhysicalSquareCutBefore H.diagram 0 := fun i =>
    ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩
  obtain ⟨-, hdiag⟩ := ordinary_balanced_actual_raw_diagonal H hd0 hb h0 c₁ b₀ b₁ hcut
  rw [hdiag i j hij]
  by_cases hi : i.val = 0
  · have hi0 : strideWindow hd0 i = 0 := Fin.ext (by change 0 + i.val = 0; omega)
    obtain ⟨z, hz, hr⟩ := ordinary_private_raw_span_residue c H hH (strideWindow hb i)
      (strideWindow hb j) (by change 0 < b + i.val; omega)
      (by change b + j.val = b + i.val + _; omega)
    refine ⟨z, ?_, ?_⟩
    · have hP : (ordinaryPrivateRaw H).submatrix (strideWindow hd0) (strideWindow hd0) i j = 0 := by
        simp only [Matrix.submatrix_apply, hi0]
        exact ordinaryPrivateRaw_row_zero H _
      rw [Matrix.sub_apply, hP, sub_zero]
      exact hz
    · rw [hr, if_pos hi]
      unfold placedBit
      by_cases a : OrdinaryPlacedPrivatePrime H (strideWindow hb i) (strideWindow hb j)
          (CornerGluing.cellSchur D hD.1) <;> simp [a]
  · obtain ⟨z, hz, hr⟩ := raw_pair_residue c H hH (strideWindow hd0 i) (strideWindow hd0 j)
      (strideWindow hb i) (strideWindow hb j) (by change 0 < 0 + i.val; omega)
      (by change 0 < b + i.val; omega) (by change 0 + j.val = 0 + i.val + _; omega)
      (by change b + j.val = b + i.val + _; omega)
    exact ⟨z, by rw [Matrix.sub_apply]; exact hz, by rw [hr, if_neg hi]⟩

end SkewRestorationBash
