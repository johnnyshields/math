/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailDiagResidue
import SkewRestorationBash.Exit.OneTailNormalizedColumn
import SkewRestorationBash.Exit.OneTailEmbeddedEntry

/-!
# The first-row corner of a window, at the selected prime

The cap window of a reading has zero first row, since the whole proper columns never include
\(0\).  A window at a positive start whose change from the cap window has no entry above
offset \(d\) therefore has its offset-\(d\) first-row entry equal to that change entry, and the
change entry has the residue \(-1\) or \(0\) of the placed-prime indicator of its corner.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix
open SkewCoframeRigidity.Coframe (CohField)

/-- The raw whole has zero first row. -/
theorem ordinaryPrivateRaw_row_zero {N : ℕ} (D : NoTailRead N) (b : Fin (N + 1)) :
    ordinaryPrivateRaw D 0 b = 0 := by
  unfold ordinaryPrivateRaw
  apply embeddedNegativeInverse_apply_of_notMem_cols
  rintro ⟨i, hi⟩
  exact whole_proper_cols_ne_zero (cellProfile D.diagram).2 D.top i hi

/-- The cap window has zero first row. -/
theorem window_zero_first_row {N w : ℕ} (D : NoTailRead N) (hd : 0 + (w + 1) ≤ N + 1)
    (h₁ : HasPhysicalSquareCutBefore D.diagram (0 + (w + 1))) (b : Fin (w + 1)) :
    noTailWindow D 0 (w + 1) 0 b = 0 := by
  have h0 : HasPhysicalSquareCutBefore D.diagram 0 := fun i =>
    ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩
  obtain ⟨hg, h⟩ := ordinary_private_raw_window D hd h0 h₁
  rw [h]
  exact normalizedInverse_toeplitzGaugeUnit_first_row hg
    ((ordinaryPrivateRaw D).submatrix (strideWindow hd) (strideWindow hd))
    (fun k => ordinaryPrivateRaw_row_zero D _) b

/-- **The first-row corner of a window at the selected prime.**  For a window at a positive start
\(b\) whose change from the cap window has no entry above offset \(d=\operatorname{span}D\), the
offset-\(d\) first-row entry cleared by the monic is regular at the prime, with residue the
negative placed-prime indicator of its corner. -/
theorem first_row_corner_residue {D : CornerGluing.Diagram}
    {hD : CornerGluing.IsConnectedSkew D} (c : SelectedCoordinate D hD) {N w b : ℕ}
    (H : NoTailRead N) (hH : IsConnectedSkew H.diagram) (hb : b + (w + 1) ≤ N + 1)
    (hb0 : 0 < b) (c₁ : HasPhysicalSquareCutBefore H.diagram (0 + (w + 1)))
    (b₀ : HasPhysicalSquareCutBefore H.diagram b)
    (b₁ : HasPhysicalSquareCutBefore H.diagram (b + (w + 1)))
    (hcut : BalancedPrivateUpperCut (CornerGluing.span D)
      (noTailWindow H b (w + 1) - noTailWindow H 0 (w + 1)))
    (j : Fin (w + 1)) (hj : j.val = CornerGluing.span D) :
    ∃ z : c.RegularRing, privatePhysicalLocal c z =
        privatePhysicalLocal c (selectedBirthMonic c) * noTailWindow H b (w + 1) 0 j ∧
      c.regularResidue z =
        -((placedBit H (strideWindow hb 0) (strideWindow hb j) (CornerGluing.cellSchur D hD.1) :
          ℤ) : OtherField c.top) := by
  have hd0 : 0 + (w + 1) ≤ N + 1 := by omega
  have h0 : HasPhysicalSquareCutBefore H.diagram 0 := fun i =>
    ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩
  obtain ⟨-, hdiag⟩ := ordinary_balanced_actual_raw_diagonal H hd0 hb h0 c₁ b₀ b₁ hcut
  have hrow := hdiag 0 j (by simpa using hj)
  have hw0 := window_zero_first_row H hd0 c₁ j
  simp only [Matrix.sub_apply, hw0, sub_zero] at hrow
  have hP : (ordinaryPrivateRaw H).submatrix (strideWindow hd0) (strideWindow hd0) 0 j = 0 :=
    ordinaryPrivateRaw_row_zero H _
  obtain ⟨z, hz, hr⟩ := ordinary_private_raw_span_residue c H hH (strideWindow hb 0)
    (strideWindow hb j) (by change 0 < b + 0; omega) (by change b + j.val = b + 0 + _; omega)
  refine ⟨z, ?_, ?_⟩
  · rw [hrow, hP, sub_zero]
    exact hz
  · rw [hr]
    unfold placedBit
    by_cases a : OrdinaryPlacedPrivatePrime H (strideWindow hb 0) (strideWindow hb j)
        (CornerGluing.cellSchur D hD.1) <;> simp [a]

end SkewRestorationBash
