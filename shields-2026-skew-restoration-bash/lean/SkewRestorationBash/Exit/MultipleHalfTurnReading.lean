/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleHalfTurnProfile
import SkewRestorationBash.Exit.MultipleReadingBoard

/-!
# The reading of the half-turned board in the same coordinates

The board of the half-turned profile, read in the same ambient `Fin (N + 1)` through the coordinate
reversal, is a retained residue board in its own right: its inverse is the reversed transpose of the
original's, its two physical cuts are the reflected cuts, and it is the second reading of the same
board.  `halfTurnReading` is `residueReading` of that board.  Its prefix condition is the one input
that is not transported: the vanishing of the derivation on the first `ell` coefficients of the
reflected series, which is the first-window property of the board of the opposite reading.
-/

open scoped Matrix

namespace SkewRestorationBash

open Shields SkewCornerDescent.Matrix

section Rotation

variable {N m : ℕ} {K : Type*} [Field K]

/-- **The half-turn of a board with the inverse written down.**  The half-turned board has inverse
`(B reindexed by rev)ᵀ`, on both sides, and its negative embedded inverse is the coordinate-reversed
transpose of the original. -/
theorem halfTurn_explicit (H : Matrix (Fin (N + 1)) (Fin (N + 1)) K)
    (hH : ∀ x y, H y.rev x.rev = H x y)
    (rows cols rowsRot colsRot : Fin m ↪ Fin (N + 1))
    (hr : ∀ i, (rowsRot i).val = N - (cols i.rev).val)
    (hc : ∀ i, (colsRot i).val = N - (rows i.rev).val)
    (B : Matrix (Fin m) (Fin m) K)
    (hAB : H.submatrix rows cols * B = 1) :
    H.submatrix rowsRot colsRot * (B.submatrix Fin.rev Fin.rev).transpose = 1 ∧
      (B.submatrix Fin.rev Fin.rev).transpose * H.submatrix rowsRot colsRot = 1 ∧
      embeddedNegativeInverse rowsRot colsRot (B.submatrix Fin.rev Fin.rev).transpose =
        (embeddedNegativeInverse rows cols B).transpose.submatrix Fin.rev Fin.rev := by
  have hrE : rowsRot = (Fin.revPerm.toEmbedding.trans cols).trans Fin.revPerm.toEmbedding := by
    ext i
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Fin.revPerm_apply]
    rw [hr, Fin.val_rev]
    have := (cols i.rev).isLt
    omega
  have hcE : colsRot = (Fin.revPerm.toEmbedding.trans rows).trans Fin.revPerm.toEmbedding := by
    ext i
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Fin.revPerm_apply]
    rw [hc, Fin.val_rev]
    have := (rows i.rev).isLt
    omega
  set rows1 : Fin m ↪ Fin (N + 1) := Fin.revPerm.toEmbedding.trans rows with hrows1
  set cols1 : Fin m ↪ Fin (N + 1) := Fin.revPerm.toEmbedding.trans cols with hcols1
  set B1 : Matrix (Fin m) (Fin m) K := B.submatrix Fin.rev Fin.rev with hB1
  have hA1 : H.submatrix rows1 cols1 = (H.submatrix rows cols).submatrix Fin.rev Fin.rev := by
    ext i j; rfl
  have hAB1 : H.submatrix rows1 cols1 * B1 = 1 := by
    rw [hA1, hB1]
    have e := Matrix.submatrix_mul_equiv (H.submatrix rows cols) B Fin.revPerm Fin.revPerm
      Fin.revPerm
    refine e.trans ?_
    rw [hAB]
    exact Matrix.submatrix_one_equiv _
  have hBA1 : B1 * H.submatrix rows1 cols1 = 1 := mul_eq_one_comm.mp hAB1
  have hrot : H.submatrix rowsRot colsRot = (H.submatrix rows1 cols1).transpose := by
    rw [hrE, hcE]
    exact halfTurn_restricted Fin.revPerm H hH rows1 cols1
  have h1 : B1.transpose * H.submatrix rowsRot colsRot = 1 := by
    rw [hrot, ← Matrix.transpose_mul, hAB1, Matrix.transpose_one]
  have h2 : H.submatrix rowsRot colsRot * B1.transpose = 1 := mul_eq_one_comm.mp h1
  have hrel : embeddedNegativeInverse rows1 cols1 B1 = embeddedNegativeInverse rows cols B :=
    embeddedNegativeInverse_relabel Fin.revPerm Fin.revPerm rows cols B
  have hturn := embeddedNegativeInverse_halfTurn Fin.revPerm (fun x => by simp) rows1 cols1 B1
  refine ⟨h2, h1, ?_⟩
  rw [hrE, hcE, hturn, hrel]
  rfl

end Rotation

section Cuts

variable {N : ℕ} {K : Type*} [Zero K]

/-- A cut of a matrix is a cut at the reflected position of its reversed transpose. -/
theorem hasPhysicalInverseCut_halfTurn (P : Matrix (Fin (N + 1)) (Fin (N + 1)) K) (cut : ℕ)
    (hcut : cut ≤ N + 1) (h : HasPhysicalInverseCut P cut) :
    HasPhysicalInverseCut (P.transpose.submatrix Fin.rev Fin.rev) (N + 1 - cut) := by
  intro i j hi hj
  simp only [Matrix.submatrix_apply, Matrix.transpose_apply]
  apply h
  · simp only [Fin.val_rev]; omega
  · simp only [Fin.val_rev]; have := i.isLt; omega

end Cuts

section Profile

-- The matrix identities use the algebra-induced module, as in `residueReading`.
noncomputable local instance (priority := 1100) halfTurnIntModule
    {K : Type*} [CommRing K] [Algebra ℤ K] : Module ℤ K := Algebra.toModule

open CornerGluing

variable {Y : Diagram} {hY : IsConnectedSkew Y} (c : SelectedCoordinate Y hY)

/-- The proper rows of a profile as literal coordinates: all rows but the greatest. -/
noncomputable def properRowsEmb {k : ℕ} (P : Profile k) : Fin k ↪ Fin ((P.topVar : ℕ) + 1) :=
  (Fin.succEmb k).trans (residueProbeRows P)

/-- The proper columns of a profile as literal coordinates: all columns but the least. -/
noncomputable def properColsEmb {k : ℕ} (P : Profile k) : Fin k ↪ Fin ((P.topVar : ℕ) + 1) :=
  Fin.castSuccEmb.trans (residueProbeCols P)

/-- The proper rows of the half-turn, in the coordinates of the original. -/
noncomputable def properRowsRot {k : ℕ} (P : Profile k) : Fin k ↪ Fin ((P.topVar : ℕ) + 1) :=
  (properRowsEmb P.rotate).trans (finCongr (by rw [rotate_topVar])).toEmbedding

/-- The proper columns of the half-turn, in the coordinates of the original. -/
noncomputable def properColsRot {k : ℕ} (P : Profile k) : Fin k ↪ Fin ((P.topVar : ℕ) + 1) :=
  (properColsEmb P.rotate).trans (finCongr (by rw [rotate_topVar])).toEmbedding

theorem properRowsRot_val {k : ℕ} (P : Profile k) (i : Fin k) :
    (properRowsRot P i).val = (P.topVar : ℕ) - (properColsEmb P i.rev).val := by
  change (residueProbeRows P.rotate i.succ).val = _
  rw [residueProbeRows_rotate_val, Fin.rev_succ]
  rfl

theorem properColsRot_val {k : ℕ} (P : Profile k) (i : Fin k) :
    (properColsRot P i).val = (P.topVar : ℕ) - (properRowsEmb P i.rev).val := by
  change (residueProbeCols P.rotate i.castSucc).val = _
  rw [residueProbeCols_rotate_val, Fin.rev_castSucc]
  rfl

/-- The proper rows of a profile lie strictly below its top. -/
theorem properRowsEmb_lt {k : ℕ} (P : Profile k) (i : Fin k) :
    (properRowsEmb P i).val < (P.topVar : ℕ) := by
  have h1 := residueProbeRows_val_cast P i.succ
  have h2 := P.xi_strictAnti (Fin.succ_pos i)
  have h3 := P.topVar_coe
  change (residueProbeRows P i.succ).val < _
  omega

/-- **The reading of the half-turned board.**  For a retained board of a profile with the raw
matrix inverted by `B`, whose reading parameters are `a, m, ell` with the two cuts at `a` and
`a + ell + m`, the half-turned board is read in the same `Fin (N + 1)`, `N = topVar`, with
parameters `a' = N + 1 - (a + ell + m)`, `m`, `ell`.  The reflected cuts are the cuts of the
reversed transpose; the prefix condition `hlow` of the second reading is the input. -/
noncomputable def halfTurnReading {k : ℕ} (P : Profile k)
    (δ : Derivation ℤ (OtherField c.top) (OtherField c.top)) {a m ell : ℕ}
    (hb : a + ell + m ≤ (P.topVar : ℕ) + 1)
    (B : Matrix (Fin k) (Fin k) (OtherField c.top))
    (hAB : (residuePhysicalRawMatrix c ((P.topVar : ℕ) + 1)).submatrix (properRowsEmb P)
      (properColsEmb P) * B = 1)
    (hcutA : HasPhysicalInverseCut (embeddedNegativeInverse (properRowsEmb P) (properColsEmb P) B) a)
    (hcutB : HasPhysicalInverseCut (embeddedNegativeInverse (properRowsEmb P) (properColsEmb P) B)
      (a + ell + m))
    (hlow : ∀ j < ell, δ (boardSeries c (properRowsRot P) (properColsRot P)
      (B.submatrix Fin.rev Fin.rev).transpose j) = 0) :
    ReadingData ℤ (OtherField c.top) δ (residuePhysicalLetters c) ((P.topVar : ℕ) + 1)
      ((P.topVar : ℕ) + 1 - (a + ell + m)) m ell
      (by omega) (by omega) := by
  have hexp := halfTurn_explicit (residuePhysicalRawMatrix c ((P.topVar : ℕ) + 1))
    (fun x y => residuePhysicalRawMatrix_persymm c (P.topVar : ℕ) x y)
    (properRowsEmb P) (properColsEmb P) (properRowsRot P) (properColsRot P)
    (properRowsRot_val P) (properColsRot_val P) B hAB
  have hAB' := hexp.1
  have hBA' := hexp.2.1
  have hP := hexp.2.2
  have hz : (0 : Fin ((P.topVar : ℕ) + 1)) ∉ Set.range (properColsRot P) := by
    rintro ⟨i, hi⟩
    have h1 := properColsRot_val P i
    have h2 := properRowsEmb_lt P i.rev
    rw [hi] at h1
    simp only [Fin.val_zero] at h1
    omega
  have hcA := hasPhysicalInverseCut_halfTurn _ (a + ell + m) hb hcutB
  have hcB := hasPhysicalInverseCut_halfTurn _ a (by omega) hcutA
  rw [← hP] at hcA hcB
  have e : (P.topVar : ℕ) + 1 - (a + ell + m) + ell + m = (P.topVar : ℕ) + 1 - a := by omega
  rw [← e] at hcB
  exact residueReading c δ (by omega) (by omega) (properRowsRot P) (properColsRot P)
    (B.submatrix Fin.rev Fin.rev).transpose hAB' hBA' hz hcA hcB hlow

/-- The normalized inverse of the second reading is the board's, in the Toeplitz gauge of its own
series, and the board's negative embedded inverse is the reversed transpose of the original. -/
theorem halfTurnReading_Q {k : ℕ} (P : Profile k)
    (δ : Derivation ℤ (OtherField c.top) (OtherField c.top)) {a m ell : ℕ}
    (hb : a + ell + m ≤ (P.topVar : ℕ) + 1)
    (B : Matrix (Fin k) (Fin k) (OtherField c.top))
    (hAB : (residuePhysicalRawMatrix c ((P.topVar : ℕ) + 1)).submatrix (properRowsEmb P)
      (properColsEmb P) * B = 1) hcutA hcutB hlow :
    (halfTurnReading c P δ hb B hAB hcutA hcutB hlow).Q =
      normalizedInverse (toeplitzGaugeUnit ((P.topVar : ℕ) + 1)
        (boardSeries_zero c (properRowsRot P) (properColsRot P)
          (B.submatrix Fin.rev Fin.rev).transpose (by
            rintro ⟨i, hi⟩
            have h1 := properColsRot_val P i
            have h2 := properRowsEmb_lt P i.rev
            rw [hi] at h1
            simp only [Fin.val_zero] at h1
            omega)))
        (embeddedNegativeInverse (properRowsRot P) (properColsRot P)
          (B.submatrix Fin.rev Fin.rev).transpose) := rfl

end Profile

end SkewRestorationBash
