/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleReflection
import SkewRestorationBash.ResidueProbeMonic
import SkewRestorationBash.ResidueCoarsePivots

/-!
# The half-turn of a profile on its literal rows and columns

The literal rows `residueProbeRows P` and columns `residueProbeCols P` of a profile sit at the
coordinates `ξ_i` and `ζ_i` of the closed interval `[0, N]`, `N = P.topVar`.  The half-turned
profile has rows `N - ζ_{rev i}` and columns `N - ξ_{rev i}`
(`Profile.xi_rotate`, `Profile.zeta_rotate`), so its literal rows are the coordinate reversal of the
literal columns of the original, read in reverse order, and conversely.  Together with
`embeddedNegativeInverse_halfTurn` this is the profile-level form of the rotation identity.
-/

namespace SkewRestorationBash

open CornerGluing

/-- The top of the half-turned profile is the top of the original. -/
theorem rotate_topVar {k : ℕ} (P : Profile k) : P.rotate.topVar = P.topVar := by
  apply PNat.coe_injective
  have h1 := P.rotate.topVar_coe
  have h2 := P.topVar_coe
  rw [P.xi_rotate, Fin.rev_zero, P.zeta_last, sub_zero] at h1
  exact_mod_cast h1.trans h2.symm

theorem residueProbeRows_val_cast {k : ℕ} (P : Profile k) (i : Fin (k + 1)) :
    (((residueProbeRows P i).val : ℕ) : ℤ) = P.xi i :=
  Int.toNat_of_nonneg (P.xi_pos i).le

theorem residueProbeCols_val_cast {k : ℕ} (P : Profile k) (i : Fin (k + 1)) :
    (((residueProbeCols P i).val : ℕ) : ℤ) = P.zeta i :=
  Int.toNat_of_nonneg (P.zeta_nonneg i)

/-- The literal rows of the half-turned profile are the reversed literal columns. -/
theorem residueProbeRows_rotate_val {k : ℕ} (P : Profile k) (i : Fin (k + 1)) :
    (residueProbeRows P.rotate i).val = (P.topVar : ℕ) - (residueProbeCols P i.rev).val := by
  have h1 := residueProbeRows_val_cast P.rotate i
  have h2 := residueProbeCols_val_cast P i.rev
  have h3 := P.topVar_coe
  rw [P.xi_rotate] at h1
  have h4 := P.zeta_nonneg i.rev
  have h5 : (residueProbeCols P i.rev).val ≤ (P.topVar : ℕ) := by
    have := (residueProbeCols P i.rev).isLt
    omega
  omega

/-- The literal columns of the half-turned profile are the reversed literal rows. -/
theorem residueProbeCols_rotate_val {k : ℕ} (P : Profile k) (i : Fin (k + 1)) :
    (residueProbeCols P.rotate i).val = (P.topVar : ℕ) - (residueProbeRows P i.rev).val := by
  have h1 := residueProbeCols_val_cast P.rotate i
  have h2 := residueProbeRows_val_cast P i.rev
  have h3 := P.topVar_coe
  rw [P.zeta_rotate] at h1
  have h5 : (residueProbeRows P i.rev).val ≤ (P.topVar : ℕ) := by
    have := (residueProbeRows P i.rev).isLt
    omega
  omega

section Relabel

variable {ι I C K : Type*} [DecidableEq ι] [CommRing K] [Fintype ι] [Fintype I] [Fintype C]
  [DecidableEq I] [DecidableEq C]

/-- Relabeling the retained rows and columns by equivalences leaves the embedded inverse
unchanged. -/
theorem embeddedNegativeInverse_relabel (σ : I ≃ I) (τ : C ≃ C) (rows : I ↪ ι) (cols : C ↪ ι)
    (B : Matrix C I K) :
    embeddedNegativeInverse (σ.toEmbedding.trans rows) (τ.toEmbedding.trans cols)
        (B.submatrix τ σ) = embeddedNegativeInverse rows cols B := by
  ext x y
  rw [embeddedNegativeInverse_apply, embeddedNegativeInverse_apply]
  congr 1
  refine Fintype.sum_equiv τ _ _ fun j => ?_
  refine Fintype.sum_equiv σ _ _ fun i => ?_
  simp [Matrix.submatrix_apply]

end Relabel

section Rotation

variable {N k : ℕ} {K : Type*} [Field K]

/-- **The half-turn of a profile's negative embedded inverse.**  Let `rows`, `cols` be the literal
rows and columns of a profile on `Fin (N+1)` with inverse `B` of the persymmetric raw matrix `H`,
and let `rowsRot`, `colsRot` be those of its half-turn: `rowsRot i = N - cols (rev i)` and
`colsRot i = N - rows (rev i)` (`residueProbeRows_rotate_val`, `residueProbeCols_rotate_val`).
If `Brot` inverts the half-turned restricted raw matrix, the negative embedded inverse of the
half-turn is the coordinate-reversed transpose of the original. -/
theorem embeddedNegativeInverse_rotate (H : Matrix (Fin (N + 1)) (Fin (N + 1)) K)
    (hH : ∀ x y, H y.rev x.rev = H x y)
    (rows cols rowsRot colsRot : Fin (k + 1) ↪ Fin (N + 1))
    (hr : ∀ i, (rowsRot i).val = N - (cols i.rev).val)
    (hc : ∀ i, (colsRot i).val = N - (rows i.rev).val)
    (B Brot : Matrix (Fin (k + 1)) (Fin (k + 1)) K)
    (hAB : H.submatrix rows cols * B = 1)
    (hRot : H.submatrix rowsRot colsRot * Brot = 1) :
    embeddedNegativeInverse rowsRot colsRot Brot =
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
  set rows1 : Fin (k + 1) ↪ Fin (N + 1) := Fin.revPerm.toEmbedding.trans rows with hrows1
  set cols1 : Fin (k + 1) ↪ Fin (N + 1) := Fin.revPerm.toEmbedding.trans cols with hcols1
  set B1 : Matrix (Fin (k + 1)) (Fin (k + 1)) K := B.submatrix Fin.rev Fin.rev with hB1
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
  have hBrot : Brot = B1.transpose := by
    have h1 : B1.transpose * H.submatrix rowsRot colsRot = 1 := by
      rw [hrot, ← Matrix.transpose_mul, hAB1, Matrix.transpose_one]
    calc Brot = (B1.transpose * H.submatrix rowsRot colsRot) * Brot := by rw [h1, Matrix.one_mul]
      _ = B1.transpose := by rw [Matrix.mul_assoc, hRot, Matrix.mul_one]
  have hrel : embeddedNegativeInverse rows1 cols1 B1 = embeddedNegativeInverse rows cols B :=
    embeddedNegativeInverse_relabel Fin.revPerm Fin.revPerm rows cols B
  have hturn := embeddedNegativeInverse_halfTurn Fin.revPerm (fun x => by simp) rows1 cols1 B1
  rw [hBrot, hrE, hcE, hturn, hrel]
  rfl

end Rotation

open SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate in
/-- The physical raw matrix of the residue is persymmetric for the coordinate reversal. -/
theorem residuePhysicalRawMatrix_persymm {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) (N : ℕ) (x y : Fin (N + 1)) :
    residuePhysicalRawMatrix c (N + 1) y.rev x.rev = residuePhysicalRawMatrix c (N + 1) x y := by
  rw [residuePhysicalRawMatrix_apply, residuePhysicalRawMatrix_apply]
  congr 2
  simp only [Fin.val_rev]
  have := x.isLt
  have := y.isLt
  omega

end SkewRestorationBash
