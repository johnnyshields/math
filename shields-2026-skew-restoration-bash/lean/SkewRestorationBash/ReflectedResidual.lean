/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.TerminalCorrection
import SkewRestorationBash.PhysicalRawShift

/-!
# The terminal residual functional is the last row of the reflected cap multiplier

For a lower Toeplitz raw matrix `H` and any matrix `P` on `n + 1` coordinates, the terminal row
residual functional `V ↦ [V + H P V]_n` is the last row of the lower Toeplitz multiplier of the
creation column `c = e_0 + P* H e_0` of the reflected matrix `P* = J Pᵗ J`.  This is
`r = e_S^t + e_S^t H P_T = e_S^t M_c`: the reflection of a flag list is its transpose-reverse, and
`H` is its own reflection.  No property of `P` is used.

Sorry-free.
-/

open scoped Matrix
open Finset

namespace SkewRestorationBash

namespace Contact

variable {K : Type*} [CommRing K] {n : ℕ}

/-- Reflection `J P^t J` of a matrix on `Fin (n + 1)`. -/
def reflectMat (P : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun i j => P j.rev i.rev

theorem reflectMat_reflectMat (P : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    reflectMat (reflectMat P) = P := by
  ext i j; simp [reflectMat]

/-- **`r = e_S^t M_c`.**  The terminal residual functional of a band `P` over a lower Toeplitz raw
matrix is the last row of the lower Toeplitz multiplier of the creation column `c` of the reflected
band. -/
theorem terminal_residual_eq_reflected_row (raw : ℕ → K)
    (P : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (V : Fin (n + 1) → K) :
    (V + Shields.toeplitzLower raw (n + 1) *ᵥ (P *ᵥ V)) (Fin.last n) =
      (Shields.toeplitzLower (columnCoefficients (creationColumn (reflectMat P)
        (Shields.toeplitzLower raw (n + 1)) (Pi.single 0 1))) (n + 1) *ᵥ V) (Fin.last n) := by
  set H := Shields.toeplitzLower raw (n + 1) with hH
  set c := creationColumn (reflectMat P) H (Pi.single 0 1) with hc
  have hcoef : ∀ k : Fin (n + 1), columnCoefficients c k.val = c k := fun k => by
    simp [columnCoefficients, k.isLt]
  have hHe : ∀ b : Fin (n + 1), (H *ᵥ (Pi.single 0 1 : Fin (n + 1) → K)) b = raw b.val := by
    intro b
    rw [Matrix.mulVec_single_one]
    simp [hH, Shields.toeplitzLower_apply]
  have hcexp : ∀ k : Fin (n + 1), c k = (Pi.single 0 1 : Fin (n + 1) → K) k +
      ∑ b : Fin (n + 1), P b.rev k.rev * raw b.val := by
    intro k
    simp only [hc, creationColumn, Pi.add_apply, Matrix.mulVec, dotProduct, reflectMat,
      Matrix.of_apply]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    have := hHe b
    rw [Matrix.mulVec, dotProduct] at this
    rw [this]
  have hrow : (Shields.toeplitzLower (columnCoefficients c) (n + 1) *ᵥ V) (Fin.last n) =
      ∑ j : Fin (n + 1), c j.rev * V j := by
    simp only [Matrix.mulVec, dotProduct, Shields.toeplitzLower_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hle : (j : ℕ) ≤ (Fin.last n : ℕ) := by simp [Fin.last]; omega
    rw [if_pos hle]
    have : (Fin.last n : ℕ) - j = (j.rev : ℕ) := by
      simp [Fin.val_rev, Fin.val_last]
    rw [this, hcoef]
  rw [hrow]
  simp only [hcexp, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  have h1 : ∑ x : Fin (n + 1), (Pi.single 0 1 : Fin (n + 1) → K) x.rev * V x = V (Fin.last n) := by
    rw [Finset.sum_eq_single (Fin.last n)]
    · simp
    · intro x _ hx
      have : x.rev ≠ 0 := fun h => hx (by simpa using congrArg Fin.rev h)
      simp [Pi.single_eq_of_ne this]
    · simp
  have h2 : (H *ᵥ (P *ᵥ V)) (Fin.last n) =
      ∑ x : Fin (n + 1), ∑ i : Fin (n + 1), P i.rev x.rev.rev * raw i.val * V x := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, hH, Shields.toeplitzLower_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hle : (i.rev : ℕ) ≤ (Fin.last n : ℕ) := by simp [Fin.val_rev, Fin.last]
    simp only [Fin.revPerm_apply, Fin.rev_rev]
    rw [if_pos hle]
    have : (Fin.last n : ℕ) - (i.rev : ℕ) = (i : ℕ) := by
      simp [Fin.val_rev, Fin.val_last]; omega
    rw [this]; ring
  rw [Pi.add_apply, h1, h2]

/-- Reflection of a flag list: reverse the coordinates. -/
def revEmb {I : Type*} (e : I ↪ Fin (n + 1)) : I ↪ Fin (n + 1) :=
  e.trans (Fin.revPerm : Fin (n + 1) ≃ Fin (n + 1)).toEmbedding

/-- Entry formula of an embedded negative inverse. -/
theorem embedded_apply {ι' I C : Type*} [Fintype ι'] [DecidableEq ι'] [Fintype I] [Fintype C]
    (rows : I ↪ ι') (cols : C ↪ ι') (B : Matrix C I K) (i j : ι') :
    embeddedNegativeInverse rows cols B i j =
      -∑ c : C, ∑ r : I, (if cols c = i then 1 else 0) * B c r * (if rows r = j then 1 else 0) := by
  change (-(((1 : Matrix ι' ι' K).submatrix cols id)ᵀ * B * (1 : Matrix ι' ι' K).submatrix rows id))
    i j = _
  simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
    id_eq, Matrix.one_apply]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_mul]

/-- The reflection `J Pᵗ J` of an embedded inverse is the embedded inverse of the reflected flags:
the reversed columns become the rows, the reversed rows the columns, and the block is transposed. -/
theorem reflectMat_embedded {I C : Type*} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
    (rows : I ↪ Fin (n + 1)) (cols : C ↪ Fin (n + 1)) (B : Matrix C I K) :
    reflectMat (embeddedNegativeInverse rows cols B) =
      embeddedNegativeInverse (revEmb cols) (revEmb rows) B.transpose := by
  ext i j
  simp only [reflectMat, Matrix.of_apply, embedded_apply, revEmb]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
  simp only [Matrix.transpose_apply, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    Fin.revPerm_apply]
  have e1 : ((rows r).rev = i) ↔ (rows r = i.rev) := Fin.rev_eq_iff
  have e2 : ((cols c).rev = j) ↔ (cols c = j.rev) := Fin.rev_eq_iff
  simp only [e1, e2]
  ring

end Contact

end SkewRestorationBash
