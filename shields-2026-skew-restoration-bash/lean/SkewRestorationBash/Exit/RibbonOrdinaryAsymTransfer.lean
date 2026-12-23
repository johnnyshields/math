/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymPackage
import SkewRestorationBash.OrdinaryRemotePoleValues

/-!
# Transfer of the outgoing equation along a field embedding

The outgoing receipt of a native frame is an equation between matrices built from the tensor row,
the stride shift, the zero reference and its Toeplitz connection.  It is preserved by any field
embedding.
-/

open scoped Matrix

namespace SkewRestorationBash

variable {K K' : Type*} [Field K] [Field K'] {w : ℕ}
local notation "Seat" => Fin (w + 1)

theorem frame_outgoing_map (f : K →+* K') (ρ : Seat → K) (Zm R : Matrix Seat Seat K)
    (h : Matrix.vecMulVec (Pi.single (0 : Seat) (1 : K)) ρ * ordinaryStrideShift K (w + 1) w * Zm +
      Matrix.vecMulVec (Pi.single (0 : Seat) (1 : K)) ρ *
        Shields.toeplitzLower (columnCoefficients
          (Zm *ᵥ (Pi.single (Fin.last w) (1 : K) : Seat → K))) (w + 1) = R) :
    Matrix.vecMulVec (Pi.single (0 : Seat) (1 : K')) (f ∘ ρ) *
        ordinaryStrideShift K' (w + 1) w * Zm.map f +
      Matrix.vecMulVec (Pi.single (0 : Seat) (1 : K')) (f ∘ ρ) *
        Shields.toeplitzLower (columnCoefficients
          (Zm.map f *ᵥ (Pi.single (Fin.last w) (1 : K') : Seat → K'))) (w + 1) = R.map f := by
  subst h
  rw [Matrix.map_add f (fun a b => map_add f a b), Matrix.map_mul, Matrix.map_mul, Matrix.map_mul]
  have hv : (Matrix.vecMulVec (Pi.single (0 : Seat) (1 : K)) ρ).map f =
      Matrix.vecMulVec (Pi.single (0 : Seat) (1 : K')) (f ∘ ρ) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.vecMulVec_apply, Function.comp_apply, map_mul]
    congr 1
    by_cases hi : i = 0 <;> simp [Pi.single_apply, hi]
  have hs : (ordinaryStrideShift K (w + 1) w).map f = ordinaryStrideShift K' (w + 1) w := by
    ext i j
    simp only [Matrix.map_apply, ordinaryStrideShift, Matrix.of_apply]
    split_ifs <;> simp
  have ht : (Shields.toeplitzLower (columnCoefficients
      (Zm *ᵥ (Pi.single (Fin.last w) (1 : K) : Seat → K))) (w + 1)).map f =
      Shields.toeplitzLower (columnCoefficients
        (Zm.map f *ᵥ (Pi.single (Fin.last w) (1 : K') : Seat → K'))) (w + 1) := by
    rw [toeplitz_column_eq, toeplitz_column_eq]
    ext i j
    simp only [Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp
  rw [hv, hs, ht]

/-- At a site where both bits are zero, the decomposition over the zero reference is the
`hUnknown` form of the actual weak lift. -/
theorem band_unknown_of_decomposition {M : Type*} [AddCommGroup M] [Module K M] {band Zm U Y : M}
    {c : K} (h : band = Zm - c • U + Y) (hc : c = 0) : band = Zm + Y := by
  rw [h, hc, zero_smul, sub_zero]

/-- The tensor of a polynomial row has a regular value at the pole. -/
theorem remote_value_tensor_of_polynomial {L : Type*} [Field L] (e : Polynomial L →+* K) (α : L)
    (r : Seat → Polynomial L) :
    RemoteMatrixValue (w := w) e α
      (Matrix.vecMulVec (Pi.single (0 : Seat) (1 : K)) (fun i => e (r i)))
      (Matrix.vecMulVec (Pi.single (0 : Seat) (1 : L)) (fun i => (r i).eval α)) := by
  refine RemoteMatrixValue.of_exact
    (Matrix.vecMulVec (Pi.single (0 : Seat) (1 : Polynomial L)) r) ?_ ?_
  · ext i j
    simp only [Matrix.map_apply, Matrix.vecMulVec_apply, map_mul]
    congr 1
    by_cases hi : i = 0 <;> simp [Pi.single_apply, hi]
  · ext i j
    simp only [Matrix.map_apply, Matrix.vecMulVec_apply, map_mul, Polynomial.coe_evalRingHom]
    congr 1
    by_cases hi : i = 0 <;> simp [Pi.single_apply, hi]

end SkewRestorationBash
