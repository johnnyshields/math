/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryRemoteEZZ
import SkewRestorationBash.NativePower

/-!
# The actual moving column at a known remote stride

At full width the normalized pole tensor reads the true initial unit on
its terminal input. Its Toeplitz multiplier is therefore the scalar
identity at the driver, even when the two source allocations are reversed.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial
open SkewCoframeRigidity.Coframe (CohField)

variable {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Mat" => Matrix Seat Seat CohField
local notation "Vec" => Seat → CohField
local notation "e₀" => (Pi.single (0 : Seat) (1 : CohField) : Vec)
local notation "eₜ" => (Pi.single (Fin.last w) (1 : CohField) : Vec)

/-- The complete physical column at the actual remote driver has the
scalar identity correction, not a vanishing correction. -/
theorem ordinary_remote_known_driver_multiplier (Z : Mat) (ρ : Vec) (c : CohField)
    (hρ : ρ (Fin.last w) = 1) :
    Shields.toeplitzLower
        (columnCoefficients ((Z - c • Matrix.vecMulVec e₀ ρ) *ᵥ eₜ)) (w + 1) =
      Shields.toeplitzLower (columnCoefficients (Z *ᵥ eₜ)) (w + 1) - c • (1 : Mat) := by
  have hcol : Matrix.vecMulVec e₀ ρ *ᵥ eₜ = e₀ := by
    rw [Matrix.mulVec_single_one]
    funext k
    simp only [Matrix.col, Matrix.transpose_apply, Matrix.vecMulVec_apply, hρ, mul_one]
  have hOne : columnMultiplier e₀ = (1 : Mat) := by
    change columnMultiplier (truncatedMonomial (0 : Seat)) = _
    rw [column_multiplier_monomial]
    apply Matrix.ext
    intro i j
    rw [physical_shift_apply, Matrix.one_apply]
    simp only [Fin.val_zero, Nat.add_zero, Fin.ext_iff]
    congr!
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hcol]
  change columnMultiplier (Z *ᵥ eₜ - c • e₀) = columnMultiplier (Z *ᵥ eₜ) - c • (1 : Mat)
  rw [map_sub, map_smul, hOne]

/-- Identify one actual projected remote rectangle with its calibrated
EZZ expression. The three input windows are the original ones; the driver
is known and hence has no zero-head defect. The two endpoints may be
arbitrary unknown double-zero windows. -/
theorem ordinary_original_remote_edge_identification {L : Type*} [Field L] {N p j t : ℕ}
    (D : NoTailRead N) (e : L[X] →+* CohField) (α : L)
    (ρ : Vec) (hρ : ρ (Fin.last w) = 1) (R Xj Xk : Mat)
    (A : RemoteNativeEdgeFrame (w := w) e α (ordinaryStrideShift CohField (w + 1) w)
      (Matrix.vecMulVec e₀ ρ) R) (kbit jbit tbit : L)
    (hConn : A.connection = Shields.toeplitzLower (columnCoefficients (A.zero *ᵥ eₜ)) (w + 1))
    (hJ : oneTailBand D p w j = A.zero + Xj - (e (C jbit) / e (X - C α)) • Matrix.vecMulVec e₀ ρ)
    (hK : oneTailBand D p w (j + t) =
      A.zero + Xk - (e (C kbit) / e (X - C α)) • Matrix.vecMulVec e₀ ρ)
    (hT : oneTailBand D p w t = A.zero - (e (C tbit) / e (X - C α)) • Matrix.vecMulVec e₀ ρ) :
    oneTailMarkedEdge D p w j t (Fin.last w) = remoteCalibratedEdge A Xj Xk kbit jbit tbit := by
  unfold oneTailMarkedEdge remoteCalibratedEdge
  rw [Fin.val_last, hJ, hK, hT,
    ordinary_remote_known_driver_multiplier A.zero ρ (e (C tbit) / e (X - C α)) hρ, hConn]

end SkewRestorationBash
