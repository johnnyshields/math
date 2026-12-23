/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymPackage
import SkewRestorationBash.OrdinaryOneTailPhysicalReference

/-!
# The outgoing row of a native frame from the endpoint identities

The outgoing receipt of a frame reads the tensor row against the shifted zero reference and its
Toeplitz connection.  Written in the tensor's row, it is the sum of the zero reference's first row
and the tensor row against the connection.  The endpoint identities of a native reading supply
both, and the two directions of a reflected pair give the same sum.
-/

open scoped Matrix

namespace SkewRestorationBash

variable {K : Type*} [Field K] {w : ℕ}
local notation "Seat" => Fin (w + 1)

/-- The outgoing matrix of a frame is the tensor of the first row with the sum of two rows. -/
theorem frame_outgoing_row (ρ : Seat → K) (hρ : ρ (Fin.last w) = 1)
    (Zm : Matrix Seat Seat K) (s : PowerSeries K)
    (hcol : Zm *ᵥ (Pi.single (Fin.last w) (1 : K) : Seat → K) = coframeColumn w s)
    (r₁ r₂ : Seat → K) (hrow : (Pi.single (0 : Seat) (1 : K) : Seat → K) ᵥ* Zm = r₁)
    (hT : ρ ᵥ* powerSeriesToeplitz w s = r₂) :
    Matrix.vecMulVec (Pi.single (0 : Seat) (1 : K)) ρ * ordinaryStrideShift K (w + 1) w * Zm +
      Matrix.vecMulVec (Pi.single (0 : Seat) (1 : K)) ρ *
        Shields.toeplitzLower (columnCoefficients
          (Zm *ᵥ (Pi.single (Fin.last w) (1 : K) : Seat → K))) (w + 1) =
    Matrix.vecMulVec (Pi.single (0 : Seat) (1 : K)) (r₁ + r₂) := by
  have hC : Shields.toeplitzLower (columnCoefficients
      (Zm *ᵥ (Pi.single (Fin.last w) (1 : K) : Seat → K))) (w + 1) =
      powerSeriesToeplitz w s := by
    rw [hcol]
    apply Matrix.ext
    intro i j
    rw [Shields.toeplitzLower_apply]
    change _ = Shields.toeplitzLower (fun n => PowerSeries.coeff n s) (w + 1) i j
    rw [Shields.toeplitzLower_apply]
    split_ifs with h
    · have hk : (i : ℕ) - j < w + 1 := by have := i.isLt; omega
      simp [columnCoefficients, hk, coframeColumn]
    · rfl
  have hTs : ρ ᵥ* ordinaryStrideShift K (w + 1) w =
      (Pi.single (0 : Seat) (1 : K) : Seat → K) := by
    rw [ordinary_remote_top_shift, Matrix.vecMul_vecMulVec]
    simp [hρ]
  rw [hC, Matrix.mul_assoc, Matrix.vecMulVec_mul, Matrix.vecMulVec_mul, ← hrow, ← hT,
    ← Matrix.vecMul_vecMul, hTs]
  ext i j
  simp [Matrix.vecMulVec_apply, Matrix.add_apply, mul_add]

theorem coframeRow_add' (p q : PowerSeries K) :
    coframeRow w (p + q) = coframeRow w p + coframeRow w q := by
  funext j
  simp [coframeRow, coframeColumn, map_add]

/-- The two directions of a reflected pair give the same outgoing matrix at the common tensor
row. -/
theorem frame_common_outgoing {H Ho : Matrix Seat Seat K} {χ : K}
    (A : OrdinaryBalancedReading H χ) (B : OrdinaryBalancedReading Ho χ) (hχ : χ ≠ 0)
    (hL : A.left = B.center) (hL' : B.left = A.center)
    (htL : ordinaryCapTurn B.live.physicalInverse = A.live.physicalInverse)
    (htZ : ordinaryCapTurn B.zero.physicalInverse = A.zero.physicalInverse)
    (htL' : ordinaryCapTurn A.live.physicalInverse = B.live.physicalInverse)
    (htZ' : ordinaryCapTurn A.zero.physicalInverse = B.zero.physicalInverse)
    (hquad : ∀ n ≤ w, PowerSeries.coeff n (A.slope * B.slope) = 0)
    (hquad' : ∀ n ≤ w, PowerSeries.coeff n (B.slope * A.slope) = 0) :
    let ρ := coframeRow w ((A.gauge : PowerSeries K) * (B.gauge : PowerSeries K))
    let ZA := A.normalized A.zero.physicalInverse
    let ZB := B.normalized B.zero.physicalInverse
    Matrix.vecMulVec (Pi.single (0 : Seat) (1 : K)) ρ * ordinaryStrideShift K (w + 1) w * ZA +
      Matrix.vecMulVec (Pi.single (0 : Seat) (1 : K)) ρ *
        Shields.toeplitzLower (columnCoefficients
          (ZA *ᵥ (Pi.single (Fin.last w) (1 : K) : Seat → K))) (w + 1) =
    Matrix.vecMulVec (Pi.single (0 : Seat) (1 : K)) ρ * ordinaryStrideShift K (w + 1) w * ZB +
      Matrix.vecMulVec (Pi.single (0 : Seat) (1 : K)) ρ *
        Shields.toeplitzLower (columnCoefficients
          (ZB *ᵥ (Pi.single (Fin.last w) (1 : K) : Seat → K))) (w + 1) := by
  intro ρ ZA ZB
  have hA := ordinary_one_tail_reference_endpoints A B hχ hL htL htZ hquad
  have hB := ordinary_one_tail_reference_endpoints B A hχ hL' htL' htZ' hquad'
  dsimp only at hA hB
  obtain ⟨-, hA1, hA2, hA3⟩ := hA
  obtain ⟨-, hB1, hB2, hB3⟩ := hB
  have hρ : ρ (Fin.last w) = 1 := by
    have h : PowerSeries.coeff 0 ((A.gauge : PowerSeries K) * (B.gauge : PowerSeries K)) = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, A.unit_gauge, B.unit_gauge,
        one_mul]
    simpa [ρ, coframeRow, coframeColumn, Fin.rev_last] using h
  rw [mul_comm] at hB3
  rw [frame_outgoing_row ρ hρ ZA _ hA2 _ _ hA1 hA3, frame_outgoing_row ρ hρ ZB _ hB2 _ _ hB1 hB3,
    ← coframeRow_add', ← coframeRow_add']
  congr 2
  ring

end SkewRestorationBash
