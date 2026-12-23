/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymFrames

/-!
# Packaging a regular zero reference into a native edge frame

Given the normalized zero reference of a native reading, regular at the pole, its connection (the
lower Toeplitz matrix of its last column) is regular with the corresponding value, and the
incoming receipt holds by the shape of the stride shift.  What the packaging cannot derive is the
regularity of the zero reference itself and the common outgoing row; those are stated as the
hypotheses of `remoteFrameOfZero`.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial

variable {L K : Type*} [Field L] [Field K] {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Mat" S => Matrix Seat Seat S

/-- The lower Toeplitz connection of a matrix's last column, entry by entry. -/
theorem toeplitz_column_eq {S : Type*} [CommRing S] (Q : Mat S) :
    Shields.toeplitzLower (columnCoefficients (Q *ᵥ (Pi.single (Fin.last w) (1 : S) : Seat → S)))
      (w + 1) =
      Matrix.of fun i j : Seat =>
        if (j : ℕ) ≤ i then Q ⟨(i : ℕ) - j, by omega⟩ (Fin.last w) else 0 := by
  apply Matrix.ext
  intro i j
  rw [Shields.toeplitzLower_apply, Matrix.of_apply]
  split_ifs with h
  · have hk : (i : ℕ) - j < w + 1 := by have := i.isLt; omega
    rw [columnCoefficients, dif_pos hk, Matrix.mulVec_single_one]
    rfl
  · rfl

/-- The connection of a regular matrix is regular. -/
theorem remote_value_toeplitz_column {e : L[X] →+* K} {α : L} {Zm : Mat K} {Z₀ : Mat L}
    (h : RemoteMatrixValue e α Zm Z₀) :
    RemoteMatrixValue e α
      (Shields.toeplitzLower (columnCoefficients (Zm *ᵥ (Pi.single (Fin.last w) (1 : K) : Seat → K)))
        (w + 1))
      (Shields.toeplitzLower (columnCoefficients (Z₀ *ᵥ (Pi.single (Fin.last w) (1 : L) : Seat → L)))
        (w + 1)) := by
  obtain ⟨P, d, hd, hP, hPα⟩ := h
  refine ⟨Shields.toeplitzLower (columnCoefficients
      (P *ᵥ (Pi.single (Fin.last w) (1 : L[X]) : Seat → L[X]))) (w + 1), d, hd, ?_, ?_⟩
  · rw [toeplitz_column_eq, toeplitz_column_eq]
    apply Matrix.ext
    intro i j
    simp only [Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs with hij
    · have := congrArg (fun M : Mat K => M ⟨(i : ℕ) - j, by omega⟩ (Fin.last w)) hP
      simpa only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] using this
    · simp
  · rw [toeplitz_column_eq, toeplitz_column_eq]
    apply Matrix.ext
    intro i j
    simp only [Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs with hij
    · have := congrArg (fun M : Mat L => M ⟨(i : ℕ) - j, by omega⟩ (Fin.last w)) hPα
      simpa only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] using this
    · simp

/-- The incoming receipt of a native frame holds for the Toeplitz connection of the last
column, for every zero reference. -/
theorem frame_incoming (Zm : Mat K) (ρ : Seat → K) :
    Shields.toeplitzLower (columnCoefficients (Zm *ᵥ (Pi.single (Fin.last w) (1 : K) : Seat → K)))
        (w + 1) * Matrix.vecMulVec (Pi.single (0 : Seat) (1 : K)) ρ =
      Zm * ordinaryStrideShift K (w + 1) w *
        Matrix.vecMulVec (Pi.single (0 : Seat) (1 : K)) ρ := by
  rw [Matrix.mul_assoc, Matrix.mul_vecMulVec, Matrix.mul_vecMulVec, Matrix.mul_vecMulVec]
  congr 1
  have hT : ordinaryStrideShift K (w + 1) w *ᵥ (Pi.single (0 : Seat) (1 : K) : Seat → K) =
      (Pi.single (Fin.last w) (1 : K) : Seat → K) := by
    rw [ordinary_remote_top_shift, Matrix.mulVec_single_one]
    funext i
    simp [Matrix.col, Matrix.vecMulVec_apply, Pi.single_apply]
  rw [hT, Matrix.mulVec_single_one, Matrix.mulVec_single_one]
  funext i
  have hi := i.isLt
  simp [Matrix.col_apply, Shields.toeplitzLower_apply, columnCoefficients]
  intro h
  omega

/-- A native edge frame from a regular zero reference and a common outgoing row. -/
noncomputable def remoteFrameOfZero (e : L[X] →+* K) (α : L) (ρ : Seat → K) (R : Mat K)
    (Zm : Mat K) (Z₀ : Mat L) (hZ : RemoteMatrixValue e α Zm Z₀)
    (hout : Matrix.vecMulVec (Pi.single (0 : Seat) (1 : K)) ρ *
        ordinaryStrideShift K (w + 1) w * Zm +
      Matrix.vecMulVec (Pi.single (0 : Seat) (1 : K)) ρ *
        Shields.toeplitzLower (columnCoefficients
          (Zm *ᵥ (Pi.single (Fin.last w) (1 : K) : Seat → K))) (w + 1) = R) :
    RemoteNativeEdgeFrame (w := w) e α (ordinaryStrideShift K (w + 1) w)
      (Matrix.vecMulVec (Pi.single (0 : Seat) (1 : K)) ρ) R where
  zero := Zm
  connection := Shields.toeplitzLower (columnCoefficients
    (Zm *ᵥ (Pi.single (Fin.last w) (1 : K) : Seat → K))) (w + 1)
  zeroAt := Z₀
  connectionAt := Shields.toeplitzLower (columnCoefficients
    (Z₀ *ᵥ (Pi.single (Fin.last w) (1 : L) : Seat → L))) (w + 1)
  zero_value := hZ
  connection_value := remote_value_toeplitz_column hZ
  incoming := frame_incoming Zm ρ
  outgoing := hout

end SkewRestorationBash
