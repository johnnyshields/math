/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryPinchRows
import SkewRestorationBash.Exit.RibbonOrdinaryAsymTurn

/-!
# The frame turn depends on the gauge only through its first coefficients

The cap-product turn `ordinaryCapFrameTurn g h` conjugates by the Toeplitz matrix of the product
series `h * g` on the `(w+1) × (w+1)` coordinates, so two pairs of units whose coefficients agree
through degree `w` give the same turn.  The turn is an involution, and it is symmetric in the two
gauges.

Sorry-free.
-/

-- TODO-COPIED: `ordinary_cap_turn_mul` and `ordinary_cap_turn_toeplitz` of
-- `OrdinaryPinchRows.lean`, where they are private.

open scoped Matrix

namespace SkewRestorationBash

section FrameTurn

variable {K : Type*} [Field K] {w : ℕ}

private theorem frame_turn_mul (A B : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    ordinaryCapTurn (A * B) = ordinaryCapTurn B * ordinaryCapTurn A := by
  simp only [ordinaryCapTurn, Matrix.transpose_mul, Matrix.submatrix_mul_equiv]

theorem frame_turn_toeplitz (p : PowerSeries K) :
    ordinaryCapTurn (powerSeriesToeplitz w p) = powerSeriesToeplitz w p := by
  apply Matrix.ext
  intro i j
  change powerSeriesToeplitz w p j.rev i.rev = powerSeriesToeplitz w p i j
  change Shields.toeplitzLower (fun n => PowerSeries.coeff n p) (w + 1) j.rev i.rev =
    Shields.toeplitzLower (fun n => PowerSeries.coeff n p) (w + 1) i j
  rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply]
  have hi := Nat.lt_succ_iff.mp i.isLt
  have hj := Nat.lt_succ_iff.mp j.isLt
  have hf : i.rev.val ≤ j.rev.val ↔ j.val ≤ i.val := by simp only [Fin.val_rev]; omega
  have hs : j.rev.val - i.rev.val = i.val - j.val := by simp only [Fin.val_rev]; omega
  simp only [hf, hs]

/-- The product of two units agrees through degree `w` when the factors do. -/
theorem unit_mul_coeff_congr {g₁ g₂ h₁ h₂ : (PowerSeries K)ˣ}
    (hg : ∀ i ≤ w,
      PowerSeries.coeff i (g₁ : PowerSeries K) = PowerSeries.coeff i (g₂ : PowerSeries K))
    (hh : ∀ i ≤ w,
      PowerSeries.coeff i (h₁ : PowerSeries K) = PowerSeries.coeff i (h₂ : PowerSeries K))
    (k : ℕ) (hk : k ≤ w) :
    PowerSeries.coeff k ((h₁ * g₁ : (PowerSeries K)ˣ) : PowerSeries K) =
      PowerSeries.coeff k ((h₂ * g₂ : (PowerSeries K)ˣ) : PowerSeries K) := by
  rw [Units.val_mul, Units.val_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [hh x.1 (by omega), hg x.2 (by omega)]

/-- **The frame turn reads only the coefficients of the product through degree `w`.** -/
theorem frame_turn_congr_prod {g₁ g₂ h₁ h₂ : (PowerSeries K)ˣ}
    (hp : ∀ i ≤ w, PowerSeries.coeff i ((h₁ * g₁ : (PowerSeries K)ˣ) : PowerSeries K) =
      PowerSeries.coeff i ((h₂ * g₂ : (PowerSeries K)ˣ) : PowerSeries K)) :
    ordinaryCapFrameTurn (w := w) g₁ h₁ = ordinaryCapFrameTurn (w := w) g₂ h₂ := by
  have hG : capSeriesGauge w (h₁ * g₁) = capSeriesGauge w (h₂ * g₂) := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    change Shields.toeplitzLower
        (fun n => PowerSeries.coeff n ((h₁ * g₁ : (PowerSeries K)ˣ) : PowerSeries K)) (w + 1) i j =
      Shields.toeplitzLower
        (fun n => PowerSeries.coeff n ((h₂ * g₂ : (PowerSeries K)ˣ) : PowerSeries K)) (w + 1) i j
    rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply]
    split_ifs with hji
    · exact hp _ (by have := i.isLt; omega)
    · rfl
  funext A
  change (↑(capSeriesGauge w (h₁ * g₁))⁻¹ : Matrix (Fin (w + 1)) (Fin (w + 1)) K) *
      ordinaryCapTurn A * (capSeriesGauge w (h₁ * g₁) : Matrix (Fin (w + 1)) (Fin (w + 1)) K) =
    (↑(capSeriesGauge w (h₂ * g₂))⁻¹ : Matrix (Fin (w + 1)) (Fin (w + 1)) K) *
      ordinaryCapTurn A * (capSeriesGauge w (h₂ * g₂) : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
  rw [hG]

/-- **The frame turn reads only the coefficients through degree `w`.** -/
theorem frame_turn_congr {g₁ g₂ h₁ h₂ : (PowerSeries K)ˣ}
    (hg : ∀ i ≤ w,
      PowerSeries.coeff i (g₁ : PowerSeries K) = PowerSeries.coeff i (g₂ : PowerSeries K))
    (hh : ∀ i ≤ w,
      PowerSeries.coeff i (h₁ : PowerSeries K) = PowerSeries.coeff i (h₂ : PowerSeries K)) :
    ordinaryCapFrameTurn (w := w) g₁ h₁ = ordinaryCapFrameTurn (w := w) g₂ h₂ :=
  frame_turn_congr_prod fun _ hi => unit_mul_coeff_congr hg hh _ hi

/-- The frame turn is symmetric in the two gauges. -/
theorem frame_turn_comm (g h : (PowerSeries K)ˣ) :
    ordinaryCapFrameTurn (w := w) g h = ordinaryCapFrameTurn (w := w) h g := by
  unfold ordinaryCapFrameTurn
  rw [mul_comm h g]

/-- **The frame turn is an involution.** -/
theorem frame_turn_frame_turn (g h : (PowerSeries K)ˣ) (A : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    ordinaryCapFrameTurn g h (ordinaryCapFrameTurn g h A) = A := by
  set G := capSeriesGauge w (h * g) with hGdef
  have hT : ordinaryCapTurn (G : Matrix (Fin (w + 1)) (Fin (w + 1)) K) =
      (G : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :=
    frame_turn_toeplitz _
  have hGi : (↑G⁻¹ : Matrix (Fin (w + 1)) (Fin (w + 1)) K) =
      powerSeriesToeplitz w (↑((h * g)⁻¹) : PowerSeries K) := rfl
  have hTi : ordinaryCapTurn (↑G⁻¹ : Matrix (Fin (w + 1)) (Fin (w + 1)) K) =
      (↑G⁻¹ : Matrix (Fin (w + 1)) (Fin (w + 1)) K) := by
    rw [hGi]; exact frame_turn_toeplitz _
  change (↑G⁻¹ : Matrix (Fin (w + 1)) (Fin (w + 1)) K) *
      ordinaryCapTurn ((↑G⁻¹ : Matrix (Fin (w + 1)) (Fin (w + 1)) K) * ordinaryCapTurn A *
        (G : Matrix (Fin (w + 1)) (Fin (w + 1)) K)) *
      (G : Matrix (Fin (w + 1)) (Fin (w + 1)) K) = A
  rw [frame_turn_mul, frame_turn_mul, hT, hTi, ordinaryCapTurn_involutive, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc]
  have h1 : (↑G⁻¹ : Matrix (Fin (w + 1)) (Fin (w + 1)) K) * (G : Matrix _ _ K) = 1 :=
    Units.inv_mul G
  have h2 : (G : Matrix (Fin (w + 1)) (Fin (w + 1)) K) * (↑G⁻¹ : Matrix _ _ K) = 1 :=
    Units.mul_inv G
  calc _ = (↑G⁻¹ : Matrix (Fin (w + 1)) (Fin (w + 1)) K) * ((G : Matrix _ _ K) * A *
        (↑G⁻¹ : Matrix _ _ K)) * (G : Matrix _ _ K) := by simp only [Matrix.mul_assoc]
    _ = A := by
      simp only [← Matrix.mul_assoc, h1, Matrix.one_mul]
      simp only [Matrix.mul_assoc, h1, Matrix.mul_one]


/-- The frame turn is homogeneous. -/
theorem frame_turn_smul (g h : (PowerSeries K)ˣ) (a : K)
    (A : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    ordinaryCapFrameTurn g h (a • A) = a • ordinaryCapFrameTurn g h A := by
  have he : ordinaryCapTurn (a • A) = a • ordinaryCapTurn A := rfl
  simp only [ordinaryCapFrameTurn, he, mul_smul_comm, smul_mul_assoc]

/-- The frame turn is additive. -/
theorem frame_turn_add (g h : (PowerSeries K)ˣ) (A B : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    ordinaryCapFrameTurn g h (A + B) = ordinaryCapFrameTurn g h A + ordinaryCapFrameTurn g h B := by
  have he : ordinaryCapTurn (A + B) = ordinaryCapTurn A + ordinaryCapTurn B := rfl
  simp only [ordinaryCapFrameTurn, he, Matrix.mul_add, Matrix.add_mul]

end FrameTurn

end SkewRestorationBash
