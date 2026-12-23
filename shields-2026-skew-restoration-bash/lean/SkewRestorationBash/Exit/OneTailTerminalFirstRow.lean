/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryPinchRows

/-!
# The first row of a turned window from the last column of the original

If a normalized window is the frame turn of another, and the last column of the second vanishes
in the rows above \(c\), then the first row of the first has no entry in the columns beyond
\(w-c\).  The frame turn is the half-turn transpose conjugated by the Toeplitz matrices of the
product of the two own gauges, and a lower triangular Toeplitz multiplier on the right mixes only
columns at or beyond the one it writes.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

section FirstRow

variable {w : ℕ}

theorem cap_turn_turn' (A : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) :
    ordinaryCapTurn (ordinaryCapTurn A) = A := by
  apply Matrix.ext
  intro i j
  simp [ordinaryCapTurn, Fin.rev_rev]

theorem power_series_toeplitz_apply (g : PowerSeries CohField) (i j : Fin (w + 1)) :
    powerSeriesToeplitz w g i j =
      if j.val ≤ i.val then PowerSeries.coeff (i.val - j.val) g else 0 := by
  change Shields.toeplitzLower (fun n => PowerSeries.coeff n g) (w + 1) i j = _
  exact Shields.toeplitzLower_apply _ _ _ _


/-- The first row of a Toeplitz conjugate of the half-turn of \(Y\), from the last column of
\(Y\). -/
theorem toeplitz_turn_first_row (s u : PowerSeries CohField)
    (Y : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (c : ℕ)
    (hc : ∀ a : Fin (w + 1), a.val < c → Y a (Fin.last w) = 0) :
    ∀ j : Fin (w + 1), w - c < j.val →
      (powerSeriesToeplitz w s * ordinaryCapTurn Y * powerSeriesToeplitz w u) 0 j = 0 := by
  intro j hj
  simp only [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  by_cases hjm : j.val ≤ m.val
  · have h0 : ∑ k, powerSeriesToeplitz w s 0 k * ordinaryCapTurn Y k m = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k = 0
      · subst hk
        have : Y m.rev (Fin.last w) = 0 := by
          apply hc
          have hm : m.rev.val = w - m.val := by simp [Fin.val_rev]
          rw [hm]; omega
        have e : ordinaryCapTurn Y 0 m = Y m.rev (Fin.last w) := by
          simp [ordinaryCapTurn, Fin.rev_zero]
        rw [e, this, mul_zero]
      · rw [power_series_toeplitz_apply, ite_eq_right_iff.mpr, zero_mul]
        intro hk0
        exfalso
        have h00 : (0 : Fin (w + 1)).val = 0 := rfl
        rw [h00] at hk0
        exact hk (Fin.ext (by omega))
    rw [h0, zero_mul]
  · rw [power_series_toeplitz_apply, ite_eq_right_iff.mpr (fun h => absurd h hjm), mul_zero]

/-- **The first row of the frame turn from the last column.** -/
theorem frame_turn_first_row_of_last_col (g h : (PowerSeries CohField)ˣ)
    (W : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (c : ℕ)
    (hc : ∀ a : Fin (w + 1), a.val < c → W a (Fin.last w) = 0) :
    ∀ j : Fin (w + 1), w - c < j.val → ordinaryCapFrameTurn g h W 0 j = 0 :=
  toeplitz_turn_first_row _ _ W c hc

/-- **The frame turn is solved by the opposite conjugation.** -/
theorem frame_turn_solve (g h : (PowerSeries CohField)ˣ)
    (X Y : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hY : ordinaryCapFrameTurn g h X = Y) :
    X = powerSeriesToeplitz w (↑((h * g)⁻¹) : PowerSeries CohField) * ordinaryCapTurn Y *
      powerSeriesToeplitz w (↑(h * g) : PowerSeries CohField) := by
  set s : PowerSeries CohField := ↑((h * g)⁻¹) with hs
  set u : PowerSeries CohField := ↑(h * g) with hu
  have hsu : s * u = 1 := by rw [hs, hu]; exact Units.inv_mul (h * g)
  have hus : u * s = 1 := by rw [mul_comm]; exact hsu
  have hTus : powerSeriesToeplitz w u * powerSeriesToeplitz w s = 1 := by
    rw [← map_mul, hus, map_one]
  have hturn : ordinaryCapTurn X = powerSeriesToeplitz w u * Y * powerSeriesToeplitz w s := by
    rw [← hY]
    change _ = powerSeriesToeplitz w u * (powerSeriesToeplitz w s * ordinaryCapTurn X *
      powerSeriesToeplitz w u) * powerSeriesToeplitz w s
    calc ordinaryCapTurn X
        = (powerSeriesToeplitz w u * powerSeriesToeplitz w s) * ordinaryCapTurn X *
          (powerSeriesToeplitz w u * powerSeriesToeplitz w s) := by rw [hTus]; simp
      _ = _ := by simp only [Matrix.mul_assoc]
  have h1 := congrArg ordinaryCapTurn hturn
  rw [cap_turn_turn'] at h1
  rw [h1]
  have e1 (A B : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) :
      ordinaryCapTurn (A * B) = ordinaryCapTurn B * ordinaryCapTurn A := by
    simp only [ordinaryCapTurn, Matrix.transpose_mul, Matrix.submatrix_mul_equiv]
  have e2 (p : PowerSeries CohField) :
      ordinaryCapTurn (powerSeriesToeplitz w p) = powerSeriesToeplitz w p := by
    apply Matrix.ext
    intro i j
    change powerSeriesToeplitz w p j.rev i.rev = powerSeriesToeplitz w p i j
    rw [power_series_toeplitz_apply, power_series_toeplitz_apply]
    have hi := Nat.lt_succ_iff.mp i.isLt
    have hj := Nat.lt_succ_iff.mp j.isLt
    have hf : i.rev.val ≤ j.rev.val ↔ j.val ≤ i.val := by simp only [Fin.val_rev]; omega
    have hs : j.rev.val - i.rev.val = i.val - j.val := by simp only [Fin.val_rev]; omega
    simp only [hf, hs]
  rw [e1, e1, e2, e2]
  simp only [Matrix.mul_assoc]

/-- **The first row of the frame turn.**  If \(Y\) is the frame turn of \(X\) and the last column
of \(Y\) vanishes above row \(c\), then the first row of \(X\) vanishes beyond column \(w-c\). -/
theorem frame_turn_first_row (g h : (PowerSeries CohField)ˣ)
    (X Y : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hY : ordinaryCapFrameTurn g h X = Y) (c : ℕ)
    (hc : ∀ a : Fin (w + 1), a.val < c → Y a (Fin.last w) = 0) :
    ∀ j : Fin (w + 1), w - c < j.val → X 0 j = 0 := by
  intro j hj
  rw [frame_turn_solve g h X Y hY]
  exact toeplitz_turn_first_row _ _ Y c hc j hj

/-- **A rank-one first-row correction turns into a last-column correction of bounded
displacement.**  If \(y\) has no entry beyond column \(d\), the Toeplitz conjugate of the
half-turn of \(e_0\otimes y\) has no entry \((a,b)\) with \(a+d<b\). -/
theorem toeplitz_turn_rank_one_bound (s u : PowerSeries CohField) (d : ℕ)
    (y : Fin (w + 1) → CohField) (hy : ∀ b : Fin (w + 1), d < b.val → y b = 0) :
    ∀ a b : Fin (w + 1), a.val + d < b.val →
      (powerSeriesToeplitz w s *
        ordinaryCapTurn (Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField)) y) *
        powerSeriesToeplitz w u) a b = 0 := by
  intro a b hab
  have hturn : ordinaryCapTurn (Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField)) y) =
      Matrix.vecMulVec (fun i => y i.rev) (Pi.single (Fin.last w) (1 : CohField)) := by
    apply Matrix.ext
    intro i k
    simp only [ordinaryCapTurn, Matrix.transpose_apply, Matrix.submatrix_apply,
      Matrix.vecMulVec_apply, Fin.revPerm_apply]
    by_cases hk : k = Fin.last w
    · subst hk
      simp [Fin.rev_last]
    · have : k.rev ≠ 0 := by
        intro h; apply hk; rw [← Fin.rev_rev k, h]; simp
      simp [hk, this]
  rw [hturn]
  have hinner : ∀ k : Fin (w + 1), powerSeriesToeplitz w s a k * y k.rev = 0 := by
    intro k
    by_cases hka : k.val ≤ a.val
    · have hb := b.isLt
      have hd : d < k.rev.val := by simp only [Fin.val_rev]; omega
      rw [hy _ hd, mul_zero]
    · rw [power_series_toeplitz_apply, ite_eq_right_iff.mpr (fun h => absurd h hka), zero_mul]
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  have h0 : ∑ k, powerSeriesToeplitz w s a k * (y k.rev * (Pi.single (Fin.last w) (1 : CohField) : Fin (w + 1) → CohField) m)
      = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← mul_assoc, hinner k, zero_mul]
  rw [h0, zero_mul]

end FirstRow

end SkewRestorationBash
