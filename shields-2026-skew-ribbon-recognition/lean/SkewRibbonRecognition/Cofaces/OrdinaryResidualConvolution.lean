/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Cofaces.EmptyToepLeft
import SkewRibbonRecognition.Cofaces.ThetaPointCofaceP

/-!
# The complete omitted-column coefficient-two convolution.

Formalizes `ph:ordinary-two-copy` in `shields-2026-skew-ribbon-recognition.tex`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison

/-- Decoding the order-two residual consumes all three diagonal blocks of the left record.
Only the private constant coefficients in the last block are zero. -/
theorem theta_two_eq_toeplitz_sum {K : Type*} [Field K] {k : ℕ}
    (h : ℤ → K) (r : ℕ) (s d : ℤ) (B C : Fin k → ℤ) (hB : Function.Injective B)
    (Bp R : Finset ℤ) (hR : Finset.univ.image B = R)
    (hRb : ∀ b ∈ R, 1 ≤ b ∧ b < (r : ℤ)) (hBp : Bp ⊆ R)
    (hz : ∀ b ∈ R, b ∉ Bp → PowerSeries.coeff 0 (rowRecordAt h r s B C b) = 0) :
    PowerSeries.coeff 2 (thetaSeries h r s B C d) = h (2 * (r : ℤ) + s - d) +
      ∑ x ∈ toeplitzRows r Bp R, toeplitzW
        (fun b m => PowerSeries.coeff m (rowRecordAt h r s B C b)) r x * h (x - d) := by
  classical
  let ℓ := fun (b : ℤ) (m : ℕ) => PowerSeries.coeff m (rowRecordAt h r s B C b)
  change _ = h (2 * (r : ℤ) + s - d) + ∑ x ∈ toeplitzRows r Bp R, toeplitzW ℓ r x * h (x - d)
  rw [toeplitz_rows_sum _ _ _ hRb hBp]
  have h0 (b : ℤ) (hb : b ∈ R) : toeplitzW ℓ r b = -ℓ b 2 := by
    unfold toeplitzW
    rw [ite_eq_left (hRb b hb).2]
  have h1 (b : ℤ) (hb : b ∈ R) : toeplitzW ℓ r (r + b) = -ℓ b 1 := by
    obtain ⟨hb0, hb1⟩ := hRb b hb
    unfold toeplitzW
    rw [ite_eq_right (by omega), ite_eq_left (by omega), add_sub_cancel_left]
  have h2 (b : ℤ) (hb : b ∈ R) : toeplitzW ℓ r (2 * (r : ℤ) + b) = -ℓ b 0 := by
    obtain ⟨hb0, hb1⟩ := hRb b hb
    unfold toeplitzW
    rw [ite_eq_right (by omega), ite_eq_right (by omega), show 2 * (r : ℤ) + b - 2 * r = b by ring]
  rw [show (∑ b ∈ Bp, toeplitzW ℓ r (2 * (r : ℤ) + b) * h (2 * (r : ℤ) + b - d)) =
      ∑ b ∈ R, toeplitzW ℓ r (2 * (r : ℤ) + b) * h (2 * (r : ℤ) + b - d) from
    Finset.sum_subset hBp fun b hb hnot => by rw [h2 b hb, show ℓ b 0 = 0 from hz b hb hnot]; simp]
  have s0 : (∑ b ∈ R, toeplitzW ℓ r b * h (b - d)) = ∑ b ∈ R, -ℓ b 2 * h (b - d) :=
    Finset.sum_congr rfl fun b hb => by rw [h0 b hb]
  have s1 : (∑ b ∈ R, toeplitzW ℓ r (r + b) * h (r + b - d)) =
      ∑ b ∈ R, -ℓ b 1 * h (r + b - d) :=
    Finset.sum_congr rfl fun b hb => by rw [h1 b hb]
  have s2 : (∑ b ∈ R, toeplitzW ℓ r (2 * (r : ℤ) + b) * h (2 * (r : ℤ) + b - d)) =
      ∑ b ∈ R, -ℓ b 0 * h (2 * (r : ℤ) + b - d) :=
    Finset.sum_congr rfl fun b hb => by rw [h2 b hb]
  rw [s0, s1, s2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← hR,
    Finset.sum_image (fun a _ b _ e => hB e)]
  unfold thetaSeries
  rw [map_sub, map_sum]
  have e (b : Fin k) : PowerSeries.coeff 2 (Comparison.leftRecord h r s B C b *
      respSeries h r (B b - d)) =
      -( -(ℓ (B b) 2) * h (B b - d) + -(ℓ (B b) 1) * h (r + B b - d) +
        -(ℓ (B b) 0) * h (2 * (r : ℤ) + B b - d)) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [ℓ, rowRecordAt_listed h r s B C hB, respSeries, PowerSeries.coeff_mk,
      Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    simp only [add_sub_assoc]
    ring
  simp only [e, Finset.sum_neg_distrib]
  simp only [respSeries, PowerSeries.coeff_mk, Nat.cast_ofNat]
  ring

/-- If the decoded left row agrees with the normalized physical row beyond the mark,
its full omitted-column contraction is that of the physical coframe. -/
theorem theta_two_physical_of_row {Z : Diagram} (hZ : IsConnectedSkew Z) {k : ℕ}
    (h : ℤ → FractionRing Lambda) (r : ℕ) (s d v : ℤ) (B C : Fin k → ℤ)
    (hB : Function.Injective B) (Bp R : Finset ℤ) (hR : Finset.univ.image B = R)
    (hRb : ∀ b ∈ R, 1 ≤ b ∧ b < (r : ℤ)) (hBp : Bp ⊆ R)
    (hz : ∀ b ∈ R, b ∉ Bp → PowerSeries.coeff 0 (rowRecordAt h r s B C b) = 0)
    (hflags : betaX Z = insert (2 * (r : ℤ) + s) (toeplitzRows r Bp R))
    (hport : 2 * (r : ℤ) + s ∉ toeplitzRows r Bp R) (hd : v < d)
    (hag : ∀ x ∈ betaX Z, h (x - d) = hΛ (x - d)) {N : FractionRing Lambda}
    (hrow : ∀ x ∈ betaX Z, v < x →
      (if x = 2 * (r : ℤ) + s then 1 else toeplitzW
        (fun b m => PowerSeries.coeff m (rowRecordAt h r s B C b)) r x) =
      N * cfK hΛ (cellProfile Z).2 x) :
    PowerSeries.coeff 2 (thetaSeries h r s B C d) = N * mixedQ Z ((span Z : ℤ) - d) := by
  classical
  let ℓ := fun (b : ℤ) (m : ℕ) => PowerSeries.coeff m (rowRecordAt h r s B C b)
  let a := 2 * (r : ℤ) + s
  let w := fun x => if x = a then (1 : FractionRing Lambda) else toeplitzW ℓ r x
  have hsum : ∑ x ∈ betaX Z, w x * h (x - d) = h (a - d) +
      ∑ x ∈ toeplitzRows r Bp R, toeplitzW ℓ r x * h (x - d) := by
    change betaX Z = insert a (toeplitzRows r Bp R) at hflags
    change a ∉ toeplitzRows r Bp R at hport
    rw [hflags, Finset.sum_insert hport]
    have wa : w a = 1 := by simp [w]
    rw [wa, one_mul]
    congr 1
    exact Finset.sum_congr rfl fun x hx => by
      have hn : x ≠ a := fun e => hport (e ▸ hx)
      simp only [w, ite_eq_right hn]
  rw [theta_two_eq_toeplitz_sum h r s d B C hB Bp R hR hRb hBp hz, ← hsum]
  unfold mixedQ
  rw [span_eq_xi_zero hZ, ← ordThetaPoint_hΛ_eq_cofaceP_rotate, ordThetaPoint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [hag x hx]
  by_cases hvx : v < x
  · rw [show w x = N * cfK hΛ (cellProfile Z).2 x from hrow x hx hvx, mul_assoc]
  · rw [hΛ_of_neg (show x - d < 0 by omega), mul_zero, mul_zero, mul_zero]

end SkewRibbonRecognition
