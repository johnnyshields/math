-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/PulseCrossing.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/PulseCrossing.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/PulseCrossing.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.RowRecordSection

/-!
# The live crossing of a numerator pulse at the base point

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, the live crossing in the proof of `ph:finite-block`).

On a chart ring `K_c` with a quotient series `H = P G⁻¹`, a derivation `∂` that sends the
numerator to the pulse `z^e` and annihilates the denominator, and a base point `ev : K_c → K`,
take any source of `H` and its raised matrix.  For a coarse column of value `y_k` whose shifted
record `z^c G` lies on the source columns with coarse part `e_k`, kills the fixed rows, and (at
the base point) lies on the columns without clipping, the compression varies at the base point
by the pulse read against the row record:

`ev ∂ (W K_Q U)_{j,k} = [Q + x_j = c + e] - ∑_p ev((B D⁻¹)_{j p}) [Q + x_p = c + e]`,

provided the numerator vanishes at the base point at every shifted raised fixed row (the neutral
cancellation).  The record itself need not lie on the source columns at the raised rows: the raised
values are the honest sums over the source columns, and only their variations are read.

* `serDer_inv_of_serDer_eq_zero`: `∂G = 0` gives `∂G⁻¹ = 0`.
* `ev_der_raised`: the base-point variation of a raised value of the record is the indicator of
  the single row the pulse meets.
* `map_inv_of_isUnit`: a ring map commutes with the inverse of a matrix with a unit determinant.
* `pulse_entry`: the base-point crossing of one entry of the compression.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix

section Inverse

variable {K : Type*} [CommRing K] [Algebra ℚ K]

theorem serDer_inv_of_serDer_eq_zero (d : Derivation ℚ K K) (G Ginv : K⟦X⟧) (hG : Ginv * G = 1)
    (hd : serDer d G = 0) : serDer d Ginv = 0 := by
  have h1 : serDer d (Ginv * G) = 0 := by rw [hG, Derivation.map_one_eq_zero]
  rw [Derivation.leibniz, hd, smul_zero, zero_add, smul_eq_mul] at h1
  calc serDer d Ginv = serDer d Ginv * (G * Ginv) := by rw [mul_comm G, hG, mul_one]
    _ = (G * serDer d Ginv) * Ginv := by ring
    _ = 0 := by rw [h1, zero_mul]

end Inverse

section Map

variable {K L : Type*} [CommRing K] [CommRing L] {n : Type*} [Fintype n] [DecidableEq n]

theorem map_inv_of_isUnit (f : K →+* L) (D : Matrix n n K) (hD : IsUnit D.det) :
    D⁻¹.map f = (D.map f)⁻¹ := by
  refine (Matrix.inv_eq_right_inv ?_).symm
  rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ hD, Matrix.map_one f (map_zero f) (map_one f)]

end Map

section Crossing

variable {Kc K : Type*} [CommRing Kc] [Algebra ℚ Kc] [CommRing K]
  {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [Algebra ℚ Kc] [DecidableEq n] in
/-- The base-point value of the sum over the source columns of a record against the raised row
`N`, through `sum_columns_shift`. -/
theorem ev_sum_columns (ev : Kc →+* K) (G Hc : Kc⟦X⟧) (yc : m → ℕ) (yf : n → ℕ)
    (hinj : Function.Injective (colVal yc yf)) (c N : ℕ) (k₀ : m)
    (hcoarse : ∀ k, shiftCoeff (PowerSeries.map ev G) c (yc k) = if k = k₀ then 1 else 0)
    (hY : ∀ m', coeff m' (PowerSeries.map ev G) ≠ 0 → ∃ z, colVal yc yf z = c + m') :
    hEntry (PowerSeries.map ev Hc) N (yc k₀)
        + ∑ q, hEntry (PowerSeries.map ev Hc) N (yf q) * shiftCoeff (PowerSeries.map ev G) c (yf q)
      = if c ≤ N then coeff (N - c) (PowerSeries.map ev G * PowerSeries.map ev Hc) else 0 :=
  sum_columns_shift (PowerSeries.map ev G) (PowerSeries.map ev Hc) yc yf hinj c N k₀ hcoarse
    fun m' _ h => hY m' h

/-- **The variation of a raised value of the record at the base point.**  The raised value
`π_N = ∑_{y} [z^y](z^c G) h_{N - y}` over the source columns varies, at the base point, by the
indicator `[N = c + e]` of the single row the pulse meets. -/
theorem ev_der_raised (ev : Kc →+* K) (d : Derivation ℚ Kc Kc) (P G Ginv : Kc⟦X⟧) (e : ℕ)
    (hP : ∀ m, d (coeff m P) = if m = e then 1 else 0) (hG : ∀ m, d (coeff m G) = 0)
    (hGinv : Ginv * G = 1) (yc : m → ℕ) (yf : n → ℕ)
    (hinj : Function.Injective (colVal yc yf)) (c N : ℕ) (k₀ : m)
    (hcoarse : ∀ k, shiftCoeff G c (yc k) = if k = k₀ then 1 else 0)
    (hY : ∀ m', coeff m' (PowerSeries.map ev G) ≠ 0 → ∃ z, colVal yc yf z = c + m') :
    ev (d (hEntry (P * Ginv) N (yc k₀)
        + ∑ q, hEntry (P * Ginv) N (yf q) * shiftCoeff G c (yf q)))
      = if N = c + e then 1 else 0 := by
  classical
  have hsG : serDer d G = 0 := by ext m'; simp [hG]
  have hGi := serDer_inv_of_serDer_eq_zero d G Ginv hGinv hsG
  have hGi' : ∀ m', d (coeff m' Ginv) = 0 := fun m' => by
    rw [← coeff_serDer, hGi, map_zero]
  have hcoarse' : ∀ k, shiftCoeff (PowerSeries.map ev G) c (yc k) = if k = k₀ then 1 else 0 :=
      fun k => by
    have := congrArg ev (hcoarse k)
    simp only [shiftCoeff] at this ⊢
    split_ifs at this ⊢ <;> simp_all
  -- the variation of an entry
  have hdE : ∀ y, d (hEntry (P * Ginv) N y)
      = if e ≤ N then hEntry Ginv (N - e) y else 0 := fun y => by
    simp only [hEntry]
    by_cases h1 : y ≤ N
    · rw [ite_eq_left h1, pulse_coeff d P Ginv e hP hGi']
      by_cases h2 : e ≤ N - y
      · rw [ite_eq_left h2, ite_eq_left (by omega), ite_eq_left (by omega), Nat.sub_right_comm]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h h2)]
        split_ifs <;> first | rfl | omega
    · rw [ite_eq_right_iff.mpr (fun h => absurd h h1), map_zero]
      split_ifs <;> first | rfl | omega
  have hdS : ∀ y, d (shiftCoeff G c y) = 0 := fun y => by
    simp only [shiftCoeff]; split_ifs <;> simp [hG]
  simp only [map_add, map_sum, Derivation.leibniz, smul_eq_mul, hdS, mul_zero, zero_add, hdE,
    map_mul]
  by_cases he : e ≤ N
  · simp only [ite_eq_left he]
    have hev : ∀ y, ev (hEntry Ginv (N - e) y) = hEntry (PowerSeries.map ev Ginv) (N - e) y :=
        fun y => by
      simp only [hEntry]; split_ifs <;> simp
    have hevS : ∀ y, ev (shiftCoeff G c y) = shiftCoeff (PowerSeries.map ev G) c y := fun y => by
      simp only [shiftCoeff]; split_ifs <;> simp
    simp only [hev, hevS, mul_comm (shiftCoeff (PowerSeries.map ev G) c _)]
    rw [ev_sum_columns ev G Ginv yc yf hinj c (N - e) k₀ hcoarse' hY]
    have h1 : PowerSeries.map ev G * PowerSeries.map ev Ginv = 1 := by
      rw [← map_mul, mul_comm, hGinv, map_one]
    rw [h1]
    rw [coeff_one]
    by_cases h2 : c ≤ N - e
    · rw [ite_eq_left h2]
      by_cases h3 : N = c + e
      · rw [ite_eq_left (by omega), ite_eq_left h3]
      · rw [ite_eq_right (by omega), ite_eq_right h3]
    · rw [ite_eq_right h2, ite_eq_right (by omega)]
  · rw [ite_eq_right (show ¬N = c + e by omega)]
    simp [ite_eq_right he]

/-- **The base-point crossing of one entry of the compression.**  For any source of
`H = P G⁻¹` (coarse rows `x_j`, fixed rows `x_p`, coarse columns `y_k`, fixed columns `y_q`) with
fixed block `D` of unit determinant, if the shifted record `z^c G` has coarse part `e_{k₀}`,
annihilates the fixed rows, and at the base point lies on the source columns, and if at the base
point the numerator vanishes at every shifted raised fixed row, then a numerator pulse `z^e`
crosses the entry `(j, k₀)` of the compression at the rows it meets:
`ev ∂ (W K_Q U)_{j,k₀} = [Q + x_j = c + e] - ∑_p ev((B D⁻¹)_{j p}) [Q + x_p = c + e]`. -/
theorem pulse_entry (ev : Kc →+* K) (d : Derivation ℚ Kc Kc) (P G Ginv : Kc⟦X⟧) (e : ℕ)
    (hP : ∀ m, d (coeff m P) = if m = e then 1 else 0) (hG : ∀ m, d (coeff m G) = 0)
    (hGinv : Ginv * G = 1) (xc : m → ℕ) (xf : n → ℕ) (yc : m → ℕ) (yf : n → ℕ)
    (hinj : Function.Injective (colVal yc yf)) (Q c : ℕ) (k₀ : m)
    (hcoarse : ∀ k, shiftCoeff G c (yc k) = if k = k₀ then 1 else 0)
    (hYsrc : ∀ p m', c + m' ≤ xf p → coeff m' G ≠ 0 → ∃ z, colVal yc yf z = c + m')
    (hnull : ∀ p, c ≤ xf p → coeff (xf p - c) (G * (P * Ginv)) = 0)
    (hY : ∀ m', coeff m' (PowerSeries.map ev G) ≠ 0 → ∃ z, colVal yc yf z = c + m')
    (hneutral : ∀ p, c ≤ Q + xf p → ev (coeff (Q + xf p - c) P) = 0)
    (hD : IsUnit (Matrix.of fun p q => hEntry (P * Ginv) (xf p) (yf q)).det) (j : m) :
    ev (d (compress (Matrix.of fun j q => hEntry (P * Ginv) (xc j) (yf q))
        (Matrix.of fun p k => hEntry (P * Ginv) (xf p) (yc k))
        (Matrix.of fun p q => hEntry (P * Ginv) (xf p) (yf q))⁻¹
        (Matrix.of fun j k => hEntry (P * Ginv) (Q + xc j) (yc k))
        (Matrix.of fun j q => hEntry (P * Ginv) (Q + xc j) (yf q))
        (Matrix.of fun p k => hEntry (P * Ginv) (Q + xf p) (yc k))
        (Matrix.of fun p q => hEntry (P * Ginv) (Q + xf p) (yf q)) j k₀))
      = (if Q + xc j = c + e then 1 else 0)
        - ∑ p, ev (((Matrix.of fun j q => hEntry (P * Ginv) (xc j) (yf q)) *
            (Matrix.of fun p q => hEntry (P * Ginv) (xf p) (yf q))⁻¹) j p)
            * (if Q + xf p = c + e then 1 else 0) := by
  classical
  set H := P * Ginv with hH
  set u : n → Kc := fun q => shiftCoeff G c (yf q)
  set π : ℕ → Kc := fun N => hEntry H N (yc k₀) + ∑ q, hEntry H N (yf q) * u q with hπdef
  set D := Matrix.of fun p q => hEntry H (xf p) (yf q)
  have hDD : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv _ hD
  have hcoarse' : ∀ k, shiftCoeff (PowerSeries.map ev G) c (yc k) = if k = k₀ then 1 else 0 :=
      fun k => by
    have := congrArg ev (hcoarse k)
    simp only [shiftCoeff] at this ⊢
    split_ifs at this ⊢ <;> simp_all
  have hGP : G * H = P := by rw [hH, mul_left_comm, mul_comm G, hGinv, mul_one]
  have hu : ∀ p, (Matrix.of fun p k => hEntry H (xf p) (yc k)) p k₀
      + ∑ q, D p q * u q = 0 := by
    intro p
    simp only [D, Matrix.of_apply, u]
    rw [sum_columns_shift G H yc yf hinj c (xf p) k₀ hcoarse
      (fun m' h1 h2 => hYsrc p m' h1 h2)]
    split_ifs with h
    · exact hnull p h
    · rfl
  rw [compress_record _ _ D D⁻¹ hDD _ _ _ _ j k₀ u hu (π (Q + xc j)) (fun p => π (Q + xf p))
    (by simp [π, u]) (fun p => by simp [π, u])]
  have hev0 : ∀ p, ev (π (Q + xf p)) = 0 := by
    intro p
    have hev : ∀ N y, ev (hEntry H N y) = hEntry (PowerSeries.map ev H) N y := fun N y => by
      simp only [hEntry]; split_ifs <;> simp
    have hevS : ∀ y, ev (shiftCoeff G c y) = shiftCoeff (PowerSeries.map ev G) c y := fun y => by
      simp only [shiftCoeff]; split_ifs <;> simp
    simp only [π, u, map_add, map_sum, map_mul, hev, hevS]
    rw [ev_sum_columns ev G H yc yf hinj c _ k₀ hcoarse' hY, ← map_mul, hGP]
    split_ifs with h
    · rw [coeff_map]; exact hneutral p h
    · rfl
  rw [record_crossing_one ev d _ _ _ hev0]
  have hder : ∀ N, ev (d (π N)) = if N = c + e then 1 else 0 := fun N =>
    ev_der_raised ev d P G Ginv e hP hG hGinv yc yf hinj c N k₀ hcoarse hY
  simp only [hder]

end Crossing

end SkewRibbonRecognition.Comparison
