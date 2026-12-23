-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/TwoPulseCrossing.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/TwoPulseCrossing.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/TwoPulseCrossing.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.PulseCrossing

/-!
# The two-wave crossing of numerator pulses at the base point

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, proof of `ph:finite-block`, the two-wave equation
`ph:two`): "the second equation contains both pulse assignments and the variation of the inverse
against the old crossing".

For two numerator pulses `∂P = z^e`, `∂'P = z^{e'}`, both annihilating the denominator, the raised
values of the record are linear in the numerator, so `∂' ∂ π = 0`, and `record_crossing_two` gives,
at a base point where the numerator vanishes at every shifted raised fixed row,
`ev ∂' ∂ (W K_Q U)_{j,k₀}
  = -∑_p (ev(∂' (B D⁻¹)_{j p}) [Q + x_p = c + e] + ev(∂ (B D⁻¹)_{j p}) [Q + x_p = c + e'])`:
each pulse meets its own fixed row, read against the variation of the row record under the other.

* `der_hEntry_pulse`: `∂ h_{N - y} = [e ≤ N] [z^{N - e - y}] G⁻¹`.
* `der_der_raised`: `∂' ∂ π_N = 0`.
* `pulse_entry_two`: the base-point two-wave crossing of one entry of the compression.
* `one_wave_current`, `two_wave_current`: an identically vanishing effective current, against a
  keyed array the pulses do not move, makes the base-point variations orthogonal to the array.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix

variable {Kc K : Type*} [CommRing Kc] [Algebra ℚ Kc] [CommRing K]
  {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [CommRing K] in
/-- A pulse on an entry of the source of `H = P G⁻¹`. -/
theorem der_hEntry_pulse (d : Derivation ℚ Kc Kc) (P G Ginv : Kc⟦X⟧) (e : ℕ)
    (hP : ∀ m, d (coeff m P) = if m = e then 1 else 0) (hG : ∀ m, d (coeff m G) = 0)
    (hGinv : Ginv * G = 1) (N y : ℕ) :
    d (hEntry (P * Ginv) N y) = if e ≤ N then hEntry Ginv (N - e) y else 0 := by
  have hsG : serDer d G = 0 := by ext m'; simp [hG]
  have hGi := serDer_inv_of_serDer_eq_zero d G Ginv hGinv hsG
  have hGi' : ∀ m', d (coeff m' Ginv) = 0 := fun m' => by
    rw [← coeff_serDer, hGi, map_zero]
  simp only [hEntry]
  by_cases h1 : y ≤ N
  · rw [ite_eq_left h1, pulse_coeff d P Ginv e hP hGi']
    by_cases h2 : e ≤ N - y
    · rw [ite_eq_left h2, ite_eq_left (by omega), ite_eq_left (by omega), Nat.sub_right_comm]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h h2)]
      split_ifs <;> first | rfl | omega
  · rw [ite_eq_right_iff.mpr (fun h => absurd h h1), map_zero]
    split_ifs <;> first | rfl | omega

omit [CommRing K] [Fintype m] [DecidableEq m] [DecidableEq n] in
/-- **The raised values are linear in the numerator**: `∂' ∂ π_N = 0` for a numerator pulse `∂`
and any `∂'` annihilating the denominator. -/
theorem der_der_raised (d d' : Derivation ℚ Kc Kc) (P G Ginv : Kc⟦X⟧) (e : ℕ)
    (hP : ∀ m, d (coeff m P) = if m = e then 1 else 0) (hG : ∀ m, d (coeff m G) = 0)
    (hG' : ∀ m, d' (coeff m G) = 0) (hGinv : Ginv * G = 1) (yc0 : ℕ) (yf : n → ℕ) (c N : ℕ) :
    d' (d (hEntry (P * Ginv) N yc0
        + ∑ q, hEntry (P * Ginv) N (yf q) * shiftCoeff G c (yf q))) = 0 := by
  have hsG : serDer d' G = 0 := by ext m'; simp [hG']
  have hGi := serDer_inv_of_serDer_eq_zero d' G Ginv hGinv hsG
  have hGi' : ∀ m', d' (coeff m' Ginv) = 0 := fun m' => by
    rw [← coeff_serDer, hGi, map_zero]
  have hdS : ∀ (δ : Derivation ℚ Kc Kc), (∀ m, δ (coeff m G) = 0) →
      ∀ y, δ (shiftCoeff G c y) = 0 := fun δ hδ y => by
    simp only [shiftCoeff]; split_ifs <;> simp [hδ]
  have hdE : ∀ M y, d' (hEntry Ginv M y) = 0 := fun M y => by
    simp only [hEntry]; split_ifs <;> simp [hGi']
  simp only [map_add, map_sum, Derivation.leibniz, smul_eq_mul, hdS d hG, hdS d' hG', mul_zero,
    zero_add, der_hEntry_pulse d P G Ginv e hP hG hGinv]
  simp [apply_ite d', hdE]

/-- **The base-point two-wave crossing of one entry of the compression.**  Under the hypotheses of
`pulse_entry` for two numerator pulses `z^e` and `z^{e'}`, each annihilating the denominator,
`ev ∂' ∂ (W K_Q U)_{j,k₀}
  = -∑_p (ev(∂' X_{j p}) [Q + x_p = c + e] + ev(∂ X_{j p}) [Q + x_p = c + e'])`
with `X = B D⁻¹` the row record. -/
theorem pulse_entry_two (ev : Kc →+* K) (d d' : Derivation ℚ Kc Kc) (P G Ginv : Kc⟦X⟧)
    (e e' : ℕ) (hP : ∀ m, d (coeff m P) = if m = e then 1 else 0)
    (hP' : ∀ m, d' (coeff m P) = if m = e' then 1 else 0) (hG : ∀ m, d (coeff m G) = 0)
    (hG' : ∀ m, d' (coeff m G) = 0)
    (hGinv : Ginv * G = 1) (xc : m → ℕ) (xf : n → ℕ) (yc : m → ℕ) (yf : n → ℕ)
    (hinj : Function.Injective (colVal yc yf)) (Q c : ℕ) (k₀ : m)
    (hcoarse : ∀ k, shiftCoeff G c (yc k) = if k = k₀ then 1 else 0)
    (hYsrc : ∀ p m', c + m' ≤ xf p → coeff m' G ≠ 0 → ∃ z, colVal yc yf z = c + m')
    (hnull : ∀ p, c ≤ xf p → coeff (xf p - c) (G * (P * Ginv)) = 0)
    (hY : ∀ m', coeff m' (PowerSeries.map ev G) ≠ 0 → ∃ z, colVal yc yf z = c + m')
    (hneutral : ∀ p, c ≤ Q + xf p → ev (coeff (Q + xf p - c) P) = 0)
    (hD : IsUnit (Matrix.of fun p q => hEntry (P * Ginv) (xf p) (yf q)).det) (j : m) :
    ev (d' (d (compress (Matrix.of fun j q => hEntry (P * Ginv) (xc j) (yf q))
        (Matrix.of fun p k => hEntry (P * Ginv) (xf p) (yc k))
        (Matrix.of fun p q => hEntry (P * Ginv) (xf p) (yf q))⁻¹
        (Matrix.of fun j k => hEntry (P * Ginv) (Q + xc j) (yc k))
        (Matrix.of fun j q => hEntry (P * Ginv) (Q + xc j) (yf q))
        (Matrix.of fun p k => hEntry (P * Ginv) (Q + xf p) (yc k))
        (Matrix.of fun p q => hEntry (P * Ginv) (Q + xf p) (yf q)) j k₀)))
      = -∑ p, (ev (d' (((Matrix.of fun j q => hEntry (P * Ginv) (xc j) (yf q)) *
            (Matrix.of fun p q => hEntry (P * Ginv) (xf p) (yf q))⁻¹) j p))
              * (if Q + xf p = c + e then 1 else 0)
          + ev (d (((Matrix.of fun j q => hEntry (P * Ginv) (xc j) (yf q)) *
            (Matrix.of fun p q => hEntry (P * Ginv) (xf p) (yf q))⁻¹) j p))
              * (if Q + xf p = c + e' then 1 else 0)) := by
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
  have h2 : ∀ N, d' (d (π N)) = 0 := fun N =>
    der_der_raised d d' P G Ginv e hP hG hG' hGinv (yc k₀) yf c N
  rw [record_crossing_two ev d d' _ _ _ hev0 (fun p => h2 _), h2, map_zero, zero_sub]
  have hder : ∀ N, ev (d (π N)) = if N = c + e then 1 else 0 := fun N =>
    ev_der_raised ev d P G Ginv e hP hG hGinv yc yf hinj c N k₀ hcoarse hY
  have hder' : ∀ N, ev (d' (π N)) = if N = c + e' then 1 else 0 := fun N =>
    ev_der_raised ev d' P G Ginv e' hP' hG' hGinv yc yf hinj c N k₀ hcoarse hY
  simp only [hder, hder']

end SkewRibbonRecognition.Comparison

namespace SkewRibbonRecognition.Comparison

section Current

variable {Kc K : Type*} [CommRing Kc] [Algebra ℚ Kc] [CommRing K] {ι κ : Type*}

/-- **The one-wave current at the base point.**  If the effective current `∑ 𝒜_{j k} W_{j k}`
vanishes identically and the pulse does not move the keyed array, the base-point variation of the
compression is orthogonal to the array: `∑ ev(𝒜_{j k}) ev(∂ W_{j k}) = 0`.  With
`actual_pulse_crossing` for `ev ∂ W_{j k}` this is the one-wave input of `finite_block_of_keyed`. -/
theorem one_wave_current (ev : Kc →+* K) (d : Derivation ℚ Kc Kc) (s : Finset ι) (t : Finset κ)
    (A W : ι → κ → Kc) (hcur : ∑ j ∈ s, ∑ k ∈ t, A j k * W j k = 0)
    (hA : ∀ j k, d (A j k) = 0) :
    ∑ j ∈ s, ∑ k ∈ t, ev (A j k) * ev (d (W j k)) = 0 := by
  have h := congrArg (fun x => ev (d x)) hcur
  simpa [map_sum, Derivation.leibniz, hA] using h

/-- **The two-wave current at the base point.**  Under the same hypotheses for two pulses,
`∑ ev(𝒜_{j k}) ev(∂' ∂ W_{j k}) = 0`.  With `pulse_entry_two` for `ev ∂' ∂ W_{j k}` this is the
two-wave input of `finite_block_of_keyed`. -/
theorem two_wave_current (ev : Kc →+* K) (d d' : Derivation ℚ Kc Kc) (s : Finset ι)
    (t : Finset κ) (A W : ι → κ → Kc) (hcur : ∑ j ∈ s, ∑ k ∈ t, A j k * W j k = 0)
    (hA : ∀ j k, d (A j k) = 0) (hA' : ∀ j k, d' (A j k) = 0) :
    ∑ j ∈ s, ∑ k ∈ t, ev (A j k) * ev (d' (d (W j k))) = 0 := by
  have h := congrArg (fun x => ev (d' (d x))) hcur
  simpa [map_sum, Derivation.leibniz, hA, hA'] using h

end Current

end SkewRibbonRecognition.Comparison
