-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/KeyedWaves.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/KeyedWaves.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/KeyedWaves.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.WaveCrossing

/-!
# The keyed one- and two-wave currents on the actual ordinary source

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, proof of `ph:finite-block`, the passage from the live
crossing to `ph:one` and `ph:two`): "Taking one or two actual waves ... gives
`C_{a,D} F_{D+a,i} = 0` and `C_{a,D} ∂_j F_{n,i} + C_{b,D} ∂_i F_{n,j} = 0`."

`actualCompress` is the compression `W K_Q U` of the actual ordinary source of `H = P G⁻¹`.  For a
keyed array `A_{jk}` with `∑_{j,k} A_{jk} W_{jk} = 0` identically that the pulses do not move,
`one_wave_current` and `actual_pulse_crossing` give the base-point keyed one-wave current
`∑ ev(A_{jk}) [a ≤ k] F_{j-k+a, i} = 0` (`actual_keyed_one_wave`), and `two_wave_current` and
`actual_pulse_crossing_two` give the keyed two-wave current
`∑ ev(A_{jk}) ([a ≤ k] ∂_{i'} F_{n,i} + [a' ≤ k] ∂_i F_{n,i'}) = 0`, `n = j - k + a + a' - M`
(`actual_keyed_two_wave`).  These are the shapes of the inputs `hone`, `htwo` of
`finite_block_of_keyed`, before the identification of the evaluated array with coarse
polynomials over the fine field.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix

variable {Kc K : Type*} [CommRing Kc] [Algebra ℚ Kc] [CommRing K] {k' : ℕ}
  {m : Type*} [Fintype m] [DecidableEq m]

/-- The compression `W K_Q U` of the actual ordinary source of `H`: coarse rows `jx j · r + s`,
coarse columns `ky k · r + t`, fixed rows and columns the retained blocks of `B₀`, `C₀`, raised
by `Q`. -/
noncomputable def actualCompress (H : Kc⟦X⟧) (M r v s t : ℕ) (B₀ C₀ : Fin k' → ℕ)
    (jx ky : m → ℕ) (Q : ℕ) : Matrix m m Kc :=
  compress
    (Matrix.of fun j (q : FixIdx M v B₀) => hEntry H (jx j * r + s) (q.1.1.val * r + C₀ q.1.2))
    (Matrix.of fun (p : FixIdx M v B₀) k => hEntry H (p.1.1.val * r + B₀ p.1.2) (ky k * r + t))
    (actualFixed H M r v B₀ C₀)⁻¹
    (Matrix.of fun j k => hEntry H (Q + (jx j * r + s)) (ky k * r + t))
    (Matrix.of fun j (q : FixIdx M v B₀) =>
      hEntry H (Q + (jx j * r + s)) (q.1.1.val * r + C₀ q.1.2))
    (Matrix.of fun (p : FixIdx M v B₀) k =>
      hEntry H (Q + (p.1.1.val * r + B₀ p.1.2)) (ky k * r + t))
    (Matrix.of fun (p q : FixIdx M v B₀) =>
      hEntry H (Q + (p.1.1.val * r + B₀ p.1.2)) (q.1.1.val * r + C₀ q.1.2))

/-- **The keyed one-wave current on the actual ordinary source.** -/
theorem actual_keyed_one_wave (ev : Kc →+* K) (d : Derivation ℚ Kc Kc) (P G Ginv : Kc⟦X⟧)
    (M r v s t : ℕ) (B₀ C₀ : Fin k' → ℕ) (hB : ∀ b, B₀ b < r) (hC : ∀ c, C₀ c < r) (hs : s ≤ v)
    (hvr : v < r) (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (hBinj : Function.Injective B₀)
    (hsB : ∀ b, B₀ b ≠ s) (jx ky : m → ℕ) (hjx : ∀ j, jx j ≤ M) (hjx1 : ∀ j, 1 ≤ jx j)
    (hky : ∀ k, ky k + 1 ≤ M) (Q : ℕ) (δ : ℤ) (hQ : (Q : ℤ) = M * r + δ) (a i : ℕ) (ha : 1 ≤ a)
    (haM : a ≤ M) (hi0 : 0 ≤ (i : ℤ) - δ) (hi2 : (i : ℤ) - δ < 2 * r)
    (hwrap : ∀ b, (i : ℤ) - δ ≠ r + B₀ b)
    (hP : ∀ n, d (coeff n P) = if n = (M - a) * r + i then 1 else 0)
    (hG : ∀ n, d (coeff n G) = 0) (hGinv : Ginv * G = 1)
    (hinj : Function.Injective (colVal (fun k => ky k * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2)))
    (hcoarse : ∀ k₀ k, shiftCoeff G (ky k₀ * r) (ky k * r + t) = if k = k₀ then 1 else 0)
    (hYsrc : ∀ k₀ (p : FixIdx M v B₀) n', ky k₀ * r + n' ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff n' G ≠ 0 → ∃ z, colVal (fun k => ky k * r + t)
        (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + n')
    (hnull : ∀ k₀ (p : FixIdx M v B₀), ky k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff (p.1.1.val * r + B₀ p.1.2 - ky k₀ * r) (G * (P * Ginv)) = 0)
    (hY : ∀ k₀ n', coeff n' (PowerSeries.map ev G) ≠ 0 → ∃ z, colVal (fun k => ky k * r + t)
        (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + n')
    (hneutral : ∀ k₀ (p : FixIdx M v B₀), ky k₀ * r ≤ Q + (p.1.1.val * r + B₀ p.1.2) →
      ev (coeff (Q + (p.1.1.val * r + B₀ p.1.2) - ky k₀ * r) P) = 0)
    (hDu : IsUnit (fixedBlock (alphabet (P * Ginv)) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det)
    (hD : IsUnit (actualFixed (P * Ginv) M r v B₀ C₀).det)
    (A : m → m → Kc) (hcur : ∑ j, ∑ k, A j k
      * actualCompress (P * Ginv) M r v s t B₀ C₀ jx ky Q j k = 0)
    (hA : ∀ j k, d (A j k) = 0) :
    ∑ j, ∑ k, ev (A j k) * (if a ≤ ky k then
        ev (coeffZ ((jx j : ℤ) + a - ky k) (ordinaryFP (alphabet (P * Ginv)) r s δ
          (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) i)) else 0) = 0 := by
  have h := one_wave_current ev d Finset.univ Finset.univ A
    (actualCompress (P * Ginv) M r v s t B₀ C₀ jx ky Q) hcur hA
  have hcross : ∀ j k, ev (d (actualCompress (P * Ginv) M r v s t B₀ C₀ jx ky Q j k))
      = -(if a ≤ ky k then ev (coeffZ ((jx j : ℤ) + a - ky k) (ordinaryFP (alphabet (P * Ginv))
          r s δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) i)) else 0) := fun j k =>
    actual_pulse_crossing ev d P G Ginv M r v s t B₀ C₀ hB hC hs hvr hlo hBinj hsB jx ky hjx hjx1
      hky Q δ hQ a i ha haM hi0 hi2 hwrap hP hG hGinv hinj k (hcoarse k) (hYsrc k)
      (hnull k) (hY k) (hneutral k) hDu hD j
  simp only [hcross, mul_neg, Finset.sum_neg_distrib, neg_eq_zero] at h
  exact h

/-- **The keyed two-wave current on the actual ordinary source.** -/
theorem actual_keyed_two_wave (ev : Kc →+* K) (d d' d₀ d₀' : Derivation ℚ Kc Kc)
    (P G Ginv : Kc⟦X⟧) (M r v s t : ℕ) (B₀ C₀ : Fin k' → ℕ) (hB : ∀ b, B₀ b < r)
    (hC : ∀ c, C₀ c < r) (hs : s ≤ v) (hvr : v < r) (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v)
    (hBinj : Function.Injective B₀) (hsB : ∀ b, B₀ b ≠ s) (jx ky : m → ℕ)
    (hjx : ∀ j, jx j ≤ M) (hky : ∀ k, ky k + 1 ≤ M) (Q : ℕ) (δ : ℤ)
    (hQ : (Q : ℤ) = M * r + δ) (a i a' i' : ℕ) (ha : 1 ≤ a) (haM : a ≤ M) (ha' : 1 ≤ a')
    (haM' : a' ≤ M) (hi0 : 0 ≤ (i : ℤ) - δ) (hi2 : (i : ℤ) - δ < 2 * r)
    (hi0' : 0 ≤ (i' : ℤ) - δ) (hi2' : (i' : ℤ) - δ < 2 * r)
    (hwrap : ∀ b, (i : ℤ) - δ ≠ r + B₀ b) (hwrap' : ∀ b, (i' : ℤ) - δ ≠ r + B₀ b)
    (hP : ∀ n, d (coeff n P) = if n = (M - a) * r + i then 1 else 0)
    (hP' : ∀ n, d' (coeff n P) = if n = (M - a') * r + i' then 1 else 0)
    (hP₀ : ∀ n, d₀ (coeff n P) = if n = i then 1 else 0)
    (hP₀' : ∀ n, d₀' (coeff n P) = if n = i' then 1 else 0)
    (hG : ∀ n, d (coeff n G) = 0) (hG' : ∀ n, d' (coeff n G) = 0)
    (hG₀ : ∀ n, d₀ (coeff n G) = 0) (hG₀' : ∀ n, d₀' (coeff n G) = 0) (hGinv : Ginv * G = 1)
    (hinj : Function.Injective (colVal (fun k => ky k * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2)))
    (hcoarse : ∀ k₀ k, shiftCoeff G (ky k₀ * r) (ky k * r + t) = if k = k₀ then 1 else 0)
    (hYsrc : ∀ k₀ (p : FixIdx M v B₀) n', ky k₀ * r + n' ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff n' G ≠ 0 → ∃ z, colVal (fun k => ky k * r + t)
        (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + n')
    (hnull : ∀ k₀ (p : FixIdx M v B₀), ky k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff (p.1.1.val * r + B₀ p.1.2 - ky k₀ * r) (G * (P * Ginv)) = 0)
    (hY : ∀ k₀ n', coeff n' (PowerSeries.map ev G) ≠ 0 → ∃ z, colVal (fun k => ky k * r + t)
        (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + n')
    (hneutral : ∀ k₀ (p : FixIdx M v B₀), ky k₀ * r ≤ Q + (p.1.1.val * r + B₀ p.1.2) →
      ev (coeff (Q + (p.1.1.val * r + B₀ p.1.2) - ky k₀ * r) P) = 0)
    (hDu : IsUnit (fixedBlock (alphabet (P * Ginv)) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det)
    (hD : IsUnit (actualFixed (P * Ginv) M r v B₀ C₀).det)
    (A : m → m → Kc) (hcur : ∑ j, ∑ k, A j k
      * actualCompress (P * Ginv) M r v s t B₀ C₀ jx ky Q j k = 0)
    (hA : ∀ j k, d (A j k) = 0) (hA' : ∀ j k, d' (A j k) = 0) :
    ∑ j, ∑ k, ev (A j k) *
      ((if a ≤ ky k then
          ev (coeffZ ((jx j : ℤ) + a + a' - M - ky k) (serDer d₀' (ordinaryFP
            (alphabet (P * Ginv)) r s δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) i)))
        else 0)
      + (if a' ≤ ky k then
          ev (coeffZ ((jx j : ℤ) + a + a' - M - ky k) (serDer d₀ (ordinaryFP
            (alphabet (P * Ginv)) r s δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) i')))
        else 0)) = 0 := by
  have h := two_wave_current ev d d' Finset.univ Finset.univ A
    (actualCompress (P * Ginv) M r v s t B₀ C₀ jx ky Q) hcur hA hA'
  have hcross : ∀ j k, ev (d' (d (actualCompress (P * Ginv) M r v s t B₀ C₀ jx ky Q j k)))
      = -((if a ≤ ky k then
            ev (coeffZ ((jx j : ℤ) + a + a' - M - ky k) (serDer d₀' (ordinaryFP
              (alphabet (P * Ginv)) r s δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) i)))
          else 0)
        + (if a' ≤ ky k then
            ev (coeffZ ((jx j : ℤ) + a + a' - M - ky k) (serDer d₀ (ordinaryFP
              (alphabet (P * Ginv)) r s δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) i')))
          else 0)) := fun j k =>
    actual_pulse_crossing_two ev d d' d₀ d₀' P G Ginv M r v s t B₀ C₀ hB hC hs hvr hlo hBinj hsB
      jx ky hjx hky Q δ hQ a i a' i' ha haM ha' haM' hi0 hi2 hi0' hi2' hwrap hwrap' hP hP' hP₀ hP₀'
      hG hG' hG₀ hG₀' hGinv hinj k (hcoarse k) (hYsrc k) (hnull k) (hY k) (hneutral k) hDu hD j
  simp only [hcross, mul_neg, Finset.sum_neg_distrib, neg_eq_zero] at h
  exact h

end SkewRibbonRecognition.Comparison
