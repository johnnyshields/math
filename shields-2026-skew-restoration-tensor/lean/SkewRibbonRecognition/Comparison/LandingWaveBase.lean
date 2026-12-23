-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingWaveBase.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingWaveBase.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingWaveBase.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.BaseWaves
import SkewRibbonRecognition.Comparison.ResponseMap
import SkewRibbonRecognition.Comparison.LandingWaveCross

/-!
# The one-wave current of a base chart with returns

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `app:first-responses`, `ph:gradient`,
equation `ph:ordinary-gradient`: "A genuine high wave at cutoff `a` shifts the complete native
variation by `u^{M-a}`.  Differentiation of the full baseline, including the inverse variation
against its old crossing, gives" the cutoff equation.

`base_wave_orientation` is `base_keyed_one_wave` on a base chart whose numerator carries the
returned coefficients `R_ℓ`: the raised values of the base numerator at the fixed rows are no
longer zero but the returned coefficients read at the single fixed row they meet (`hret₀`), and
the effective current `hcur` on the wave chart is the full comparison with the wave.  The variation
of the current is then the response term `[a ≤ k] F_{j - k + a, i}` of `base_keyed_one_wave` plus
the returned coefficients read against the coordinate variation `∂_i` of the row record `T = L_β`,
shifted by `u^{M-a}` (`der_rowRecordAt_shift`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix

section Base

variable {L : Type*} [CommRing L] [Algebra ℚ L] {k' : ℕ} {m : Type*} [Fintype m]
  [DecidableEq m]

/-- The premises of the wave chart of a base chart with returns: `wave_premises` without the
vanishing of the raised values. -/
theorem wave_premises_returned (P₀ G₀ Ginv₀ : L⟦X⟧) (hGinv₀ : Ginv₀ * G₀ = 1) (e : ℕ)
    (M r v : ℕ) (B₀ C₀ : Fin k' → ℕ) (ky : m → ℕ) (t : ℕ)
    (hcoarse₀ : ∀ k₀ k, shiftCoeff G₀ (ky k₀ * r) (ky k * r + t) = if k = k₀ then 1 else 0)
    (hY₀ : ∀ k₀ n', coeff n' G₀ ≠ 0 → ∃ z, colVal (fun k => ky k * r + t)
        (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + n')
    (hnull₀ : ∀ k₀ (p : FixIdx M v B₀), ky k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff (p.1.1.val * r + B₀ p.1.2 - ky k₀ * r) P₀ = 0)
    (hoff : ∀ k₀ (p : FixIdx M v B₀), ky k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      p.1.1.val * r + B₀ p.1.2 - ky k₀ * r ≠ e) :
    (waveLift Ginv₀ * waveLift G₀ = 1) ∧
    (∀ k₀ k, shiftCoeff (waveLift G₀) (ky k₀ * r) (ky k * r + t) = if k = k₀ then 1 else 0) ∧
    (∀ k₀ (p : FixIdx M v B₀) n', ky k₀ * r + n' ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff n' (waveLift G₀) ≠ 0 → ∃ z, colVal (fun k => ky k * r + t)
        (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + n') ∧
    (∀ k₀ (p : FixIdx M v B₀), ky k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff (p.1.1.val * r + B₀ p.1.2 - ky k₀ * r)
        (waveLift G₀ * (waveP P₀ e e * waveLift Ginv₀)) = 0) ∧
    (∀ k₀ n', coeff n' (PowerSeries.map waveEv (waveLift G₀)) ≠ 0 →
      ∃ z, colVal (fun k => ky k * r + t)
        (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + n') := by
  have hinv : waveLift Ginv₀ * waveLift G₀ = 1 := by
    unfold waveLift; rw [← map_mul, hGinv₀, map_one]
  refine ⟨hinv, fun k₀ k => ?_, fun k₀ p n' _ hn => hY₀ k₀ n' fun h0 => hn ?_,
    fun k₀ p hp => ?_, fun k₀ n' hn => hY₀ k₀ n' (by rwa [map_waveEv_waveLift] at hn)⟩
  · rw [shiftCoeff_waveLift, hcoarse₀]; split_ifs <;> simp
  · rw [coeff_waveLift, h0, map_zero]
  · rw [show waveLift G₀ * (waveP P₀ e e * waveLift Ginv₀) = waveP P₀ e e by
      rw [mul_comm, mul_assoc, hinv, mul_one], coeff_waveP, hnull₀ k₀ p hp,
      if_neg (hoff k₀ p hp), if_neg (hoff k₀ p hp)]
    simp

end Base

section Orientation

variable {L : Type*} [CommRing L] [Algebra ℚ L] {k' : ℕ} {m : Type*} [Fintype m]
  [DecidableEq m]

/-- **The one-wave current of a base chart with returns.**  `base_keyed_one_wave` with the raised
values of the base numerator at the fixed rows the returned coefficients `R_ℓ` (`hret₀`): the
keyed array `A` against the variation of the compression is
`∑ A_{jk} ([a ≤ k] F_{j-k+a,i} + ∑_ℓ R_ℓ [∂_i T_{j - (ℓ+k-M-τ) - (M-a)}]) = 0`, with `T = L_β` the
row record and `∂_i` the coordinate variation of the numerator at `i`. -/
theorem base_wave_orientation (P₀ G₀ Ginv₀ : L⟦X⟧) (hGinv₀ : Ginv₀ * G₀ = 1) (R : ℕ → L)
    (M r v s t : ℕ) (B₀ C₀ : Fin k' → ℕ) (hB : ∀ b, B₀ b < r) (hC : ∀ c, C₀ c < r) (hs : s ≤ v)
    (hvr : v < r) (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (hBinj : Function.Injective B₀)
    (hsB : ∀ b, B₀ b ≠ s) (jx ky : m → ℕ) (hjx : ∀ j, jx j ≤ M) (hjx1 : ∀ j, 1 ≤ jx j)
    (hky : ∀ k, ky k + 1 ≤ M) (Q : ℕ) (δ : ℤ) (hQ : (Q : ℤ) = M * r + δ) (a i : ℕ) (ha : 1 ≤ a)
    (haM : a ≤ M) (hi0 : 0 ≤ (i : ℤ) - δ) (hi2 : (i : ℤ) - δ < 2 * r)
    (hwrap : ∀ b, (i : ℤ) - δ ≠ r + B₀ b)
    (hinj : Function.Injective (colVal (fun k => ky k * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2)))
    (hcoarse₀ : ∀ k₀ k, shiftCoeff G₀ (ky k₀ * r) (ky k * r + t) = if k = k₀ then 1 else 0)
    (hY₀ : ∀ k₀ n', coeff n' G₀ ≠ 0 → ∃ z, colVal (fun k => ky k * r + t)
        (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + n')
    (hnull₀ : ∀ k₀ (p : FixIdx M v B₀), ky k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff (p.1.1.val * r + B₀ p.1.2 - ky k₀ * r) P₀ = 0)
    (hoff : ∀ k₀ (p : FixIdx M v B₀), ky k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      p.1.1.val * r + B₀ p.1.2 - ky k₀ * r ≠ (M - a) * r + i)
    (β τ : ℕ)
    (hret₀ : ∀ k₀ (p : FixIdx M v B₀), (if ky k₀ * r ≤ Q + (p.1.1.val * r + B₀ p.1.2) then
        coeff (Q + (p.1.1.val * r + B₀ p.1.2) - ky k₀ * r) P₀ else 0)
      = ∑ ℓ ∈ Finset.Icc 1 M, R ℓ *
          (if B₀ p.1.2 = β ∧ p.1.1.val + M + τ = ky k₀ + ℓ then 1 else 0))
    (hDu₀ : IsUnit (fixedBlock (alphabet (P₀ * Ginv₀)) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det)
    (hD₀ : IsUnit (actualFixed (P₀ * Ginv₀) M r v B₀ C₀).det) (A : m → m → L)
    (D : Derivation ℚ L L) (hP₀ : ∀ n, D (coeff n P₀) = if n = i then 1 else 0)
    (hG₀ : ∀ n, D (coeff n G₀) = 0)
    (hcur : ∑ j, ∑ k, waveC (A j k) * actualCompress
      (waveP P₀ ((M - a) * r + i) ((M - a) * r + i) * waveLift Ginv₀) M r v s t B₀ C₀ jx ky Q j k
        = 0) :
    ∑ j, ∑ k, A j k * ((if a ≤ ky k then
        coeffZ ((jx j : ℤ) + a - ky k) (ordinaryFP (alphabet (P₀ * Ginv₀)) r s δ
          (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) i) else 0)
      + ∑ ℓ ∈ Finset.Icc 1 M, R ℓ *
        (if M + τ ≤ ℓ + ky k ∧ ℓ + ky k - (M + τ) ≤ jx j then
          (if M - a ≤ jx j - (ℓ + ky k - (M + τ)) then
            D (coeff (jx j - (ℓ + ky k - (M + τ)) - (M - a))
              (rowRecordAt (alphabet (P₀ * Ginv₀)) r s (fun b => (B₀ b : ℤ))
                (fun c => (C₀ c : ℤ)) (β : ℤ))) else 0) else 0)) = 0 := by
  classical
  set e := (M - a) * r + i
  set P := waveP P₀ e e
  have hsr : s < r := by omega
  have hmap : PowerSeries.map waveEv (P * waveLift Ginv₀) = P₀ * Ginv₀ := by
    rw [map_mul, map_waveEv_waveP, map_waveEv_waveLift]
  have hDu : IsUnit (fixedBlock (alphabet (P * waveLift Ginv₀)) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det := isUnit_fixedBlock_wave _ r _ _ (by rwa [hmap])
  have hD : IsUnit (actualFixed (P * waveLift Ginv₀) M r v B₀ C₀).det :=
    isUnit_actualFixed_wave _ M r v B₀ C₀ (by rwa [hmap])
  obtain ⟨hinv, hcoarse, hYsrc, hnull, hY⟩ := wave_premises_returned P₀ G₀ Ginv₀ hGinv₀ e M r v
    B₀ C₀ ky t hcoarse₀ hY₀ hnull₀ hoff
  have hPd₀ : ∀ n, mvSerDer D (coeff n P) = if n = i then 1 else 0 := by
    intro n
    rw [mvSerDer_coeff_waveP, hP₀]
    split_ifs <;> simp
  have hGd₀ : ∀ n, mvSerDer D (coeff n (waveLift G₀)) = 0 := by
    intro n
    rw [mvSerDer_coeff_waveLift, hG₀, map_zero]
  have hPd : ∀ n, waveDer 0 (coeff n P) = if n = (M - a) * r + i then 1 else 0 :=
    fun n => (waveDer_coeff_waveP P₀ e e n).1
  have hGd : ∀ n, waveDer 0 (coeff n (waveLift G₀)) = 0 := fun n => waveDer_coeff_waveLift 0 G₀ n
  have hwE : ∀ n, waveEv (coeff n P) = coeff n P₀ := fun n => by
    rw [← PowerSeries.coeff_map, show PowerSeries.map waveEv P = P₀ from map_waveEv_waveP P₀ e e]
  have hrr : ∀ n, waveEv (coeff n (rowRecordAt (alphabet (P * waveLift Ginv₀)) r s
      (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) (β : ℤ))) = coeff n (rowRecordAt
        (alphabet (P₀ * Ginv₀)) r s (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) (β : ℤ)) := by
    intro n
    have h1 := rowRecordAt_map waveEv (alphabet (P * waveLift Ginv₀)) r s
      (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) hDu (β : ℤ)
    have h2 : (fun m => waveEv (alphabet (P * waveLift Ginv₀) m)) = alphabet (P₀ * Ginv₀) := by
      funext m'
      have := alphabet_map waveEv (P * waveLift Ginv₀) m'
      rw [hmap] at this
      exact this.symm
    rw [h2] at h1
    rw [h1, PowerSeries.coeff_map]
  have hret : ∀ k₀ (p : FixIdx M v B₀), (if ky k₀ * r ≤ Q + (p.1.1.val * r + B₀ p.1.2) then
        waveEv (coeff (Q + (p.1.1.val * r + B₀ p.1.2) - ky k₀ * r) P) else 0)
      = ∑ ℓ ∈ Finset.Icc 1 M, waveEv (waveC (R ℓ)) *
          (if B₀ p.1.2 = β ∧ p.1.1.val + M + τ = ky k₀ + ℓ then 1 else 0) := by
    intro k₀ p
    simp only [hwE, waveEv_C]
    exact hret₀ k₀ p
  have hcross : ∀ j k, waveEv (waveDer 0 (actualCompress (P * waveLift Ginv₀) M r v s t B₀ C₀
      jx ky Q j k)) = -((if a ≤ ky k then
        coeffZ ((jx j : ℤ) + a - ky k) (ordinaryFP (alphabet (P₀ * Ginv₀)) r s δ
          (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) i) else 0)
      + ∑ ℓ ∈ Finset.Icc 1 M, R ℓ *
        (if M + τ ≤ ℓ + ky k ∧ ℓ + ky k - (M + τ) ≤ jx j then
          (if M - a ≤ jx j - (ℓ + ky k - (M + τ)) then
            D (coeff (jx j - (ℓ + ky k - (M + τ)) - (M - a))
              (rowRecordAt (alphabet (P₀ * Ginv₀)) r s (fun b => (B₀ b : ℤ))
                (fun c => (C₀ c : ℤ)) (β : ℤ))) else 0) else 0)) := by
    intro j k
    rw [actual_pulse_crossing_returned waveEv (waveDer 0) P (waveLift G₀) (waveLift Ginv₀)
      (fun ℓ => waveC (R ℓ)) M r v s t B₀ C₀ hB hC hs hvr hlo hBinj hsB jx ky hjx hjx1 hky Q δ hQ
      a i ha haM hi0 hi2 hwrap hPd hGd hinv hinj k (hcoarse k) (hYsrc k) (hnull k) (hY k) β τ
      (hret k) hDu hD j, neg_add, sub_eq_add_neg]
    congr 1
    · congr 1
      split_ifs
      · rw [map_coeffZ_ordinaryFP waveEv _ r s δ _ _ hDu, hmap]
      · rfl
    · congr 1
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [waveEv_C]
      congr 1
      by_cases hc : M + τ ≤ ℓ + ky k ∧ ℓ + ky k - (M + τ) ≤ jx j
      · simp only [ite_eq_left hc]
        rw [der_rowRecordAt_shift (waveDer 0) (mvSerDer D) P (waveLift G₀) (waveLift Ginv₀) r
          (M - a) i hPd hGd hPd₀ hGd₀ hinv s B₀ C₀ hB hsr hBinj hDu (β : ℤ)]
        by_cases hMa : M - a ≤ jx j - (ℓ + ky k - (M + τ))
        · rw [ite_eq_left hMa, ite_eq_left hMa, waveEv_mvSerDer, hrr]
        · rw [ite_eq_right hMa, ite_eq_right hMa, map_zero]
      · simp only [ite_eq_right hc, map_zero]
  have h := one_wave_current waveEv (waveDer 0) Finset.univ Finset.univ (fun j k => waveC (A j k))
    (fun j k => actualCompress (P * waveLift Ginv₀) M r v s t B₀ C₀ jx ky Q j k) hcur
    (fun j k => waveDer_C 0 _)
  simp only [hcross, waveEv_C, mul_neg, Finset.sum_neg_distrib, neg_eq_zero] at h
  exact h

end Orientation

section Raised

variable {K : Type*} [CommRing K] {k' : ℕ}

/-- **The raised values of the whole numerator at the fixed rows are the returned coefficients.**
With `P = P_n + z^s (R(z^r) - R_0)`, the neutral part vanishing at the raised fixed row, and
`Q + β = (M + τ) r + s`, the raised value of `P` at the fixed row `q r + b` against the column
record `k r` is `∑_ℓ R_ℓ [b = β ∧ q + M + τ = k + ℓ]`. -/
theorem raised_returned (Pn : K⟦X⟧) (R : ℕ → K) (M r v s : ℕ) (B₀ : Fin k' → ℕ)
    (hr : 0 < r) (hB : ∀ b, B₀ b < r) (Q β τ k₀ : ℕ) (hβ : β < r) (hQβ : Q + β = (M + τ) * r + s)
    (hfn : ∀ p : FixIdx M v B₀, k₀ * r ≤ Q + (p.1.1.val * r + B₀ p.1.2) →
      coeff (Q + (p.1.1.val * r + B₀ p.1.2) - k₀ * r) Pn = 0) (p : FixIdx M v B₀) :
    (if k₀ * r ≤ Q + (p.1.1.val * r + B₀ p.1.2) then
      coeff (Q + (p.1.1.val * r + B₀ p.1.2) - k₀ * r)
        (Pn + ((returnedShift M r s R : Polynomial K) : K⟦X⟧)) else 0)
      = ∑ ℓ ∈ Finset.Icc 1 M, R ℓ *
          (if B₀ p.1.2 = β ∧ p.1.1.val + M + τ = k₀ + ℓ then 1 else 0) := by
  classical
  have hcoef : ∀ e : ℕ, coeff e (Pn + ((returnedShift M r s R : Polynomial K) : K⟦X⟧))
      = coeff e Pn + ∑ ℓ ∈ Finset.Icc 1 M, if e = s + ℓ * r then R ℓ else 0 := fun e => by
    rw [map_add, Polynomial.coeff_coe, coeff_returnedShift]
  have hb := hB p.1.2
  have hiff : ∀ ℓ, (Q + (p.1.1.val * r + B₀ p.1.2) = k₀ * r + (s + ℓ * r)) ↔
      (B₀ p.1.2 = β ∧ p.1.1.val + M + τ = k₀ + ℓ) := fun ℓ =>
    returned_meets_row hr hβ hb hQβ
  by_cases h : k₀ * r ≤ Q + (p.1.1.val * r + B₀ p.1.2)
  · rw [ite_eq_left h, hcoef, hfn p h, zero_add]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    by_cases hc : B₀ p.1.2 = β ∧ p.1.1.val + M + τ = k₀ + ℓ
    · rw [ite_eq_left hc, mul_one, ite_eq_left]
      have := (hiff ℓ).mpr hc
      omega
    · rw [ite_eq_right hc, mul_zero, ite_eq_right]
      intro he
      exact hc ((hiff ℓ).mp (by omega))
  · rw [ite_eq_right h]
    symm
    refine Finset.sum_eq_zero fun ℓ _ => ?_
    have hc : ¬ (B₀ p.1.2 = β ∧ p.1.1.val + M + τ = k₀ + ℓ) := fun hc => h (by
      have := (hiff ℓ).mpr hc
      omega)
    rw [ite_eq_right hc, mul_zero]

end Raised

end SkewRibbonRecognition.Comparison
