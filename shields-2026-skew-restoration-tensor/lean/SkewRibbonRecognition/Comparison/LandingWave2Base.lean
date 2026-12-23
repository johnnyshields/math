-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingWave2Base.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingWave2Base.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingWave2Base.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingWave2Cross
import SkewRibbonRecognition.Comparison.LandingWaveBase

/-!
# The one-wave current of a base chart with returns, denominator input

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `app:first-responses`, `ph:gradient`,
equation `ph:ordinary-gradient`: "A genuine high wave at cutoff `a` shifts the complete native
variation by `u^{M-a}`.  Differentiation of the full baseline, including the inverse variation
against its old crossing, gives" the cutoff equation, here for a denominator wave.

`base_wave_den_orientation` is `base_keyed_den_one_wave` on a base chart whose numerator carries the
returned coefficients `R_ℓ`: the raised values of the base numerator at the fixed rows are the
returned coefficients read at the single fixed row they meet (`hret₀`), and the effective current
`hcur` on the wave chart `(P₀, G₀ + T₀ z^e)` is the full comparison with the wave.  The variation
of the current is the response term `[a ≤ k] F_{j-k+a,G_j}` of `base_keyed_den_one_wave` plus the
returned coefficients read against the coordinate variation `∂_j` of the row record `T = L_β`,
shifted by `u^{M-a}` (`der_rowRecordAt_shift_den`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix

section Wave

variable {L : Type*} [CommRing L] [Algebra ℚ L]

theorem mvSerDer_coeff_waveG (D : Derivation ℚ L L) (G₀ : L⟦X⟧) (e n : ℕ) :
    mvSerDer D (coeff n (waveG G₀ e)) = waveC (D (coeff n G₀)) := by
  rw [coeff_waveG, map_add]
  have h := mvSerDer_C (σ := Fin 2) D (coeff n G₀)
  change mvSerDer D (MvPowerSeries.C (coeff n G₀)) + _ = _
  rw [h]
  split_ifs <;> simp [mvSerDer_X, waveC]

end Wave

section Orientation

variable {L : Type*} [CommRing L] [Algebra ℚ L] {k' : ℕ} {m : Type*} [Fintype m]
  [DecidableEq m]

/-- **The one-wave current of a base chart with returns, denominator wave.**
`base_keyed_den_one_wave` with the raised values of the base numerator at the fixed rows the
returned coefficients `R_ℓ` (`hret₀`): the keyed array `A` against the variation of the
compression is `∑ A_{jk} ([a ≤ k] F_{j-k+a,G_j} + ∑_ℓ R_ℓ [∂_j T_{j_x - (ℓ+k-M-τ) - (M-a)}]) = 0`,
with `T = L_β` the row record and `∂_j` the coordinate variation of the denominator at `jp`. -/
theorem base_wave_den_orientation (P₀ G₀ Ginv₀ : L⟦X⟧) (hGinv₀ : Ginv₀ * G₀ = 1) (R : ℕ → L)
    (M r v s t : ℕ) (B₀ C₀ : Fin k' → ℕ) (hB : ∀ b, B₀ b < r) (hC : ∀ c, C₀ c < r) (hs : s ≤ v)
    (hvr : v < r) (ht : t < r) (hCt : ∀ c, C₀ c ≠ t) (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v)
    (hBinj : Function.Injective B₀) (jx ky : m → ℕ) (hjx : ∀ j, jx j ≤ M)
    (hky : ∀ k, ky k + 1 ≤ M) (Q : ℕ) (δ : ℤ) (hQ : (Q : ℤ) = M * r + δ) (a jp : ℕ)
    (haM : a ≤ M) (hj0 : 0 ≤ (jp : ℤ) - δ) (hjv : v < jp)
    (hjc : ∃ c, jp = C₀ c ∨ (jp = r + C₀ c ∧ C₀ c ≤ v))
    (hinj : Function.Injective (colVal (fun k => ky k * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2)))
    (hcoarse₀ : ∀ k₀ k, shiftCoeff G₀ (ky k₀ * r) (ky k * r + t) = if k = k₀ then 1 else 0)
    (hY₀ : ∀ k₀ n', coeff n' G₀ ≠ 0 → ∃ z, colVal (fun k => ky k * r + t)
        (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + n')
    (hnull₀ : ∀ k₀ (p : FixIdx M v B₀), ky k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff (p.1.1.val * r + B₀ p.1.2 - ky k₀ * r) P₀ = 0)
    (β τ : ℕ)
    (hret₀ : ∀ k₀ (p : FixIdx M v B₀), (if ky k₀ * r ≤ Q + (p.1.1.val * r + B₀ p.1.2) then
        coeff (Q + (p.1.1.val * r + B₀ p.1.2) - ky k₀ * r) P₀ else 0)
      = ∑ ℓ ∈ Finset.Icc 1 M, R ℓ *
          (if B₀ p.1.2 = β ∧ p.1.1.val + M + τ = ky k₀ + ℓ then 1 else 0))
    (hDu₀ : IsUnit (fixedBlock (alphabet (P₀ * Ginv₀)) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det)
    (hD₀ : IsUnit (actualFixed (P₀ * Ginv₀) M r v B₀ C₀).det) (A : m → m → L)
    (D : Derivation ℚ L L) (hP₀ : ∀ n, D (coeff n P₀) = 0)
    (hG₀ : ∀ n, D (coeff n G₀) = if n = jp then 1 else 0)
    (Ginv : (WaveRing L)⟦X⟧) (hGinv : Ginv * waveG G₀ ((M - a) * r + jp) = 1)
    (hcur : ∑ j, ∑ k, waveC (A j k) * actualCompress
      (waveLift P₀ * Ginv) M r v s t B₀ C₀ jx ky Q j k = 0) :
    ∑ j, ∑ k, A j k * ((if a ≤ ky k then
        coeffZ ((jx j : ℤ) + a - ky k) (ordinaryFG (alphabet (P₀ * Ginv₀)) r s δ
          (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) jp) else 0)
      + ∑ ℓ ∈ Finset.Icc 1 M, R ℓ *
        (if M + τ ≤ ℓ + ky k ∧ ℓ + ky k - (M + τ) ≤ jx j then
          (if M - a ≤ jx j - (ℓ + ky k - (M + τ)) then
            D (coeff (jx j - (ℓ + ky k - (M + τ)) - (M - a))
              (rowRecordAt (alphabet (P₀ * Ginv₀)) r s (fun b => (B₀ b : ℤ))
                (fun c => (C₀ c : ℤ)) (β : ℤ))) else 0) else 0)) = 0 := by
  classical
  set e := (M - a) * r + jp with he
  set G := waveG G₀ e
  set P := waveLift P₀
  have hsr : s < r := by omega
  have hmapGinv := map_waveEv_inv G₀ Ginv₀ hGinv₀ e Ginv hGinv
  have hmap : PowerSeries.map waveEv (P * Ginv) = P₀ * Ginv₀ := by
    rw [map_mul, map_waveEv_waveLift, hmapGinv]
  have hDu : IsUnit (fixedBlock (alphabet (P * Ginv)) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det := isUnit_fixedBlock_wave _ r _ _ (by rwa [hmap])
  have hD : IsUnit (actualFixed (P * Ginv) M r v B₀ C₀).det :=
    isUnit_actualFixed_wave _ M r v B₀ C₀ (by rwa [hmap])
  have hGH : G * (P * Ginv) = P := by rw [mul_left_comm, mul_comm G, hGinv, mul_one]
  obtain ⟨c₀, hc₀⟩ := hjc
  -- the wave never meets a coarse column of a shifted record
  have hcoarse : ∀ k₀ k, shiftCoeff G (ky k₀ * r) (ky k * r + t) = if k = k₀ then 1 else 0 := by
    intro k₀ k
    have h0 := hcoarse₀ k₀ k
    unfold shiftCoeff at h0 ⊢
    by_cases h1 : ky k₀ * r ≤ ky k * r + t
    · simp only [h1, ite_true] at h0 ⊢
      have hne : ky k * r + t - ky k₀ * r ≠ e := by
        intro hx
        have hkk : ky k₀ ≤ ky k := by
          by_contra hc
          have := Nat.mul_le_mul_right r (show ky k + 1 ≤ ky k₀ by omega)
          rw [add_mul, one_mul] at this
          omega
        have hmul : ky k₀ * r ≤ ky k * r := Nat.mul_le_mul_right r hkk
        have hmod : (ky k * r + t - ky k₀ * r) % r = t := by
          have : ky k * r + t - ky k₀ * r = (ky k - ky k₀) * r + t := by
            rw [Nat.sub_mul]; omega
          rw [this, Nat.mul_add_mod_of_lt ht]
        have hmod' : e % r = C₀ c₀ := by
          rcases hc₀ with hc | ⟨hc, _⟩
          · rw [he, hc, Nat.mul_add_mod_of_lt (hC c₀)]
          · rw [he, hc, ← add_assoc, show (M - a) * r + r = (M - a + 1) * r by ring,
              Nat.mul_add_mod_of_lt (hC c₀)]
        rw [hx, hmod'] at hmod
        exact hCt c₀ hmod
      rw [coeff_waveG, ite_eq_right_iff.mpr (fun h => absurd h hne), add_zero, h0]
      split_ifs <;> simp
    · have hk : k ≠ k₀ := by rintro rfl; omega
      simp [h1, hk]
  -- the support of the wave chart denominator below a fixed row lies on the source columns
  have hYsrc : ∀ k₀ (p : FixIdx M v B₀) n', ky k₀ * r + n' ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff n' G ≠ 0 → ∃ z, colVal (fun k => ky k * r + t)
        (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + n' := by
    intro k₀ p n' hle hn
    by_cases hne : n' = e
    · subst hne
      by_cases hk : a ≤ ky k₀
      · exfalso
        have h2 : M * r ≤ ky k₀ * r + (M - a) * r := by
          rw [← add_mul]; exact Nat.mul_le_mul_right _ (by omega)
        have hB := hB p.1.2
        rcases Nat.lt_or_ge p.1.1.val M with hq | hq
        · have h1 : p.1.1.val * r + r ≤ M * r := by
            have := Nat.mul_le_mul_right r (show p.1.1.val + 1 ≤ M by omega)
            rwa [add_mul, one_mul] at this
          omega
        · have hqM : p.1.1.val = M := by have := p.1.1.isLt; omega
          have hret := p.2
          simp only [Retained, hqM, lt_self_iff_false, false_or] at hret
          rw [hqM] at hle
          omega
      · rcases hc₀ with hc | ⟨hc, hcv⟩
        · refine ⟨.inr ⟨(⟨ky k₀ + (M - a), by omega⟩, c₀), Or.inl (by simp; omega)⟩, ?_⟩
          simp only [colVal, Sum.elim_inr]
          rw [he, hc]; ring
        · refine ⟨.inr ⟨(⟨ky k₀ + (M - a) + 1, by omega⟩, c₀), ?_⟩, ?_⟩
          · rcases Nat.lt_or_ge (ky k₀ + (M - a) + 1) M with h | h
            · exact Or.inl h
            · exact Or.inr ((hlo c₀).mpr hcv)
          · simp only [colVal, Sum.elim_inr]
            rw [he, hc]; ring
    · refine hY₀ k₀ n' fun h0 => hn ?_
      rw [coeff_waveG, h0, ite_eq_right_iff.mpr (fun h => absurd h hne)]; simp
  have hPd₀ : ∀ n, mvSerDer D (coeff n P) = 0 := fun n => by
    rw [mvSerDer_coeff_waveLift, hP₀, map_zero]
  have hGd₀ : ∀ n, mvSerDer D (coeff n G) = if n = jp then 1 else 0 := fun n => by
    rw [mvSerDer_coeff_waveG, hG₀]
    split_ifs <;> simp [waveC]
  have hwE : ∀ n, waveEv (coeff n (rowRecordAt (alphabet (P * Ginv)) r s
      (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) (β : ℤ))) = coeff n (rowRecordAt
        (alphabet (P₀ * Ginv₀)) r s (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) (β : ℤ)) := by
    intro n
    have h1 := rowRecordAt_map waveEv (alphabet (P * Ginv)) r s
      (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) hDu (β : ℤ)
    have h2 : (fun m => waveEv (alphabet (P * Ginv) m)) = alphabet (P₀ * Ginv₀) := by
      funext m'
      have := alphabet_map waveEv (P * Ginv) m'
      rw [hmap] at this
      exact this.symm
    rw [h2] at h1
    rw [h1, PowerSeries.coeff_map]
  have hcross : ∀ j k, waveEv (waveDer 0 (actualCompress (P * Ginv) M r v s t B₀ C₀
      jx ky Q j k)) = -((if a ≤ ky k then
        coeffZ ((jx j : ℤ) + a - ky k) (ordinaryFG (alphabet (P₀ * Ginv₀)) r s δ
          (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) jp) else 0)
      + ∑ ℓ ∈ Finset.Icc 1 M, R ℓ *
        (if M + τ ≤ ℓ + ky k ∧ ℓ + ky k - (M + τ) ≤ jx j then
          (if M - a ≤ jx j - (ℓ + ky k - (M + τ)) then
            D (coeff (jx j - (ℓ + ky k - (M + τ)) - (M - a))
              (rowRecordAt (alphabet (P₀ * Ginv₀)) r s (fun b => (B₀ b : ℤ))
                (fun c => (C₀ c : ℤ)) (β : ℤ))) else 0) else 0)) := by
    intro j k
    rw [actual_den_crossing_returned waveEv (waveDer 0) P G Ginv (fun ℓ => waveC (R ℓ)) M r v s t
      B₀ C₀ hB hC hs hvr ht hlo hBinj jx ky hjx hky Q δ hQ a jp haM hj0 hjv ⟨c₀, hc₀⟩
      (fun n => waveDer_coeff_waveLift 0 P₀ n) (fun n => waveDer_coeff_waveG G₀ e n) hGinv hinj k
      (hcoarse k) (hYsrc k) (fun p hp => by rw [hGH, coeff_waveLift, hnull₀ k p hp, map_zero])
      (fun n' hn => hY₀ k n' (by rwa [map_waveEv_waveG] at hn)) β τ
      (fun p => by
        rw [coeff_waveLift]
        simp only [waveEv_C]
        have := hret₀ k p
        simpa using this)
      hDu hD j, neg_add, sub_eq_add_neg]
    congr 1
    · congr 1
      split_ifs
      · rw [map_coeffZ_ordinaryFG waveEv _ r s δ _ _ hDu, hmap]
      · rfl
    · congr 1
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [waveEv_C]
      congr 1
      by_cases hc : M + τ ≤ ℓ + ky k ∧ ℓ + ky k - (M + τ) ≤ jx j
      · simp only [ite_eq_left hc]
        rw [der_rowRecordAt_shift_den (waveDer 0) (mvSerDer D) P G Ginv r (M - a) jp
          (fun n => waveDer_coeff_waveLift 0 P₀ n) (fun n => waveDer_coeff_waveG G₀ e n) hPd₀ hGd₀
          hGinv s B₀ C₀ hB hsr hBinj hDu (β : ℤ)]
        by_cases hMa : M - a ≤ jx j - (ℓ + ky k - (M + τ))
        · rw [ite_eq_left hMa, ite_eq_left hMa, waveEv_mvSerDer, hwE]
        · rw [ite_eq_right hMa, ite_eq_right hMa, map_zero]
      · simp only [ite_eq_right hc, map_zero]
  have h := one_wave_current waveEv (waveDer 0) Finset.univ Finset.univ (fun j k => waveC (A j k))
    (fun j k => actualCompress (P * Ginv) M r v s t B₀ C₀ jx ky Q j k) hcur
    (fun j k => waveDer_C 0 _)
  simp only [hcross, waveEv_C, mul_neg, Finset.sum_neg_distrib, neg_eq_zero] at h
  exact h

end Orientation

end SkewRibbonRecognition.Comparison
