-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/DenWaves.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/DenWaves.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/DenWaves.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.BaseWaves
import SkewRibbonRecognition.Comparison.DenominatorCrossing

/-!
# The keyed one-wave current of a denominator pulse

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, proof of `ph:finite-block`, `ph:one`): "A denominator pulse
lies beyond the source exactly for `k ≥ a` and gives the complete omitted-column residual ...
Taking one or two actual waves ... gives `C_{a,D} F_{D+a,i} = 0`."

A base chart `(P₀, G₀)` over the fine field `L` carries one high denominator wave as the formal
variable `T₀` of the wave ring `L⟦T₀, T₁⟧`: the wave chart is `P = P₀`, `G = G₀ + T₀ z^e`
(`waveG`), with `e = (M - a) r + j` at an available outside column `j`.

* `map_coeffZ_ordinaryFG`: a ring map carries the denominator responses `F_{G_j} = Θ_{j - δ}`.
* `actual_keyed_den_one_wave`: `one_wave_current` with `actual_den_crossing`, the base-point keyed
  one-wave current of a denominator pulse on the actual ordinary source.
* `base_keyed_den_one_wave`: the same on the wave chart `(P₀, G₀ + T₀ z^e)`, every premise read off
  the base chart, and the conclusion the keyed one-wave current of the base denominator responses
  `F_{n, G_j} = [u^n] Θ_{j - δ}` in `L`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix

section Map

variable {K K' : Type*} [CommRing K] [CommRing K'] (φ : K →+* K') {k : ℕ}

theorem thetaSeries_map (h : ℤ → K) (r : ℕ) (s : ℤ) (B₀ C₀ : Fin k → ℤ)
    (hD : IsUnit (fixedBlock h r B₀ C₀).det) (d : ℤ) :
    thetaSeries (fun m => φ (h m)) r s B₀ C₀ d = PowerSeries.map φ (thetaSeries h r s B₀ C₀ d) := by
  unfold thetaSeries
  simp only [map_sub, map_sum, map_mul, respSeries_map, leftRecord_map φ h r s B₀ C₀ hD]

/-- **A ring map carries the denominator responses of a chart to those of the image chart.** -/
theorem map_coeffZ_ordinaryFG (H : K⟦X⟧) (r : ℕ) (s δ : ℤ) (B₀ C₀ : Fin k → ℤ)
    (hD : IsUnit (fixedBlock (alphabet H) r B₀ C₀).det) (j n : ℤ) :
    φ (coeffZ n (ordinaryFG (alphabet H) r s δ B₀ C₀ j))
      = coeffZ n (ordinaryFG (alphabet (PowerSeries.map φ H)) r s δ B₀ C₀ j) := by
  have e : alphabet (PowerSeries.map φ H) = fun m => φ (alphabet H m) :=
    funext (alphabet_map φ H)
  rw [e]
  simp only [ordinaryFG]
  rw [thetaSeries_map φ _ r s B₀ C₀ hD, coeffZ_map]

end Map

variable {Kc K : Type*} [CommRing Kc] [Algebra ℚ Kc] [CommRing K] {k' : ℕ}
  {m : Type*} [Fintype m] [DecidableEq m]

/-- **The keyed one-wave current of a denominator pulse on the actual ordinary source.** -/
theorem actual_keyed_den_one_wave (ev : Kc →+* K) (d : Derivation ℚ Kc Kc) (P G Ginv : Kc⟦X⟧)
    (M r v s t : ℕ) (B₀ C₀ : Fin k' → ℕ) (hB : ∀ b, B₀ b < r) (hC : ∀ c, C₀ c < r) (hs : s ≤ v)
    (hvr : v < r) (ht : t < r) (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (jx ky : m → ℕ)
    (hjx : ∀ j, jx j ≤ M) (hky : ∀ k, ky k + 1 ≤ M) (Q : ℕ) (δ : ℤ) (hQ : (Q : ℤ) = M * r + δ)
    (a jp : ℕ) (haM : a ≤ M) (hj0 : 0 ≤ (jp : ℤ) - δ) (hjv : v < jp)
    (hjc : ∃ c, jp = C₀ c ∨ (jp = r + C₀ c ∧ C₀ c ≤ v))
    (hP : ∀ n, d (coeff n P) = 0)
    (hG : ∀ n, d (coeff n G) = if n = (M - a) * r + jp then 1 else 0) (hGinv : Ginv * G = 1)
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
        ev (coeffZ ((jx j : ℤ) + a - ky k) (ordinaryFG (alphabet (P * Ginv)) r s δ
          (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) jp)) else 0) = 0 := by
  have h := one_wave_current ev d Finset.univ Finset.univ A
    (actualCompress (P * Ginv) M r v s t B₀ C₀ jx ky Q) hcur hA
  have hcross : ∀ j k, ev (d (actualCompress (P * Ginv) M r v s t B₀ C₀ jx ky Q j k))
      = -(if a ≤ ky k then ev (coeffZ ((jx j : ℤ) + a - ky k) (ordinaryFG (alphabet (P * Ginv))
          r s δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) jp)) else 0) := fun j k =>
    actual_den_crossing ev d P G Ginv M r v s t B₀ C₀ hB hC hs hvr ht hlo jx ky hjx hky Q δ hQ a
      jp haM hj0 hjv hjc hP hG hGinv hinj k (hcoarse k) (hYsrc k) (hnull k) (hY k) (hneutral k)
      hDu hD j
  simp only [hcross, mul_neg, Finset.sum_neg_distrib, neg_eq_zero] at h
  exact h

/-! ### The denominator wave chart -/

section Waves

variable {L : Type*} [CommRing L] [Algebra ℚ L]

/-- The wave chart denominator `G₀ + T₀ z^e`. -/
noncomputable def waveG (G₀ : L⟦X⟧) (e : ℕ) : (WaveRing L)⟦X⟧ :=
  waveLift G₀ + PowerSeries.monomial e (MvPowerSeries.X 0)

theorem coeff_waveG (G₀ : L⟦X⟧) (e n : ℕ) :
    coeff n (waveG G₀ e) = waveC (coeff n G₀) + (if n = e then MvPowerSeries.X 0 else 0) := by
  unfold waveG
  rw [map_add, coeff_waveLift, PowerSeries.coeff_monomial]

theorem map_waveEv_waveG (G₀ : L⟦X⟧) (e : ℕ) : PowerSeries.map waveEv (waveG G₀ e) = G₀ := by
  ext n
  rw [PowerSeries.coeff_map, coeff_waveG, map_add, waveEv_C]
  split_ifs <;> simp [waveEv_X]

theorem waveDer_coeff_waveG (G₀ : L⟦X⟧) (e n : ℕ) :
    waveDer 0 (coeff n (waveG G₀ e)) = if n = e then 1 else 0 := by
  rw [coeff_waveG]
  split_ifs <;> simp [waveDer_C, waveDer_X]

/-- The wave chart denominator is invertible when the base denominator is. -/
theorem exists_waveG_inv (G₀ Ginv₀ : L⟦X⟧) (hGinv₀ : Ginv₀ * G₀ = 1) (e : ℕ) :
    ∃ Ginv : (WaveRing L)⟦X⟧, Ginv * waveG G₀ e = 1 := by
  have hu : IsUnit (waveG G₀ e) := by
    refine isUnit_of_isUnit_map_waveEv ?_
    rw [map_waveEv_waveG]
    exact ⟨⟨G₀, Ginv₀, by rw [mul_comm]; exact hGinv₀, hGinv₀⟩, rfl⟩
  obtain ⟨u, hu⟩ := hu
  exact ⟨↑u⁻¹, by rw [← hu, Units.inv_mul]⟩

/-- The base value of any inverse of the wave chart denominator is the base inverse. -/
theorem map_waveEv_inv (G₀ Ginv₀ : L⟦X⟧) (hGinv₀ : Ginv₀ * G₀ = 1) (e : ℕ)
    (Ginv : (WaveRing L)⟦X⟧) (hGinv : Ginv * waveG G₀ e = 1) :
    PowerSeries.map waveEv Ginv = Ginv₀ := by
  have h := congrArg (PowerSeries.map waveEv) hGinv
  rw [map_mul, map_waveEv_waveG, map_one] at h
  calc PowerSeries.map waveEv Ginv = PowerSeries.map waveEv Ginv * (G₀ * Ginv₀) := by
        rw [mul_comm G₀, hGinv₀, mul_one]
    _ = Ginv₀ := by rw [← mul_assoc, h, one_mul]

end Waves

section Base

variable {L : Type*} [CommRing L] [Algebra ℚ L] {k' : ℕ} {m : Type*} [Fintype m]
  [DecidableEq m]

/-- **The keyed one-wave current of the base denominator responses.**  `actual_keyed_den_one_wave`
on the wave chart `(P₀, G₀ + T₀ z^e)`, `e = (M - a) r + j`, over `L⟦T₀, T₁⟧`, with `Ginv` any
inverse of the wave denominator (`exists_waveG_inv`) and every premise read off the base chart
`(P₀, G₀)` over `L`: the keyed array `A` in `L` against the base responses
`F_{n, G_j} = [u^n] Θ_{j - δ}` of `P₀ G₀⁻¹`.  The phase of `j` is a native column, which is not
the coarse column phase `t`. -/
theorem base_keyed_den_one_wave (P₀ G₀ Ginv₀ : L⟦X⟧) (hGinv₀ : Ginv₀ * G₀ = 1)
    (M r v s t : ℕ) (B₀ C₀ : Fin k' → ℕ) (hB : ∀ b, B₀ b < r) (hC : ∀ c, C₀ c < r) (hs : s ≤ v)
    (hvr : v < r) (ht : t < r) (hCt : ∀ c, C₀ c ≠ t) (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v)
    (jx ky : m → ℕ) (hjx : ∀ j, jx j ≤ M) (hky : ∀ k, ky k + 1 ≤ M) (Q : ℕ) (δ : ℤ)
    (hQ : (Q : ℤ) = M * r + δ) (a jp : ℕ) (haM : a ≤ M) (hj0 : 0 ≤ (jp : ℤ) - δ) (hjv : v < jp)
    (hjc : ∃ c, jp = C₀ c ∨ (jp = r + C₀ c ∧ C₀ c ≤ v))
    (hinj : Function.Injective (colVal (fun k => ky k * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2)))
    (hcoarse₀ : ∀ k₀ k, shiftCoeff G₀ (ky k₀ * r) (ky k * r + t) = if k = k₀ then 1 else 0)
    (hY₀ : ∀ k₀ n', coeff n' G₀ ≠ 0 → ∃ z, colVal (fun k => ky k * r + t)
        (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + n')
    (hnull₀ : ∀ k₀ (p : FixIdx M v B₀), ky k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff (p.1.1.val * r + B₀ p.1.2 - ky k₀ * r) P₀ = 0)
    (hneutral₀ : ∀ k₀ (p : FixIdx M v B₀), ky k₀ * r ≤ Q + (p.1.1.val * r + B₀ p.1.2) →
      coeff (Q + (p.1.1.val * r + B₀ p.1.2) - ky k₀ * r) P₀ = 0)
    (hDu₀ : IsUnit (fixedBlock (alphabet (P₀ * Ginv₀)) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det)
    (hD₀ : IsUnit (actualFixed (P₀ * Ginv₀) M r v B₀ C₀).det) (A : m → m → L)
    (Ginv : (WaveRing L)⟦X⟧) (hGinv : Ginv * waveG G₀ ((M - a) * r + jp) = 1)
    (hcur : ∑ j, ∑ k, waveC (A j k) * actualCompress
      (waveLift P₀ * Ginv) M r v s t B₀ C₀ jx ky Q j k = 0) :
    ∑ j, ∑ k, A j k * (if a ≤ ky k then
        coeffZ ((jx j : ℤ) + a - ky k) (ordinaryFG (alphabet (P₀ * Ginv₀)) r s δ
          (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) jp) else 0) = 0 := by
  classical
  set e := (M - a) * r + jp with he
  set G := waveG G₀ e
  set P := waveLift P₀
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
  have h := actual_keyed_den_one_wave waveEv (waveDer 0) P G Ginv M r v s t B₀ C₀ hB hC hs hvr
    ht hlo jx ky hjx hky Q δ hQ a jp haM hj0 hjv ⟨c₀, hc₀⟩
    (fun n => waveDer_coeff_waveLift 0 P₀ n) (fun n => waveDer_coeff_waveG G₀ e n) hGinv hinj
    hcoarse hYsrc
    (fun k₀ p hp => by rw [hGH, coeff_waveLift, hnull₀ k₀ p hp, map_zero])
    (fun k₀ n' hn => hY₀ k₀ n' (by rwa [map_waveEv_waveG] at hn))
    (fun k₀ p hp => by rw [coeff_waveLift, waveEv_C, hneutral₀ k₀ p hp])
    hDu hD (fun j k => waveC (A j k)) hcur (fun j k => waveDer_C 0 _)
  simp only [waveEv_C] at h
  convert h using 4 with j _ k _
  split_ifs
  · rw [map_coeffZ_ordinaryFG waveEv _ r s δ _ _ hDu, hmap]
  · rfl

end Base

end SkewRibbonRecognition.Comparison
