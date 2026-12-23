-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/KindWaves.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/KindWaves.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/KindWaves.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.TwoKindCrossing

/-!
# The keyed two-wave current of the base responses, for any two pulse kinds

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, proof of `ph:finite-block`, `ph:two`): "Taking one or two
actual waves ... gives `C_{a,D} ∂_j F_{n,i} + C_{b,D} ∂_i F_{n,j} = 0`", for every pair of outside
inputs, numerator or denominator.

A base chart `(P₀, G₀)` over the fine field `L` carries two high waves as the formal variables
`T₀`, `T₁` of the wave ring `L⟦T₀, T₁⟧`.  A wave of kind `κ` enters the numerator when `κ` holds and
the denominator otherwise (`wavePK`, `waveGK`).

* `base_keyed_two_wave_kind`: `actual_keyed_two_wave_kind` on the wave chart, with every premise
  read off the base chart, and the conclusion the keyed two-wave current of the base responses
  `F_{n,i} = [u^n] F_i` in `L`, `F_{P_i} = Λ_{i - δ}`, `F_{G_j} = Θ_{j - δ}`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix

section Waves

variable {L : Type*} [CommRing L] [Algebra ℚ L]

/-- The wave monomial `T_j z^e` when `b` holds, and `0` otherwise. -/
noncomputable def waveMono (b : Bool) (e : ℕ) (j : Fin 2) : (WaveRing L)⟦X⟧ :=
  if b then PowerSeries.monomial e (MvPowerSeries.X j) else 0

/-- The wave chart numerator: `P₀` plus each wave of numerator kind. -/
noncomputable def wavePK (P₀ : L⟦X⟧) (κ κ' : Bool) (e e' : ℕ) : (WaveRing L)⟦X⟧ :=
  waveLift P₀ + waveMono κ e 0 + waveMono κ' e' 1

/-- The wave chart denominator: `G₀` plus each wave of denominator kind. -/
noncomputable def waveGK (G₀ : L⟦X⟧) (κ κ' : Bool) (e e' : ℕ) : (WaveRing L)⟦X⟧ :=
  waveLift G₀ + waveMono (!κ) e 0 + waveMono (!κ') e' 1

theorem coeff_waveMono (b : Bool) (e : ℕ) (j : Fin 2) (n : ℕ) :
    coeff n (waveMono (L := L) b e j)
      = if n = e then (if b then MvPowerSeries.X j else 0) else 0 := by
  unfold waveMono
  cases b <;> simp [PowerSeries.coeff_monomial]

theorem waveEv_coeff_waveMono (b : Bool) (e : ℕ) (j : Fin 2) (n : ℕ) :
    waveEv (coeff n (waveMono (L := L) b e j)) = 0 := by
  rw [coeff_waveMono]; split_ifs <;> simp [waveEv_X]

theorem waveDer_coeff_waveMono (b : Bool) (e : ℕ) (j j' : Fin 2) (n : ℕ) :
    waveDer j' (coeff n (waveMono (L := L) b e j))
      = if n = e then (if b then (if j = j' then 1 else 0) else 0) else 0 := by
  rw [coeff_waveMono]; split_ifs <;> simp_all [waveDer_X]

theorem mvSerDer_coeff_waveMono (D : Derivation ℚ L L) (b : Bool) (e : ℕ) (j : Fin 2) (n : ℕ) :
    mvSerDer D (coeff n (waveMono (L := L) b e j)) = 0 := by
  rw [coeff_waveMono]; split_ifs <;> simp [mvSerDer_X]

theorem map_waveEv_waveMono (b : Bool) (e : ℕ) (j : Fin 2) :
    PowerSeries.map waveEv (waveMono (L := L) b e j) = 0 := by
  ext n; rw [PowerSeries.coeff_map, waveEv_coeff_waveMono]; simp

theorem map_waveEv_wavePK (P₀ : L⟦X⟧) (κ κ' : Bool) (e e' : ℕ) :
    PowerSeries.map waveEv (wavePK P₀ κ κ' e e') = P₀ := by
  unfold wavePK; rw [map_add, map_add, map_waveEv_waveLift, map_waveEv_waveMono,
    map_waveEv_waveMono, add_zero, add_zero]

theorem map_waveEv_waveGK (G₀ : L⟦X⟧) (κ κ' : Bool) (e e' : ℕ) :
    PowerSeries.map waveEv (waveGK G₀ κ κ' e e') = G₀ := by
  unfold waveGK; rw [map_add, map_add, map_waveEv_waveLift, map_waveEv_waveMono,
    map_waveEv_waveMono, add_zero, add_zero]

theorem exists_waveGK_inv (G₀ Ginv₀ : L⟦X⟧) (hGinv₀ : Ginv₀ * G₀ = 1) (κ κ' : Bool) (e e' : ℕ) :
    ∃ Ginv : (WaveRing L)⟦X⟧, Ginv * waveGK G₀ κ κ' e e' = 1 := by
  have hu : IsUnit (waveGK G₀ κ κ' e e') := by
    refine isUnit_of_isUnit_map_waveEv ?_
    rw [map_waveEv_waveGK]
    exact ⟨⟨G₀, Ginv₀, by rw [mul_comm]; exact hGinv₀, hGinv₀⟩, rfl⟩
  obtain ⟨u, hu⟩ := hu
  exact ⟨↑u⁻¹, by rw [← hu, Units.inv_mul]⟩

theorem map_waveEv_GKinv (G₀ Ginv₀ : L⟦X⟧) (hGinv₀ : Ginv₀ * G₀ = 1) (κ κ' : Bool) (e e' : ℕ)
    (Ginv : (WaveRing L)⟦X⟧) (hGinv : Ginv * waveGK G₀ κ κ' e e' = 1) :
    PowerSeries.map waveEv Ginv = Ginv₀ := by
  have h := congrArg (PowerSeries.map waveEv) hGinv
  rw [map_mul, map_waveEv_waveGK, map_one] at h
  calc PowerSeries.map waveEv Ginv = PowerSeries.map waveEv Ginv * (G₀ * Ginv₀) := by
        rw [mul_comm G₀, hGinv₀, mul_one]
    _ = Ginv₀ := by rw [← mul_assoc, h, one_mul]

end Waves

section Map

variable {K K' : Type*} [CommRing K] [CommRing K'] (φ : K →+* K') {k : ℕ}

/-- **A ring map intertwining two derivations carries the varied responses of either kind.** -/
theorem map_coeffZ_serDer_kindF [Algebra ℚ K] [Algebra ℚ K'] (d : Derivation ℚ K K)
    (d' : Derivation ℚ K' K') (hφ : ∀ x, φ (d x) = d' (φ x)) (κ : Bool) (H : K⟦X⟧) (r : ℕ)
    (s δ : ℤ) (B₀ C₀ : Fin k → ℤ) (hD : IsUnit (fixedBlock (alphabet H) r B₀ C₀).det) (i n : ℤ) :
    φ (coeffZ n (serDer d (kindF κ (alphabet H) r s δ B₀ C₀ i)))
      = d' (coeffZ n (kindF κ (alphabet (PowerSeries.map φ H)) r s δ B₀ C₀ i)) := by
  cases κ
  · have e : alphabet (PowerSeries.map φ H) = fun m => φ (alphabet H m) :=
      funext (alphabet_map φ H)
    rw [← coeffZ_map, map_serDer φ d d' hφ, e]
    simp only [kindF, Bool.false_eq_true, ite_false, ordinaryFG]
    rw [thetaSeries_map φ _ r s B₀ C₀ hD]
    unfold coeffZ
    split_ifs <;> simp
  · simpa [kindF] using map_coeffZ_serDer_ordinaryFP φ d d' hφ H r s δ B₀ C₀ hD i n

end Map

section Base

variable {L : Type*} [CommRing L] [Algebra ℚ L] {k' : ℕ} {m : Type*} [Fintype m]
  [DecidableEq m]

/-- The premises of the keyed wave currents on the wave chart, read off the base chart. -/
theorem kind_wave_premises (κ κ' : Bool)
    (P₀ G₀ Ginv₀ : L⟦X⟧) (hGinv₀ : Ginv₀ * G₀ = 1)
    (M r v t : ℕ) (B₀ C₀ : Fin k' → ℕ) (hB : ∀ b, B₀ b < r) (hC : ∀ c, C₀ c < r)
    (ht : t < r) (hCt : ∀ c, C₀ c ≠ t) (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (ky : m → ℕ)
    (hky : ∀ k, ky k + 1 ≤ M) (Q : ℕ) (δ : ℤ) (a i a' i' : ℕ) (haM : a ≤ M) (haM' : a' ≤ M)
    (hin : KindInput κ M r v B₀ C₀ δ i) (hin' : KindInput κ' M r v B₀ C₀ δ i')
    (hcoarse₀ : ∀ k₀ k, shiftCoeff G₀ (ky k₀ * r) (ky k * r + t) = if k = k₀ then 1 else 0)
    (hY₀ : ∀ k₀ n', coeff n' G₀ ≠ 0 → ∃ z, colVal (fun k => ky k * r + t)
        (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + n')
    (hnull₀ : ∀ k₀ (p : FixIdx M v B₀), ky k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff (p.1.1.val * r + B₀ p.1.2 - ky k₀ * r) P₀ = 0)
    (hoff : ∀ k₀ (p : FixIdx M v B₀), ky k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      (κ = true → p.1.1.val * r + B₀ p.1.2 - ky k₀ * r ≠ (M - a) * r + i) ∧
        (κ' = true → p.1.1.val * r + B₀ p.1.2 - ky k₀ * r ≠ (M - a') * r + i'))
    (hneutral₀ : ∀ k₀ (p : FixIdx M v B₀), ky k₀ * r ≤ Q + (p.1.1.val * r + B₀ p.1.2) →
      coeff (Q + (p.1.1.val * r + B₀ p.1.2) - ky k₀ * r) P₀ = 0)
    (hDu₀ : IsUnit (fixedBlock (alphabet (P₀ * Ginv₀)) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det)
    (hD₀ : IsUnit (actualFixed (P₀ * Ginv₀) M r v B₀ C₀).det)
    (Ginv : (WaveRing L)⟦X⟧)
    (hGinv : Ginv * waveGK G₀ κ κ' ((M - a) * r + i) ((M - a') * r + i') = 1) :
    PowerSeries.map waveEv (wavePK P₀ κ κ' ((M - a) * r + i) ((M - a') * r + i') * Ginv)
        = P₀ * Ginv₀ ∧
    IsUnit (fixedBlock (alphabet (wavePK P₀ κ κ' ((M - a) * r + i) ((M - a') * r + i') * Ginv))
      r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))).det ∧
    IsUnit (actualFixed (wavePK P₀ κ κ' ((M - a) * r + i) ((M - a') * r + i') * Ginv)
      M r v B₀ C₀).det ∧
    (∀ k₀ k, shiftCoeff (waveGK G₀ κ κ' ((M - a) * r + i) ((M - a') * r + i')) (ky k₀ * r)
      (ky k * r + t) = if k = k₀ then 1 else 0) ∧
    (∀ k₀ (p : FixIdx M v B₀) n', ky k₀ * r + n' ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff n' (waveGK G₀ κ κ' ((M - a) * r + i) ((M - a') * r + i')) ≠ 0 →
      ∃ z, colVal (fun k => ky k * r + t)
        (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + n') ∧
    (∀ k₀ (p : FixIdx M v B₀), ky k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff (p.1.1.val * r + B₀ p.1.2 - ky k₀ * r)
        (waveGK G₀ κ κ' ((M - a) * r + i) ((M - a') * r + i') *
          (wavePK P₀ κ κ' ((M - a) * r + i) ((M - a') * r + i') * Ginv)) = 0) ∧
    (∀ k₀ n', coeff n' (PowerSeries.map waveEv
        (waveGK G₀ κ κ' ((M - a) * r + i) ((M - a') * r + i'))) ≠ 0 →
      ∃ z, colVal (fun k => ky k * r + t)
        (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + n') ∧
    (∀ k₀ (p : FixIdx M v B₀), ky k₀ * r ≤ Q + (p.1.1.val * r + B₀ p.1.2) →
      waveEv (coeff (Q + (p.1.1.val * r + B₀ p.1.2) - ky k₀ * r)
        (wavePK P₀ κ κ' ((M - a) * r + i) ((M - a') * r + i'))) = 0) := by
  classical
  set e := (M - a) * r + i with he
  set e' := (M - a') * r + i' with he'
  set P := wavePK P₀ κ κ' e e'
  set G := waveGK G₀ κ κ' e e'
  have hmapGinv := map_waveEv_GKinv G₀ Ginv₀ hGinv₀ κ κ' e e' Ginv hGinv
  have hmap : PowerSeries.map waveEv (P * Ginv) = P₀ * Ginv₀ := by
    rw [map_mul, map_waveEv_wavePK, hmapGinv]
  have hDu : IsUnit (fixedBlock (alphabet (P * Ginv)) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det := isUnit_fixedBlock_wave _ r _ _ (by rwa [hmap])
  have hD : IsUnit (actualFixed (P * Ginv) M r v B₀ C₀).det :=
    isUnit_actualFixed_wave _ M r v B₀ C₀ (by rwa [hmap])
  have hGH : G * (P * Ginv) = P := by rw [mul_left_comm, mul_comm G, hGinv, mul_one]
  have hcoeffP : ∀ n, coeff n P = waveC (coeff n P₀) + coeff n (waveMono (L := L) κ e 0)
      + coeff n (waveMono (L := L) κ' e' 1) := fun n => by
    simp only [P, wavePK, map_add, coeff_waveLift]
  have hcoeffG : ∀ n, coeff n G = waveC (coeff n G₀) + coeff n (waveMono (L := L) (!κ) e 0)
      + coeff n (waveMono (L := L) (!κ') e' 1) := fun n => by
    simp only [G, waveGK, map_add, coeff_waveLift]
  -- the phase of a denominator input
  have hphase : ∀ (b : Bool) (a'' i'' : ℕ), KindInput b M r v B₀ C₀ δ i'' → b = false →
      a'' ≤ M → ((M - a'') * r + i'') % r ≠ t := by
    intro b a'' i'' hin hb _
    subst hb
    obtain ⟨_, _, c, hc⟩ := hin
    rcases hc with hc | ⟨hc, _⟩
    · rw [hc, Nat.mul_add_mod_of_lt (hC c)]; exact hCt c
    · rw [hc, ← add_assoc, show (M - a'') * r + r = (M - a'' + 1) * r by ring,
        Nat.mul_add_mod_of_lt (hC c)]; exact hCt c
  have hmodk : ∀ k₀ k, ky k₀ * r ≤ ky k * r + t → (ky k * r + t - ky k₀ * r) % r = t := by
    intro k₀ k h1
    have hkk : ky k₀ ≤ ky k := by
      by_contra hc
      have := Nat.mul_le_mul_right r (show ky k + 1 ≤ ky k₀ by omega)
      rw [add_mul, one_mul] at this
      omega
    have : ky k * r + t - ky k₀ * r = (ky k - ky k₀) * r + t := by
      rw [Nat.sub_mul]; have := Nat.mul_le_mul_right r hkk; omega
    rw [this, Nat.mul_add_mod_of_lt ht]
  have hmono0 : ∀ (b b' : Bool) (a'' i'' : ℕ) (j : Fin 2), KindInput b' M r v B₀ C₀ δ i'' →
      (b = true → b' = false) → a'' ≤ M → ∀ k₀ k, ky k₀ * r ≤ ky k * r + t →
      coeff (ky k * r + t - ky k₀ * r) (waveMono (L := L) b ((M - a'') * r + i'') j) = 0 := by
    intro b b' a'' i'' j hin hbb ha'' k₀ k h1
    rw [coeff_waveMono]
    by_cases hb : b = true
    · rw [ite_eq_right_iff.mpr (fun hx => absurd (by rw [← hx, hmodk k₀ k h1])
        (hphase b' a'' i'' hin (hbb hb) ha''))]
    · simp [Bool.eq_false_iff.mpr hb]
  have hcoarse : ∀ k₀ k, shiftCoeff G (ky k₀ * r) (ky k * r + t) = if k = k₀ then 1 else 0 := by
    intro k₀ k
    have h0 := hcoarse₀ k₀ k
    unfold shiftCoeff at h0 ⊢
    by_cases h1 : ky k₀ * r + 0 ≤ ky k * r + t
    · simp only [add_zero] at h1
      simp only [h1, ite_true] at h0 ⊢
      rw [hcoeffG, h0, hmono0 (!κ) κ a i 0 hin (by cases κ <;> simp) haM k₀ k h1,
        hmono0 (!κ') κ' a' i' 1 hin' (by cases κ' <;> simp) haM' k₀ k h1]
      split_ifs <;> simp
    · have hk : k ≠ k₀ := by rintro rfl; omega
      simp only [add_zero] at h1
      simp [h1, hk]
  -- the denominator support below a fixed row
  have hbeyond : ∀ (a'' i'' : ℕ) (b : Bool), KindInput b M r v B₀ C₀ δ i'' → b = false →
      a'' ≤ M → ∀ k₀ (p : FixIdx M v B₀), ky k₀ * r + ((M - a'') * r + i'') ≤
        p.1.1.val * r + B₀ p.1.2 → ∃ z, colVal (fun k => ky k * r + t)
          (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z
            = ky k₀ * r + ((M - a'') * r + i'') := by
    intro a'' i'' b hin hb ha'' k₀ p hle
    subst hb
    obtain ⟨_, hjv, hjc⟩ := hin
    by_cases hk : a'' ≤ ky k₀
    · exfalso
      have h2 : M * r ≤ ky k₀ * r + (M - a'') * r := by
        rw [← add_mul]; exact Nat.mul_le_mul_right _ (by omega)
      have hBp := hB p.1.2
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
    · exact mem_srcCols.mp (den_col_mem M r v t B₀ C₀ hlo ky k₀ a'' i'' ha'' hk hjc)
  have hYsrc : ∀ k₀ (p : FixIdx M v B₀) n', ky k₀ * r + n' ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff n' G ≠ 0 → ∃ z, colVal (fun k => ky k * r + t)
        (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + n' := by
    intro k₀ p n' hle hn
    rw [hcoeffG, coeff_waveMono, coeff_waveMono] at hn
    by_cases h1 : n' = e ∧ κ = false
    · obtain ⟨rfl, hk⟩ := h1
      exact hbeyond a i κ hin hk haM k₀ p hle
    by_cases h2 : n' = e' ∧ κ' = false
    · obtain ⟨rfl, hk⟩ := h2
      exact hbeyond a' i' κ' hin' hk haM' k₀ p hle
    refine hY₀ k₀ n' fun h0 => hn ?_
    rw [h0, map_zero, zero_add]
    have z1 : (if n' = e then (if (!κ) = true then (MvPowerSeries.X 0 : WaveRing L) else 0)
        else 0) = 0 := by
      split_ifs with h h' <;> first | rfl | (exfalso; exact h1 ⟨h, by simpa using h'⟩)
    have z2 : (if n' = e' then (if (!κ') = true then (MvPowerSeries.X 1 : WaveRing L) else 0)
        else 0) = 0 := by
      split_ifs with h h' <;> first | rfl | (exfalso; exact h2 ⟨h, by simpa using h'⟩)
    rw [z1, z2, add_zero]
  have hnull : ∀ k₀ (p : FixIdx M v B₀), ky k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff (p.1.1.val * r + B₀ p.1.2 - ky k₀ * r) (G * (P * Ginv)) = 0 := by
    intro k₀ p hp
    rw [hGH, hcoeffP, hnull₀ k₀ p hp, map_zero, zero_add, coeff_waveMono, coeff_waveMono]
    obtain ⟨o1, o2⟩ := hoff k₀ p hp
    have z1 : (if p.1.1.val * r + B₀ p.1.2 - ky k₀ * r = e then
        (if κ = true then (MvPowerSeries.X 0 : WaveRing L) else 0) else 0) = 0 := by
      split_ifs with h h' <;> first | rfl | exact absurd h (o1 h')
    have z2 : (if p.1.1.val * r + B₀ p.1.2 - ky k₀ * r = e' then
        (if κ' = true then (MvPowerSeries.X 1 : WaveRing L) else 0) else 0) = 0 := by
      split_ifs with h h' <;> first | rfl | exact absurd h (o2 h')
    rw [z1, z2, add_zero]
  have hY : ∀ k₀ n', coeff n' (PowerSeries.map waveEv G) ≠ 0 → ∃ z, colVal
      (fun k => ky k * r + t) (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z
        = ky k₀ * r + n' := fun k₀ n' hn => hY₀ k₀ n' (by rwa [map_waveEv_waveGK] at hn)
  have hneutral : ∀ k₀ (p : FixIdx M v B₀), ky k₀ * r ≤ Q + (p.1.1.val * r + B₀ p.1.2) →
      waveEv (coeff (Q + (p.1.1.val * r + B₀ p.1.2) - ky k₀ * r) P) = 0 := by
    intro k₀ p hp
    rw [← PowerSeries.coeff_map, map_waveEv_wavePK, hneutral₀ k₀ p hp]
  exact ⟨hmap, hDu, hD, hcoarse, hYsrc, hnull, hY, hneutral⟩

/-- **The keyed two-wave current of the base responses, for any two pulse kinds.**
`actual_keyed_two_wave_kind` on the wave chart `(wavePK, waveGK)` at `e = (M - a) r + i`,
`e' = (M - a') r + i'`, with `Ginv` any inverse of the wave denominator and the fine derivations
`D₀`, `D₀'` of `L` acting coefficientwise: they move the base chart at the inputs `i`, `i'`, in the
numerator or the denominator according to the kinds.  A denominator input has a native column
phase, which is not the coarse column phase `t`, and a numerator input of a wave is not met by a
shifted record at a fixed row (`hoff`). -/
theorem base_keyed_two_wave_kind [Finite m] (D₀ D₀' : Derivation ℚ L L) (κ κ' : Bool)
    (P₀ G₀ Ginv₀ : L⟦X⟧) (hGinv₀ : Ginv₀ * G₀ = 1)
    (M r v s t : ℕ) (B₀ C₀ : Fin k' → ℕ) (hB : ∀ b, B₀ b < r) (hC : ∀ c, C₀ c < r) (hs : s ≤ v)
    (hvr : v < r) (ht : t < r) (hCt : ∀ c, C₀ c ≠ t) (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v)
    (hBinj : Function.Injective B₀) (hsB : ∀ b, B₀ b ≠ s) (jx ky : m → ℕ)
    (hjx : ∀ j, jx j ≤ M) (hky : ∀ k, ky k + 1 ≤ M) (Q : ℕ) (δ : ℤ) (hQ : (Q : ℤ) = M * r + δ)
    (a i a' i' : ℕ) (ha : 1 ≤ a) (haM : a ≤ M) (ha' : 1 ≤ a') (haM' : a' ≤ M)
    (hin : KindInput κ M r v B₀ C₀ δ i) (hin' : KindInput κ' M r v B₀ C₀ δ i')
    (hP₀ : ∀ n, D₀ (coeff n P₀) = if n = i then (if κ then 1 else 0) else 0)
    (hG₀ : ∀ n, D₀ (coeff n G₀) = if n = i then (if κ then 0 else 1) else 0)
    (hP₀' : ∀ n, D₀' (coeff n P₀) = if n = i' then (if κ' then 1 else 0) else 0)
    (hG₀' : ∀ n, D₀' (coeff n G₀) = if n = i' then (if κ' then 0 else 1) else 0)
    (hinj : Function.Injective (colVal (fun k => ky k * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2)))
    (hcoarse₀ : ∀ k₀ k, shiftCoeff G₀ (ky k₀ * r) (ky k * r + t) = if k = k₀ then 1 else 0)
    (hY₀ : ∀ k₀ n', coeff n' G₀ ≠ 0 → ∃ z, colVal (fun k => ky k * r + t)
        (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + n')
    (hnull₀ : ∀ k₀ (p : FixIdx M v B₀), ky k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff (p.1.1.val * r + B₀ p.1.2 - ky k₀ * r) P₀ = 0)
    (hoff : ∀ k₀ (p : FixIdx M v B₀), ky k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      (κ = true → p.1.1.val * r + B₀ p.1.2 - ky k₀ * r ≠ (M - a) * r + i) ∧
        (κ' = true → p.1.1.val * r + B₀ p.1.2 - ky k₀ * r ≠ (M - a') * r + i'))
    (hneutral₀ : ∀ k₀ (p : FixIdx M v B₀), ky k₀ * r ≤ Q + (p.1.1.val * r + B₀ p.1.2) →
      coeff (Q + (p.1.1.val * r + B₀ p.1.2) - ky k₀ * r) P₀ = 0)
    (hDu₀ : IsUnit (fixedBlock (alphabet (P₀ * Ginv₀)) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det)
    (hD₀ : IsUnit (actualFixed (P₀ * Ginv₀) M r v B₀ C₀).det) (A : m → m → L)
    (Ginv : (WaveRing L)⟦X⟧)
    (hGinv : Ginv * waveGK G₀ κ κ' ((M - a) * r + i) ((M - a') * r + i') = 1)
    (hcur : ∑ j, ∑ k, waveC (A j k) * actualCompress
      (wavePK P₀ κ κ' ((M - a) * r + i) ((M - a') * r + i') * Ginv) M r v s t B₀ C₀ jx ky Q
        j k = 0) :
    ∑ j, ∑ k, A j k *
      ((if a ≤ ky k then
          D₀' (coeffZ ((jx j : ℤ) + a + a' - M - ky k) (kindF κ
            (alphabet (P₀ * Ginv₀)) r s δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) i))
        else 0)
      + (if a' ≤ ky k then
          D₀ (coeffZ ((jx j : ℤ) + a + a' - M - ky k) (kindF κ'
            (alphabet (P₀ * Ginv₀)) r s δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) i'))
        else 0)) = 0 := by
  classical
  set e := (M - a) * r + i with he
  set e' := (M - a') * r + i' with he'
  set P := wavePK P₀ κ κ' e e'
  set G := waveGK G₀ κ κ' e e'
  obtain ⟨hmap, hDu, hD, hcoarse, hYsrc, hnull, hY, hneutral⟩ := kind_wave_premises κ κ' P₀ G₀
    Ginv₀ hGinv₀ M r v t B₀ C₀ hB hC ht hCt hlo ky hky Q δ a i a' i' haM haM' hin hin' hcoarse₀ hY₀
    hnull₀ hoff hneutral₀ hDu₀ hD₀ Ginv hGinv
  -- the pulses
  have hwD : ∀ (j : Fin 2) (b b' : Bool) (Z : L⟦X⟧) n,
      waveDer j (coeff n (waveLift Z + waveMono (L := L) b e 0 + waveMono (L := L) b' e' 1))
        = (if n = e then (if b then (if (0 : Fin 2) = j then 1 else 0) else 0) else 0)
          + (if n = e' then (if b' then (if (1 : Fin 2) = j then 1 else 0) else 0) else 0) := by
    intro j b b' Z n
    rw [map_add, map_add, map_add, map_add, waveDer_coeff_waveLift, zero_add,
      waveDer_coeff_waveMono, waveDer_coeff_waveMono]
  have hsD : ∀ (D : Derivation ℚ L L) (b b' : Bool) (Z : L⟦X⟧) n,
      mvSerDer D (coeff n (waveLift Z + waveMono (L := L) b e 0 + waveMono (L := L) b' e' 1))
        = waveC (D (coeff n Z)) := by
    intro D b b' Z n
    rw [map_add, map_add, map_add, map_add, mvSerDer_coeff_waveLift, mvSerDer_coeff_waveMono,
      mvSerDer_coeff_waveMono, add_zero, add_zero]
  have hdP : ∀ n, waveDer 0 (coeff n P) = if n = e then (if κ then 1 else 0) else 0 := by
    intro n; simp only [P, G, wavePK, waveGK]; rw [hwD]; cases κ <;> cases κ' <;> simp
  have hdP' : ∀ n, waveDer 1 (coeff n P) = if n = e' then (if κ' then 1 else 0) else 0 := by
    intro n; simp only [P, G, wavePK, waveGK]; rw [hwD]; cases κ <;> cases κ' <;> simp
  have hdG : ∀ n, waveDer 0 (coeff n G) = if n = e then (if κ then 0 else 1) else 0 := by
    intro n; simp only [P, G, wavePK, waveGK]; rw [hwD]; cases κ <;> cases κ' <;> simp
  have hdG' : ∀ n, waveDer 1 (coeff n G) = if n = e' then (if κ' then 0 else 1) else 0 := by
    intro n; simp only [P, G, wavePK, waveGK]; rw [hwD]; cases κ <;> cases κ' <;> simp
  have hwc : ∀ (b : Bool) (c c' : L) (x : ℕ) (n : ℕ),
      waveC (if n = x then (if b then c else c') else 0)
        = if n = x then (if b then waveC c else waveC c') else 0 := by
    intro b c c' x n; split_ifs <;> simp
  have hfP : ∀ (D : Derivation ℚ L L) (x : ℕ) (b : Bool),
      (∀ n, D (coeff n P₀) = if n = x then (if b then 1 else 0) else 0) →
      ∀ n, mvSerDer D (coeff n P) = if n = x then (if b then 1 else 0) else 0 := by
    intro D x b h n; simp only [P, G, wavePK, waveGK]; rw [hsD, h, hwc, map_one, map_zero]
  have hfG : ∀ (D : Derivation ℚ L L) (x : ℕ) (b : Bool),
      (∀ n, D (coeff n G₀) = if n = x then (if b then 0 else 1) else 0) →
      ∀ n, mvSerDer D (coeff n G) = if n = x then (if b then 0 else 1) else 0 := by
    intro D x b h n; simp only [P, G, wavePK, waveGK]; rw [hsD, h, hwc, map_one, map_zero]
  have h := actual_keyed_two_wave_kind waveEv (waveDer 0) (waveDer 1) (mvSerDer D₀)
    (mvSerDer D₀') κ κ' P G Ginv M r v s t B₀ C₀ hB hC hs hvr ht hlo hBinj hsB jx ky hjx hky Q δ
    hQ a i a' i' ha haM ha' haM' hin hin' hdP hdG hdP' hdG' (hfP D₀ i κ hP₀) (hfG D₀ i κ hG₀)
    (hfP D₀' i' κ' hP₀') (hfG D₀' i' κ' hG₀') hGinv hinj hcoarse hYsrc hnull hY hneutral hDu hD
    (fun j k => waveC (A j k)) hcur (fun j k => waveDer_C 0 _) (fun j k => waveDer_C 1 _)
  simp only [waveEv_C] at h
  convert h using 4 with j _ k _
  have hφ : ∀ D : Derivation ℚ L L, ∀ x, waveEv (mvSerDer D x) = D (waveEv x) :=
    fun D x => waveEv_mvSerDer D x
  congr 1
  · split_ifs
    · rw [map_coeffZ_serDer_kindF waveEv (mvSerDer D₀') D₀' (hφ D₀') κ _ r s δ _ _ hDu, hmap]
    · rfl
  · split_ifs
    · rw [map_coeffZ_serDer_kindF waveEv (mvSerDer D₀) D₀ (hφ D₀) κ' _ r s δ _ _ hDu, hmap]
    · rfl

/-- **The keyed one-wave current of the base responses, for either pulse kind.**  The derivation
`∂/∂T₀` of the wave chart `(wavePK, waveGK)`: `actual_keyed_one_wave` at a numerator wave and
`actual_keyed_den_one_wave` at a denominator wave, read off the base chart. -/
theorem base_keyed_one_wave_kind [Finite m] (κ κ' : Bool)
    (P₀ G₀ Ginv₀ : L⟦X⟧) (hGinv₀ : Ginv₀ * G₀ = 1)
    (M r v s t : ℕ) (B₀ C₀ : Fin k' → ℕ) (hB : ∀ b, B₀ b < r) (hC : ∀ c, C₀ c < r) (hs : s ≤ v)
    (hvr : v < r) (ht : t < r) (hCt : ∀ c, C₀ c ≠ t) (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v)
    (hBinj : Function.Injective B₀) (hsB : ∀ b, B₀ b ≠ s) (jx ky : m → ℕ)
    (hjx : ∀ j, jx j ≤ M) (hjx1 : ∀ j, 1 ≤ jx j) (hky : ∀ k, ky k + 1 ≤ M) (Q : ℕ) (δ : ℤ)
    (hQ : (Q : ℤ) = M * r + δ)
    (a i a' i' : ℕ) (ha : 1 ≤ a) (haM : a ≤ M) (ha' : 1 ≤ a') (haM' : a' ≤ M)
    (hin : KindInput κ M r v B₀ C₀ δ i) (hin' : KindInput κ' M r v B₀ C₀ δ i')
    (hinj : Function.Injective (colVal (fun k => ky k * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2)))
    (hcoarse₀ : ∀ k₀ k, shiftCoeff G₀ (ky k₀ * r) (ky k * r + t) = if k = k₀ then 1 else 0)
    (hY₀ : ∀ k₀ n', coeff n' G₀ ≠ 0 → ∃ z, colVal (fun k => ky k * r + t)
        (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + n')
    (hnull₀ : ∀ k₀ (p : FixIdx M v B₀), ky k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff (p.1.1.val * r + B₀ p.1.2 - ky k₀ * r) P₀ = 0)
    (hoff : ∀ k₀ (p : FixIdx M v B₀), ky k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      (κ = true → p.1.1.val * r + B₀ p.1.2 - ky k₀ * r ≠ (M - a) * r + i) ∧
        (κ' = true → p.1.1.val * r + B₀ p.1.2 - ky k₀ * r ≠ (M - a') * r + i'))
    (hneutral₀ : ∀ k₀ (p : FixIdx M v B₀), ky k₀ * r ≤ Q + (p.1.1.val * r + B₀ p.1.2) →
      coeff (Q + (p.1.1.val * r + B₀ p.1.2) - ky k₀ * r) P₀ = 0)
    (hDu₀ : IsUnit (fixedBlock (alphabet (P₀ * Ginv₀)) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det)
    (hD₀ : IsUnit (actualFixed (P₀ * Ginv₀) M r v B₀ C₀).det) (A : m → m → L)
    (Ginv : (WaveRing L)⟦X⟧)
    (hGinv : Ginv * waveGK G₀ κ κ' ((M - a) * r + i) ((M - a') * r + i') = 1)
    (hcur : ∑ j, ∑ k, waveC (A j k) * actualCompress
      (wavePK P₀ κ κ' ((M - a) * r + i) ((M - a') * r + i') * Ginv) M r v s t B₀ C₀ jx ky Q
        j k = 0) :
    ∑ j, ∑ k, A j k * (if a ≤ ky k then
        coeffZ ((jx j : ℤ) + a - ky k) (kindF κ (alphabet (P₀ * Ginv₀)) r s δ
          (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) i) else 0) = 0 := by
  classical
  set e := (M - a) * r + i with he
  set e' := (M - a') * r + i' with he'
  set P := wavePK P₀ κ κ' e e'
  set G := waveGK G₀ κ κ' e e'
  obtain ⟨hmap, hDu, hD, hcoarse, hYsrc, hnull, hY, hneutral⟩ := kind_wave_premises κ κ' P₀ G₀
    Ginv₀ hGinv₀ M r v t B₀ C₀ hB hC ht hCt hlo ky hky Q δ a i a' i' haM haM' hin hin' hcoarse₀ hY₀
    hnull₀ hoff hneutral₀ hDu₀ hD₀ Ginv hGinv
  have hwD : ∀ (b b' : Bool) (Z : L⟦X⟧) n,
      waveDer 0 (coeff n (waveLift Z + waveMono (L := L) b e 0 + waveMono (L := L) b' e' 1))
        = if n = e then (if b then 1 else 0) else 0 := by
    intro b b' Z n
    rw [map_add, map_add, map_add, map_add, waveDer_coeff_waveLift, zero_add,
      waveDer_coeff_waveMono, waveDer_coeff_waveMono]
    have h10 : ((1 : Fin 2) = 0) = False := by decide
    simp only [h10, ite_false, ite_self, add_zero, ite_true]
  have hdP : ∀ n, waveDer 0 (coeff n P) = if n = e then (if κ then 1 else 0) else 0 := by
    intro n; simp only [P, wavePK]; rw [hwD]
  have hdG : ∀ n, waveDer 0 (coeff n G) = if n = e then (if κ then 0 else 1) else 0 := by
    intro n; simp only [G, waveGK]; rw [hwD]; cases κ <;> simp
  obtain ⟨hi0, hin⟩ := hin
  cases κ
  · simp only [Bool.false_eq_true, ite_false] at hin hdP hdG
    have h := actual_keyed_den_one_wave waveEv (waveDer 0) P G Ginv M r v s t B₀ C₀ hB hC hs hvr
      ht hlo jx ky hjx hky Q δ hQ a i haM hi0 hin.1 hin.2 (fun n => by rw [hdP]; simp)
      hdG hGinv hinj hcoarse hYsrc hnull hY hneutral hDu hD (fun j k => waveC (A j k)) hcur
      (fun j k => waveDer_C 0 _)
    simp only [waveEv_C] at h
    convert h using 4 with j _ k _
    split_ifs
    · simp only [kindF, Bool.false_eq_true, ite_false]
      rw [map_coeffZ_ordinaryFG waveEv _ r s δ _ _ hDu, hmap]
    · rfl
  · simp only [ite_true] at hin hdP hdG
    have h := actual_keyed_one_wave waveEv (waveDer 0) P G Ginv M r v s t B₀ C₀ hB hC hs hvr hlo
      hBinj hsB jx ky hjx hjx1 hky Q δ hQ a i ha haM hi0 hin.1 hin.2 hdP
      (fun n => by rw [hdG]; simp) hGinv hinj hcoarse hYsrc hnull hY hneutral hDu hD
      (fun j k => waveC (A j k)) hcur (fun j k => waveDer_C 0 _)
    simp only [waveEv_C] at h
    convert h using 4 with j _ k _
    split_ifs
    · simp only [kindF, ite_true]
      rw [map_coeffZ_ordinaryFP waveEv _ r s δ _ _ hDu, hmap]
    · rfl

end Base

end SkewRibbonRecognition.Comparison
