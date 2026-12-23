-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingMixed4Waves.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingMixed4Waves.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingMixed4Waves.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingMixed4Gen
import SkewRibbonRecognition.Comparison.KindWaves

/-!
# The keyed wave currents of a mixed baseline

Formalizes `shields-2026-skew-ribbon-recognition.tex`, proof of `ph:finite-block` (`ph:one`,
`ph:two`) at a mixed finer: "taking one or two actual waves ... gives
`C_{a,D} ∂_j F_{n,i} + C_{b,D} ∂_i F_{n,j} = 0`".

At a mixed landing the rows of the baseline are all fixed, and the coarse columns are the baseline
columns `j r + s`.  The entry of the mixed compression at the coarse block `jx j` and the coarse
column `ky k` is `mixedEntry`, the row of the inverse against the raised values of the column
record.  On the wave chart `(wavePK, waveGK)` with the effective current `hcur`, the live
crossings of `LandingMixed4Gen` give the keyed currents of the base responses.

* `mixedEntry`: the entry of the mixed compression.
* `mixed_wave_premises`: the support premises on the wave chart, read off the base chart.
* `mixed_keyed_two_wave_kind`: `∑ A_{jk} ([a ≤ k] ∂' F_{n,i} + [a' ≤ k] ∂ F_{n,i'}) = 0`.
* `mixed_keyed_one_wave_kind`: `∑ A_{jk} [a ≤ k] F_{j - k + a, i} = 0`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix

section Base

variable {L : Type*} [CommRing L] [Algebra ℚ L] {k' : ℕ} {m : Type*} [Fintype m]
  [DecidableEq m]

/-- **The entry of the mixed compression** at the coarse block `jx j` and the coarse column
`ky k`: the row of the inverse of the baseline against the raised values of the column record. -/
noncomputable def mixedEntry {R : Type*} [CommRing R] (H G : R⟦X⟧) (M r v t : ℕ)
    (B₀ C₀ : Fin k' → ℕ) (σ : Fin k') (jx ky : m → ℕ) (Q : ℕ) (j k : m) : R :=
  ∑ p : FixIdx M v B₀, Gen.mixedRowX (alphabet H) r M v B₀ C₀ σ (jx j) p *
    rawRaised H G (ky k * r) (fun k => ky k * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) k (Q + (p.1.1.val * r + B₀ p.1.2))

/-- **A ring map intertwining two derivations carries the varied mixed responses.** -/
theorem map_coeffZ_serDer_mixedKindFc {K K' : Type*} [CommRing K] [CommRing K'] [Algebra ℚ K]
    [Algebra ℚ K'] (φ : K →+* K') (d : Derivation ℚ K K) (d' : Derivation ℚ K' K')
    (hφ : ∀ x, φ (d x) = d' (φ x)) (κ : Bool) (H : K⟦X⟧) (r : ℕ) (B₀ C₀ : Fin k' → ℤ)
    (σ : Fin k') (δ : ℤ) (hD : IsUnit (fixedBlock (alphabet H) r B₀ C₀).det) (i n : ℤ) :
    φ (coeffZ n (serDer d (Gen.mixedKindFc κ (alphabet H) r B₀ C₀ σ δ i)))
      = d' (coeffZ n (Gen.mixedKindFc κ (alphabet (PowerSeries.map φ H)) r B₀ C₀ σ δ i)) := by
  have e : alphabet (PowerSeries.map φ H) = fun m => φ (alphabet H m) :=
    funext (alphabet_map φ H)
  rw [e, Gen.map_mixedKindFc φ κ (alphabet H) r B₀ C₀ hD σ δ i, der_coeffZ, ← coeffZ_map φ,
    map_serDer φ d d' hφ]

/-- The premises of the mixed keyed wave currents on the wave chart, read off the base chart. -/
theorem mixed_wave_premises (κ κ' : Bool)
    (P₀ G₀ Ginv₀ : L⟦X⟧) (hGinv₀ : Ginv₀ * G₀ = 1)
    (M r v t : ℕ) (B₀ C₀ : Fin k' → ℕ) (hB : ∀ b, B₀ b < r) (hC : ∀ c, C₀ c < r)
    (ht : t < r) (hCt : ∀ c, C₀ c ≠ t) (ky : m → ℕ)
    (Q : ℕ) (δ : ℤ) (a i a' i' : ℕ) (haM : a ≤ M) (haM' : a' ≤ M)
    (hin : KindInput κ M r v B₀ C₀ δ i) (hin' : KindInput κ' M r v B₀ C₀ δ i')
    (hcoarse₀ : ∀ k₀ k, shiftCoeff G₀ (ky k₀ * r) (ky k * r + t) = if k = k₀ then 1 else 0)
    (hY₀ : ∀ k₀ n', coeff n' G₀ ≠ 0 → ∃ z, colVal (fun k => ky k * r + t)
        (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + n')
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
  have hcoeffG : ∀ n, coeff n G = waveC (coeff n G₀) + coeff n (waveMono (L := L) (!κ) e 0)
      + coeff n (waveMono (L := L) (!κ') e' 1) := fun n => by
    simp only [G, waveGK, map_add, coeff_waveLift]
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
  have hY : ∀ k₀ n', coeff n' (PowerSeries.map waveEv G) ≠ 0 → ∃ z, colVal
      (fun k => ky k * r + t) (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z
        = ky k₀ * r + n' := fun k₀ n' hn => hY₀ k₀ n' (by rwa [map_waveEv_waveGK] at hn)
  have hneutral : ∀ k₀ (p : FixIdx M v B₀), ky k₀ * r ≤ Q + (p.1.1.val * r + B₀ p.1.2) →
      waveEv (coeff (Q + (p.1.1.val * r + B₀ p.1.2) - ky k₀ * r) P) = 0 := by
    intro k₀ p hp
    rw [← PowerSeries.coeff_map, map_waveEv_wavePK, hneutral₀ k₀ p hp]
  exact ⟨hmap, hDu, hD, hcoarse, hY, hneutral⟩

end Base

section Pulses

variable {L : Type*} [CommRing L] [Algebra ℚ L] {k' : ℕ} {m : Type*} [Fintype m]
  [DecidableEq m]

/-- The wave pulses, as the premises of the live crossings. -/
theorem mixed_wave_pulses (κ κ' : Bool) (P₀ G₀ : L⟦X⟧) (e e' : ℕ) :
    (∀ n, waveDer 0 (coeff n (wavePK P₀ κ κ' e e')) = if n = e then (if κ then 1 else 0) else 0) ∧
    (∀ n, waveDer 1 (coeff n (wavePK P₀ κ κ' e e')) = if n = e' then (if κ' then 1 else 0) else 0) ∧
    (∀ n, waveDer 0 (coeff n (waveGK G₀ κ κ' e e')) = if n = e then (if κ then 0 else 1) else 0) ∧
    (∀ n, waveDer 1 (coeff n (waveGK G₀ κ κ' e e')) = if n = e' then (if κ' then 0 else 1) else 0) ∧
    (∀ (D : Derivation ℚ L L) (x : ℕ) (b : Bool),
      (∀ n, D (coeff n P₀) = if n = x then (if b then 1 else 0) else 0) →
      ∀ n, mvSerDer D (coeff n (wavePK P₀ κ κ' e e')) = if n = x then (if b then 1 else 0) else 0) ∧
    (∀ (D : Derivation ℚ L L) (x : ℕ) (b : Bool),
      (∀ n, D (coeff n G₀) = if n = x then (if b then 0 else 1) else 0) →
      ∀ n, mvSerDer D (coeff n (waveGK G₀ κ κ' e e')) = if n = x then (if b then 0 else 1) else 0) := by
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
  have hwc : ∀ (b : Bool) (c c' : L) (x : ℕ) (n : ℕ),
      waveC (if n = x then (if b then c else c') else 0)
        = if n = x then (if b then waveC c else waveC c') else 0 := by
    intro b c c' x n; split_ifs <;> simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n; simp only [wavePK, waveGK]; rw [hwD]; cases κ <;> cases κ' <;> simp
  · intro n; simp only [wavePK, waveGK]; rw [hwD]; cases κ <;> cases κ' <;> simp
  · intro n; simp only [wavePK, waveGK]; rw [hwD]; cases κ <;> cases κ' <;> simp
  · intro n; simp only [wavePK, waveGK]; rw [hwD]; cases κ <;> cases κ' <;> simp
  · intro D x b h n; simp only [wavePK, waveGK]; rw [hsD, h, hwc, map_one, map_zero]
  · intro D x b h n; simp only [wavePK, waveGK]; rw [hsD, h, hwc, map_one, map_zero]

/-- **The keyed two-wave current of the mixed base responses, for any two pulse kinds.** -/
theorem mixed_keyed_two_wave_kind (D₀ D₀' : Derivation ℚ L L) (κ κ' : Bool)
    (P₀ G₀ Ginv₀ : L⟦X⟧) (hGinv₀ : Ginv₀ * G₀ = 1)
    (M r v t : ℕ) (B₀ C₀ : Fin k' → ℕ) (σ : Fin k') (hB : ∀ b, B₀ b < r)
    (hC : ∀ c, C₀ c < r) (hσ : C₀ σ ≤ v) (hvr : v < r) (ht : t < r) (hCt : ∀ c, C₀ c ≠ t)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (hBinj : Function.Injective B₀) (jx ky : m → ℕ)
    (hjx : ∀ j, jx j ≤ M) (hky : ∀ k, ky k + 1 ≤ M) (Q : ℕ) (δ : ℤ) (hQ : (Q : ℤ) = M * r + δ)
    (a i a' i' : ℕ) (ha : 1 ≤ a) (haM : a ≤ M) (ha' : 1 ≤ a') (haM' : a' ≤ M)
    (hin : KindInput κ M r v B₀ C₀ δ i) (hin' : KindInput κ' M r v B₀ C₀ δ i')
    (hinj : Function.Injective (colVal (fun k => ky k * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2)))
    (hcoarse₀ : ∀ k₀ k, shiftCoeff G₀ (ky k₀ * r) (ky k * r + t) = if k = k₀ then 1 else 0)
    (hY₀ : ∀ k₀ n', coeff n' G₀ ≠ 0 → ∃ z, colVal (fun k => ky k * r + t)
        (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + n')
    (hneutral₀ : ∀ k₀ (p : FixIdx M v B₀), ky k₀ * r ≤ Q + (p.1.1.val * r + B₀ p.1.2) →
      coeff (Q + (p.1.1.val * r + B₀ p.1.2) - ky k₀ * r) P₀ = 0)
    (hDu₀ : IsUnit (fixedBlock (alphabet (P₀ * Ginv₀)) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det)
    (hD₀ : IsUnit (actualFixed (P₀ * Ginv₀) M r v B₀ C₀).det) (A : m → m → L)
    (Ginv : (WaveRing L)⟦X⟧)
    (hGinv : Ginv * waveGK G₀ κ κ' ((M - a) * r + i) ((M - a') * r + i') = 1)
    (hcur : ∑ j, ∑ k, waveC (A j k) * mixedEntry
      (wavePK P₀ κ κ' ((M - a) * r + i) ((M - a') * r + i') * Ginv)
      (waveGK G₀ κ κ' ((M - a) * r + i) ((M - a') * r + i')) M r v t B₀ C₀ σ jx ky Q j k = 0)
    (hP₀ : ∀ n, D₀ (coeff n P₀) = if n = i then (if κ then 1 else 0) else 0)
    (hG₀ : ∀ n, D₀ (coeff n G₀) = if n = i then (if κ then 0 else 1) else 0)
    (hP₀' : ∀ n, D₀' (coeff n P₀) = if n = i' then (if κ' then 1 else 0) else 0)
    (hG₀' : ∀ n, D₀' (coeff n G₀) = if n = i' then (if κ' then 0 else 1) else 0) :
    ∑ j, ∑ k, A j k *
      ((if a ≤ ky k then
          D₀' (coeffZ ((jx j : ℤ) + a + a' - M - ky k) (Gen.mixedKindFc κ
            (alphabet (P₀ * Ginv₀)) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ δ i))
        else 0)
      + (if a' ≤ ky k then
          D₀ (coeffZ ((jx j : ℤ) + a + a' - M - ky k) (Gen.mixedKindFc κ'
            (alphabet (P₀ * Ginv₀)) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ δ i'))
        else 0)) = 0 := by
  classical
  set e := (M - a) * r + i with he
  set e' := (M - a') * r + i' with he'
  set P := wavePK P₀ κ κ' e e'
  set G := waveGK G₀ κ κ' e e'
  obtain ⟨hmap, hDu, hD, hcoarse, hY, hneutral⟩ := mixed_wave_premises κ κ' P₀ G₀ Ginv₀ hGinv₀ M r
    v t B₀ C₀ hB hC ht hCt ky Q δ a i a' i' haM haM' hin hin' hcoarse₀ hY₀ hneutral₀ hDu₀ hD₀
    Ginv hGinv
  obtain ⟨hdP, hdP', hdG, hdG', hfP, hfG⟩ := mixed_wave_pulses κ κ' P₀ G₀ e e'
  have h := two_wave_current waveEv (waveDer 0) (waveDer 1) Finset.univ Finset.univ
    (fun j k => waveC (A j k))
    (fun j k => mixedEntry (P * Ginv) G M r v t B₀ C₀ σ jx ky Q j k) hcur
    (fun j k => waveDer_C 0 _) (fun j k => waveDer_C 1 _)
  have hcross : ∀ j k, waveEv (waveDer 1 (waveDer 0 (mixedEntry (P * Ginv) G M r v t B₀ C₀ σ jx
      ky Q j k))) = _ := fun j k =>
    Gen.mixed_pulse_crossing_two_kind' waveEv (waveDer 0) (waveDer 1) (mvSerDer D₀)
      (mvSerDer D₀') κ κ' P G Ginv M r v t B₀ C₀ σ hB hC hσ hvr ht hlo hBinj ky hky Q δ hQ a i a'
      i' ha haM ha' haM' hin hin' hdP hdG hdP' hdG' (hfP D₀ i κ hP₀) (hfG D₀ i κ hG₀)
      (hfP D₀' i' κ' hP₀') (hfG D₀' i' κ' hG₀') hGinv k hinj (hcoarse k) (hY k) (hneutral k)
      hDu hD (jx j) (hjx j)
  simp only [hcross, waveEv_C] at h
  have hφ : ∀ D : Derivation ℚ L L, ∀ x, waveEv (mvSerDer D x) = D (waveEv x) :=
    fun D x => waveEv_mvSerDer D x
  convert h using 4 with j _ k _
  congr 1
  · split_ifs
    · rw [map_coeffZ_serDer_mixedKindFc waveEv (mvSerDer D₀') D₀' (hφ D₀') κ _ r _ _ σ δ hDu, hmap]
    · rfl
  · split_ifs
    · rw [map_coeffZ_serDer_mixedKindFc waveEv (mvSerDer D₀) D₀ (hφ D₀) κ' _ r _ _ σ δ hDu, hmap]
    · rfl

theorem mixed_keyed_one_wave_kind (D₀ : Derivation ℚ L L) (κ κ' : Bool)
    (P₀ G₀ Ginv₀ : L⟦X⟧) (hGinv₀ : Ginv₀ * G₀ = 1)
    (M r v t : ℕ) (B₀ C₀ : Fin k' → ℕ) (σ : Fin k') (hB : ∀ b, B₀ b < r)
    (hC : ∀ c, C₀ c < r) (hσ : C₀ σ ≤ v) (hvr : v < r) (ht : t < r) (hCt : ∀ c, C₀ c ≠ t)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (hBinj : Function.Injective B₀) (jx ky : m → ℕ)
    (hjx : ∀ j, jx j ≤ M) (hky : ∀ k, ky k + 1 ≤ M) (Q : ℕ) (δ : ℤ) (hQ : (Q : ℤ) = M * r + δ)
    (a i a' i' : ℕ) (ha : 1 ≤ a) (haM : a ≤ M) (ha' : 1 ≤ a') (haM' : a' ≤ M)
    (hin : KindInput κ M r v B₀ C₀ δ i) (hin' : KindInput κ' M r v B₀ C₀ δ i')
    (hinj : Function.Injective (colVal (fun k => ky k * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2)))
    (hcoarse₀ : ∀ k₀ k, shiftCoeff G₀ (ky k₀ * r) (ky k * r + t) = if k = k₀ then 1 else 0)
    (hY₀ : ∀ k₀ n', coeff n' G₀ ≠ 0 → ∃ z, colVal (fun k => ky k * r + t)
        (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + n')
    (hneutral₀ : ∀ k₀ (p : FixIdx M v B₀), ky k₀ * r ≤ Q + (p.1.1.val * r + B₀ p.1.2) →
      coeff (Q + (p.1.1.val * r + B₀ p.1.2) - ky k₀ * r) P₀ = 0)
    (hDu₀ : IsUnit (fixedBlock (alphabet (P₀ * Ginv₀)) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det)
    (hD₀ : IsUnit (actualFixed (P₀ * Ginv₀) M r v B₀ C₀).det) (A : m → m → L)
    (Ginv : (WaveRing L)⟦X⟧)
    (hGinv : Ginv * waveGK G₀ κ κ' ((M - a) * r + i) ((M - a') * r + i') = 1)
    (hcur : ∑ j, ∑ k, waveC (A j k) * mixedEntry
      (wavePK P₀ κ κ' ((M - a) * r + i) ((M - a') * r + i') * Ginv)
      (waveGK G₀ κ κ' ((M - a) * r + i) ((M - a') * r + i')) M r v t B₀ C₀ σ jx ky Q j k = 0)
    (hP₀ : ∀ n, D₀ (coeff n P₀) = if n = i then (if κ then 1 else 0) else 0)
    (hG₀ : ∀ n, D₀ (coeff n G₀) = if n = i then (if κ then 0 else 1) else 0) :
    ∑ j, ∑ k, A j k * (if a ≤ ky k then
        coeffZ ((jx j : ℤ) + a - ky k) (Gen.mixedKindFc κ (alphabet (P₀ * Ginv₀)) r
          (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ δ i) else 0) = 0 := by
  classical
  set e := (M - a) * r + i with he
  set e' := (M - a') * r + i' with he'
  set P := wavePK P₀ κ κ' e e'
  set G := waveGK G₀ κ κ' e e'
  obtain ⟨hmap, hDu, hD, hcoarse, hY, hneutral⟩ := mixed_wave_premises κ κ' P₀ G₀ Ginv₀ hGinv₀ M r
    v t B₀ C₀ hB hC ht hCt ky Q δ a i a' i' haM haM' hin hin' hcoarse₀ hY₀ hneutral₀ hDu₀ hD₀
    Ginv hGinv
  obtain ⟨hdP, hdP', hdG, hdG', hfP, hfG⟩ := mixed_wave_pulses κ κ' P₀ G₀ e e'
  have h := one_wave_current waveEv (waveDer 0) Finset.univ Finset.univ (fun j k => waveC (A j k))
    (fun j k => mixedEntry (P * Ginv) G M r v t B₀ C₀ σ jx ky Q j k) hcur
    (fun j k => waveDer_C 0 _)
  have hcross : ∀ j k, waveEv (waveDer 0 (mixedEntry (P * Ginv) G M r v t B₀ C₀ σ jx
      ky Q j k)) = _ := fun j k =>
    Gen.mixed_pulse_crossing_one_kind' waveEv (waveDer 0) κ P G Ginv M r v t B₀ C₀ σ hB hC hσ hvr
      ht hlo hBinj ky hky Q δ hQ a i ha haM hin hdP hdG hGinv k hinj (hcoarse k) (hY k)
      (hneutral k) hDu hD (jx j) (hjx j)
  have key : ∀ n, waveEv (coeffZ n (Gen.mixedKindFc κ (alphabet (P * Ginv)) r
      (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ δ i))
      = coeffZ n (Gen.mixedKindFc κ (alphabet (P₀ * Ginv₀)) r (fun b => (B₀ b : ℤ))
        (fun c => (C₀ c : ℤ)) σ δ i) := by
    intro n
    rw [← coeffZ_map (waveEv (L := L)), ← Gen.map_mixedKindFc (waveEv (L := L)) κ _ r _ _ hDu σ δ i]
    have e2 : (fun m => waveEv (alphabet (P * Ginv) m)) = alphabet (P₀ * Ginv₀) := by
      rw [← hmap]; exact (funext (alphabet_map waveEv (P * Ginv))).symm
    rw [e2]
  simp only [hcross, waveEv_C, key] at h
  exact h

end Pulses

end SkewRibbonRecognition.Comparison
