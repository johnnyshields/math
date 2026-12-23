-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedWaveOrientation2.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedWaveOrientation2.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedWaveOrientation2.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedWaveTwoDer

/-!
# The second mixed high-wave orientation

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers`: the `ε₀ ε₁`-derivative at
the base point of the keyed current of the whole mixed chart with two denominator waves
`ε₀ z^{(M - a) r + g₀}`, `ε₁ z^{(M - b) r + g₁}`.  The returned coefficients are read against the
second coordinate variation `∂_{g₁} ∂_{g₀} Θ_β` shifted by `(M - a) + (M - b)`, and each wave
beyond the source contributes the first variation of the other wave's response.

* `mixed_wave_den_orientation2`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Endpoints

variable {L : LandingData}

local notation "F" => CoordField (LandingCoords L)

attribute [local instance] Classical.propDecidable
noncomputable local instance (priority := 2000) oreAlgMWO2 {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

theorem waveDer_coeff_waveGK_ff2 (j : Fin 2) (G₀ : F⟦X⟧) (e e' n : ℕ) :
    waveDer j (coeff n (waveGK G₀ false false e e'))
      = (if j = 0 then (if n = e then 1 else 0) else (if n = e' then 1 else 0)) := by
  rw [coeff_waveGK]
  fin_cases j <;> simp only [map_add, waveDer_C, zero_add] <;>
    split_ifs <;> simp_all [waveDer_X]

theorem waveDer_coeff_wavePK_ff (j : Fin 2) (P₀ : F⟦X⟧) (e e' n : ℕ) :
    waveDer j (coeff n (wavePK P₀ false false e e')) = 0 := by
  rw [coeff_wavePK]; simp [waveDer_C]

theorem waveEv_d1d0_C_mul (c : F) (y : WaveRing F) :
    waveEv (waveDer 1 (waveDer 0 (waveC c * y))) = c * waveEv (waveDer 1 (waveDer 0 y)) := by
  simp [Derivation.leibniz, waveDer_C, waveEv_C]

theorem waveEv_d1d0_X0_mul (y : WaveRing F) :
    waveEv (waveDer 1 (waveDer 0 ((MvPowerSeries.X 0 : WaveRing F) * y))) = waveEv (waveDer 1 y) := by
  simp [Derivation.leibniz, waveDer_X, waveEv_X]

theorem waveEv_d1d0_X1_mul (y : WaveRing F) :
    waveEv (waveDer 1 (waveDer 0 ((MvPowerSeries.X 1 : WaveRing F) * y))) = waveEv (waveDer 0 y) := by
  simp [Derivation.leibniz, waveDer_X, waveEv_X]

set_option maxHeartbeats 12800000 in
/-- **The second mixed high-wave orientation, two denominator inputs.** -/
theorem mixed_wave_den_orientation2 (hc : L.μ.case = .d) {s t r v : ℕ}
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (hr : (r : ℤ) = L.μ.period)
    (hv : (v : ℤ) = L.μ.width) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ) (σ : Fin k') (hσ : C₀ σ = s)
    (hBinj : Function.Injective B₀) (hCinj : Function.Injective C₀)
    (hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, (B₀ i : ℤ) = y)
    (hκ : ∀ y, y ∈ nativeCols L.μ (t : ℤ) ↔ ∃ j, (C₀ j : ℤ) = y)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (hcurE : CurrentEq L) (Q : ℕ) (hQ : (Q : ℤ) = L.Q)
    (hQM : (Q : ℤ) = L.M * r + L.δ) (hM : Mates L.E L.w L.Q) (β τ : ℕ) (hβ : β < r) (hτ : τ ≤ 1)
    (hQβ : Q + β = (L.M + τ) * r + s) (a b : ℕ) (haM : a ≤ L.M) (hbM : b ≤ L.M)
    (g₀ g₁ : OutsideG L.μ.E L.μ.width)
    (hok₀ : MixedWaveOK L.M r v s t B₀ C₀ false ((L.M - a) * r + g₀.val.toNat))
    (hok₁ : MixedWaveOK L.M r v s t B₀ C₀ false ((L.M - b) * r + g₁.val.toNat))
    (β₀ τ₀ β₁ τ₁ : ℕ) (hβ₀ : β₀ < r) (hτ₀ : τ₀ ≤ 1) (hβ₁ : β₁ < r) (hτ₁ : τ₁ ≤ 1)
    (hQβ₀ : Q + β₀ = (L.M + τ₀) * r + g₀.val.toNat)
    (hQβ₁ : Q + β₁ = (L.M + τ₁) * r + g₁.val.toNat)
    (hwave₀ : ∀ k : Fin L.M, L.M * r + v < k.val * r + ((L.M - a) * r + g₀.val.toNat) →
      L.M + τ₀ ≤ (L.M - a) + k.val)
    (hwave₁ : ∀ k : Fin L.M, L.M * r + v < k.val * r + ((L.M - b) * r + g₁.val.toNat) →
      L.M + τ₁ ≤ (L.M - b) + k.val)
    (Ginv : PowerSeries (WaveRing F))
    (hGinv : Ginv * waveGK ((landingBaseG L s t : Polynomial F) : F⟦X⟧) false false
      ((L.M - a) * r + g₀.val.toNat) ((L.M - b) * r + g₁.val.toNat) = 1) :
    ∑ j : Fin L.M, ∑ k : Fin L.M, evalOne (landingEvMix L s)
        (absAdj (cellProfile L.V).2 ((j.val + 1 : ℕ) : ℤ) (k.val : ℤ) -
          absAdj (cellProfile L.V').2 ((j.val + 1 : ℕ) : ℤ) (k.val : ℤ)) *
      ((∑ ℓ ∈ (Finset.Icc 1 L.M).filter (fun ℓ => L.M < ℓ + k.val), landingR L ℓ *
          (if k.val + ℓ ≤ (j.val + 1) + (L.M + τ) then
            (if (L.M - a) + (L.M - b) ≤ (j.val + 1) + (L.M + τ) - (k.val + ℓ) then
              partialField (landingGC L g₁) (partialField (landingGC L g₀)
                (coeff ((j.val + 1) + (L.M + τ) - (k.val + ℓ) - ((L.M - a) + (L.M - b)))
                  (mixedTheta (alphabet (wholeH L s t)) r (fun b => (B₀ b : ℤ))
                    (fun c => (C₀ c : ℤ)) σ (β : ℤ)))) else 0) else 0))
        - (if L.M * r + v < k.val * r + ((L.M - a) * r + g₀.val.toNat) then
            (if k.val + (L.M - a) ≤ (j.val + 1) + (L.M + τ₀) then
              (if L.M - b ≤ (j.val + 1) + (L.M + τ₀) - (k.val + (L.M - a)) then
                partialField (landingGC L g₁) (coeff ((j.val + 1) + (L.M + τ₀) -
                  (k.val + (L.M - a)) - (L.M - b))
                  (mixedTheta (alphabet (wholeH L s t)) r (fun b => (B₀ b : ℤ))
                    (fun c => (C₀ c : ℤ)) σ (β₀ : ℤ))) else 0) else 0) else 0)
        - (if L.M * r + v < k.val * r + ((L.M - b) * r + g₁.val.toNat) then
            (if k.val + (L.M - b) ≤ (j.val + 1) + (L.M + τ₁) then
              (if L.M - a ≤ (j.val + 1) + (L.M + τ₁) - (k.val + (L.M - b)) then
                partialField (landingGC L g₀) (coeff ((j.val + 1) + (L.M + τ₁) -
                  (k.val + (L.M - b)) - (L.M - a))
                  (mixedTheta (alphabet (wholeH L s t)) r (fun b => (B₀ b : ℤ))
                    (fun c => (C₀ c : ℤ)) σ (β₁ : ℤ))) else 0) else 0) else 0)) = 0 := by
  classical
  obtain ⟨hr1, hsp⟩ := period_span L.legal
  have hnar := L.legal.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨hB, hC, hCt, hBX, hBX1, hCY, hCY1, hrt⟩ := mixed_flags_of_lists hc hph hr hv B₀ C₀ hρ hκ
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases L.legal hc hph
  have hvr : v < r := by omega
  set e₀ := (L.M - a) * r + g₀.val.toNat with he₀
  set e₁ := (L.M - b) * r + g₁.val.toNat with he₁
  set Gp : F⟦X⟧ := ((landingBaseG L s t : Polynomial F) : F⟦X⟧) with hGp
  set Pp : F⟦X⟧ := ((landingBaseP L s : Polynomial F) : F⟦X⟧) with hPp
  set Pw := wavePK Pp false false e₀ e₁ with hPw
  set Gw := waveGK Gp false false e₀ e₁ with hGw
  set H : (WaveRing F)⟦X⟧ := Pw * Ginv with hHdef
  have hmapG := map_waveEv_GKinv Gp (landingBaseGinv s t) (landingBaseGinv_mul s t) false false
    e₀ e₁ Ginv hGinv
  have hφH : PowerSeries.map waveEv H = wholeH L s t := by
    rw [hHdef, map_mul, hmapG, hPw, map_waveEv_wavePK]
    rfl
  obtain ⟨hDu₀, hD₀⟩ := mixed_fixed_units hc hph L.M r v hr hv B₀ C₀ hBinj hCinj hρ hκ hlo
  have hagree : ∀ n, n < r → coeff n (wholeH L s t) = coeff n (mixedNeutralH L t) := fun n hn =>
    wholeH_agree hc s t n (by omega)
  have hDuw : IsUnit (fixedBlock (alphabet (wholeH L s t)) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det :=
    fixedBlock_isUnit_congr _ _ _ _ _ hB hagree hDu₀
  have hDu : IsUnit (fixedBlock (alphabet H) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det :=
    isUnit_fixedBlock_wave H r _ _ (by rw [hφH]; exact hDuw)
  have hmapA : (fun m => waveEv (alphabet H m)) = alphabet (wholeH L s t) := by
    funext m'
    rw [← hφH]
    exact (alphabet_map waveEv H m').symm
  have hΘ : ∀ n (b : ℤ), waveEv (coeff n (mixedTheta (alphabet H) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ)) σ b)) = coeff n (mixedTheta (alphabet (wholeH L s t)) r
        (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ b) := by
    intro n b
    have h1 := mixedTheta_map (waveEv : WaveRing F →+* F) (alphabet H) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ)) σ hDu b
    rw [hmapA] at h1
    rw [h1, PowerSeries.coeff_map]
  set D₀ := partialField (landingGC L g₀) with hD₀def
  set D₁ := partialField (landingGC L g₁) with hD₁def
  set S : (WaveRing F)⟦X⟧ := kindS false Pw Ginv with hS
  set S01 : (WaveRing F)⟦X⟧ := 2 * (Pw * Ginv * Ginv * Ginv) with hS01
  set g' : ℤ → WaveRing F := alphabet S with hg'
  set g01 : ℤ → WaveRing F := alphabet S01 with hg01
  have hGinv' : Ginv * Gw = 1 := hGinv
  have hP0d : ∀ (g : OutsideG L.μ.E L.μ.width) m, partialField (landingGC L g) (coeff m Pp) = 0 :=
    fun g m => by
      rw [hPp, Polynomial.coeff_coe]
      exact der_coeff_landingBaseP s (landingGC L g) (fun k h => by simp [landingGC] at h)
        (fun p h => by simp [landingGC, landingPC] at h) (fun m h => by simp [landingGC] at h) m
  have hG0d : ∀ (g : OutsideG L.μ.E L.μ.width) m,
      partialField (landingGC L g) (coeff m Gp) = if m = g.val.toNat then 1 else 0 := fun g m => by
    rw [hGp, Polynomial.coeff_coe]
    exact inDer_landingBaseG_mixed s t hc g m
  have hPcoarse : ∀ j m, waveDer j (coeff m Pw) = 0 := fun j m =>
    waveDer_coeff_wavePK_ff j Pp e₀ e₁ m
  have hGw0 : ∀ m, waveDer 0 (coeff m Gw) = if m = e₀ then 1 else 0 := fun m => by
    rw [hGw, waveDer_coeff_waveGK_ff2]; simp
  have hGw1 : ∀ m, waveDer 1 (coeff m Gw) = if m = e₁ then 1 else 0 := fun m => by
    rw [hGw, waveDer_coeff_waveGK_ff2]; simp
  have hPfine : ∀ (g : OutsideG L.μ.E L.μ.width) m,
      mvSerDer (partialField (landingGC L g)) (coeff m Pw) = 0 := fun g m => by
    rw [hPw, coeff_wavePK]
    simp only [Bool.false_eq_true, false_and, ite_false, add_zero]
    rw [show waveC (coeff m Pp) = MvPowerSeries.C (coeff m Pp) from rfl, mvSerDer_C, hP0d]
    simp
  have hGfine : ∀ (g : OutsideG L.μ.E L.μ.width) m,
      mvSerDer (partialField (landingGC L g)) (coeff m Gw)
        = if m = g.val.toNat then 1 else 0 := fun g m => by
    rw [hGw, mvSerDer_coeff_waveGK_ff, hG0d]
    split_ifs <;> simp [waveC]
  have hA0 := alph_der_den (waveDer 0) Pw Gw Ginv e₀ hGinv' (hPcoarse 0) hGw0
  have hA1 := alph_der_den (waveDer 1) Pw Gw Ginv e₁ hGinv' (hPcoarse 1) hGw1
  have hF0 := alph_der_den (mvSerDer D₀) Pw Gw Ginv g₀.val.toNat hGinv' (hPfine g₀) (hGfine g₀)
  have hF1 := alph_der_den (mvSerDer D₁) Pw Gw Ginv g₁.val.toNat hGinv' (hPfine g₁) (hGfine g₁)
  have hcast₀ : ((e₀ : ℕ) : ℤ) = ((L.M - a : ℕ) : ℤ) * r + (g₀.val.toNat : ℤ) := by
    rw [he₀]; push_cast; ring
  have hcast₁ : ((e₁ : ℕ) : ℤ) = ((L.M - b : ℕ) : ℤ) * r + (g₁.val.toNat : ℤ) := by
    rw [he₁]; push_cast; ring
  have hgneg : ∀ m, m < 0 → g' m = 0 := fun m hm => alphabet_neg _ hm
  have hgneg01 : ∀ m, m < 0 → g01 m = 0 := fun m hm => alphabet_neg _ hm
  have hn0 : (0 : ℤ) ≤ (g₀.val.toNat : ℤ) := by positivity
  have hn1 : (0 : ℤ) ≤ (g₁.val.toNat : ℤ) := by positivity
  have hBpos : ∀ b', (0 : ℤ) ≤ (B₀ b' : ℤ) := fun b' => by positivity
  have hCpos : ∀ c', (0 : ℤ) ≤ (C₀ c' : ℤ) := fun c' => by positivity
  have hBlt : ∀ b', (B₀ b' : ℤ) < r := fun b' => by exact_mod_cast hB b'
  have hd0 : ∀ m, waveDer 0 (alphabet H m) = g' (m - (((L.M - a : ℕ) : ℤ) * r +
      (g₀.val.toNat : ℤ))) := fun m => by
    have := (hA0.1 m); rw [hcast₀] at this; exact this
  have hd1 : ∀ m, waveDer 1 (alphabet H m) = g' (m - (((L.M - b : ℕ) : ℤ) * r +
      (g₁.val.toNat : ℤ))) := fun m => by
    have := (hA1.1 m); rw [hcast₁] at this; exact this
  have hd01 : ∀ m, waveDer 1 (g' m) = g01 (m - (((L.M - b : ℕ) : ℤ) * r +
      (g₁.val.toNat : ℤ))) := fun m => by
    have := (hA1.2 m); rw [hcast₁] at this; exact this
  have he0 : ∀ m, mvSerDer D₀ (alphabet H m) = g' (m - (g₀.val.toNat : ℤ)) := fun m => hF0.1 m
  have he1 : ∀ m, mvSerDer D₁ (alphabet H m) = g' (m - (g₁.val.toNat : ℤ)) := fun m => hF1.1 m
  have he01 : ∀ m, mvSerDer D₁ (g' m) = g01 (m - (g₁.val.toNat : ℤ)) := fun m => hF1.2 m
  -- the second variation of the contact residual
  have hθ2 : ∀ n : ℕ, waveEv (waveDer 1 (waveDer 0 (coeff n (mixedTheta (alphabet H) r
      (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ (β : ℤ)))))
      = if (L.M - a) + (L.M - b) ≤ n then
        D₁ (D₀ (coeff (n - ((L.M - a) + (L.M - b))) (mixedTheta (alphabet (wholeH L s t)) r
          (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ (β : ℤ)))) else 0 := by
    intro n
    have := coeff_serDer_serDer_mixedTheta_wave (waveDer 0) (waveDer 1) (mvSerDer D₀)
      (mvSerDer D₁) (alphabet H) g' g' g01 r (L.M - a) (L.M - b) (g₀.val.toNat : ℤ)
      (g₁.val.toNat : ℤ) (β : ℤ) hgneg hgneg hgneg01 hd0 hd1 hd01 he0 he1 he01
      (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ
      (fun b' c' => by have := hBlt b'; have := hCpos c'; omega)
      (fun b' c' => by have := hBlt b'; have := hCpos c'; omega)
      (fun b' c' => by have := hBlt b'; have := hCpos c'; omega)
      (fun b' => by have := hBlt b'; omega) (fun b' => by have := hBlt b'; omega)
      (fun b' => by have := hBlt b'; omega) hDu n
    rw [this]
    split_ifs
    · rw [waveEv_mvSerDer, waveEv_mvSerDer, hΘ]
    · exact map_zero _
  have hθ1 : ∀ (w : Fin 2) (c : ℕ) (g : OutsideG L.μ.E L.μ.width) (β' : ℕ),
      (∀ m, waveDer w (alphabet H m) = g' (m - ((c : ℤ) * r + (g.val.toNat : ℤ)))) →
      (∀ m, mvSerDer (partialField (landingGC L g)) (alphabet H m) = g' (m - (g.val.toNat : ℤ))) →
      ∀ n : ℕ, waveEv (waveDer w (coeff n (mixedTheta (alphabet H) r (fun b => (B₀ b : ℤ))
        (fun c => (C₀ c : ℤ)) σ (β' : ℤ))))
        = if c ≤ n then partialField (landingGC L g) (coeff (n - c) (mixedTheta
          (alphabet (wholeH L s t)) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ (β' : ℤ)))
          else 0 := by
    intro w c g β' hdw hdf n
    have hgn : (0 : ℤ) ≤ (g.val.toNat : ℤ) := by positivity
    have := coeff_serDer_mixedTheta_wave (waveDer w) (mvSerDer (partialField (landingGC L g)))
      (alphabet H) g' r c (g.val.toNat : ℤ) (β' : ℤ) hgneg hdw hdf (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ)) σ
      (fun b' c' => by have := hBlt b'; have := hCpos c'; omega)
      (fun b' => by
        have h1 := hBlt b'
        have h2 : (0 : ℤ) ≤ (β' : ℤ) := by positivity
        omega) hDu n
    rw [this]
    split_ifs
    · rw [waveEv_mvSerDer, hΘ]
    · exact map_zero _
  have hθ1₀ := hθ1 0 (L.M - a) g₀
  have hθ1₁ := hθ1 1 (L.M - b) g₁
  have hent : ∀ j k : Fin L.M, mixedActualCompress H L.M r v t B₀ C₀ σ
      (fun j : Fin L.M => j.val + 1) (fun k : Fin L.M => k.val) Q j k
      = (∑ ℓ ∈ (Finset.Icc 1 L.M).filter (fun ℓ => L.M < ℓ + k.val), waveC (landingR L ℓ) *
          (if k.val + ℓ ≤ (j.val + 1) + (L.M + τ) then coeff ((j.val + 1) + (L.M + τ) -
            (k.val + ℓ)) (mixedTheta (alphabet H) r (fun b => (B₀ b : ℤ))
              (fun c => (C₀ c : ℤ)) σ (β : ℤ)) else 0)) +
        ((if L.M * r + v < k.val * r + e₀ then (-(MvPowerSeries.X 0 : WaveRing F)) *
          (if k.val + (L.M - a) ≤ (j.val + 1) + (L.M + τ₀) then
            coeff ((j.val + 1) + (L.M + τ₀) - (k.val + (L.M - a)))
              (mixedTheta (alphabet H) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ
                (β₀ : ℤ)) else 0) else 0) +
        (if L.M * r + v < k.val * r + e₁ then (-(MvPowerSeries.X 1 : WaveRing F)) *
          (if k.val + (L.M - b) ≤ (j.val + 1) + (L.M + τ₁) then
            coeff ((j.val + 1) + (L.M + τ₁) - (k.val + (L.M - b)))
              (mixedTheta (alphabet H) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ
                (β₁ : ℤ)) else 0) else 0)) := by
    intro j k
    have := mixed_wave_entries hc hph hr hv B₀ C₀ σ hσ hBinj hCinj hρ hκ hlo Q β τ hβ hτ hQβ hQM hM
      (fun j : Fin L.M => j.val + 1) (fun k : Fin L.M => k.val) (fun j => by omega)
      (fun x y h => Fin.ext h) (fun k => by have := k.2; omega) ![e₀, e₁]
      (by intro w; fin_cases w
          · exact hok₀
          · exact hok₁) Ginv hGinv
      ((Finset.univ : Finset (Fin 2)).filter (fun w => L.M * r + v < k.val * r + ![e₀, e₁] w))
      ![L.M - a, L.M - b] ![g₀.val.toNat, g₁.val.toNat] ![β₀, β₁] ![τ₀, τ₁]
      (by intro w; fin_cases w <;> simp [he₀, he₁]) (by intro w; fin_cases w <;> simp [hβ₀, hβ₁])
      (by intro w; fin_cases w <;> simp [hτ₀, hτ₁])
      (by intro w; fin_cases w
          · exact hQβ₀
          · exact hQβ₁) k j
      (by intro w; simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (by intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          fin_cases w
          · exact hwave₀ k hw
          · exact hwave₁ k hw)
    refine this.trans ?_
    congr 1
    rw [sum_fin_two_mem]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have hcur := mixed_wave_whole_current hc hph hr hv B₀ C₀ σ hσ hBinj hCinj hρ hκ hlo hcurE Q hQ
    false false e₀ e₁ hok₀ hok₁ Ginv hGinv
  have hsum : ∀ j k : Fin L.M, waveEv (waveDer 1 (waveDer 0 (waveC (evalOne (landingEvMix L s)
        (absAdj (cellProfile L.V).2 ((j.val + 1 : ℕ) : ℤ) (k.val : ℤ) -
          absAdj (cellProfile L.V').2 ((j.val + 1 : ℕ) : ℤ) (k.val : ℤ))) *
      mixedActualCompress H L.M r v t B₀ C₀ σ (fun j : Fin L.M => j.val + 1)
        (fun k : Fin L.M => k.val) Q j k)))
      = evalOne (landingEvMix L s)
        (absAdj (cellProfile L.V).2 ((j.val + 1 : ℕ) : ℤ) (k.val : ℤ) -
          absAdj (cellProfile L.V').2 ((j.val + 1 : ℕ) : ℤ) (k.val : ℤ)) *
      ((∑ ℓ ∈ (Finset.Icc 1 L.M).filter (fun ℓ => L.M < ℓ + k.val), landingR L ℓ *
          (if k.val + ℓ ≤ (j.val + 1) + (L.M + τ) then
            (if (L.M - a) + (L.M - b) ≤ (j.val + 1) + (L.M + τ) - (k.val + ℓ) then
              D₁ (D₀ (coeff ((j.val + 1) + (L.M + τ) - (k.val + ℓ) - ((L.M - a) + (L.M - b)))
                  (mixedTheta (alphabet (wholeH L s t)) r (fun b => (B₀ b : ℤ))
                    (fun c => (C₀ c : ℤ)) σ (β : ℤ)))) else 0) else 0))
        - (if L.M * r + v < k.val * r + e₀ then
            (if k.val + (L.M - a) ≤ (j.val + 1) + (L.M + τ₀) then
              (if L.M - b ≤ (j.val + 1) + (L.M + τ₀) - (k.val + (L.M - a)) then
                D₁ (coeff ((j.val + 1) + (L.M + τ₀) -
                  (k.val + (L.M - a)) - (L.M - b))
                  (mixedTheta (alphabet (wholeH L s t)) r (fun b => (B₀ b : ℤ))
                    (fun c => (C₀ c : ℤ)) σ (β₀ : ℤ))) else 0) else 0) else 0)
        - (if L.M * r + v < k.val * r + e₁ then
            (if k.val + (L.M - b) ≤ (j.val + 1) + (L.M + τ₁) then
              (if L.M - a ≤ (j.val + 1) + (L.M + τ₁) - (k.val + (L.M - b)) then
                D₀ (coeff ((j.val + 1) + (L.M + τ₁) -
                  (k.val + (L.M - b)) - (L.M - a))
                  (mixedTheta (alphabet (wholeH L s t)) r (fun b => (B₀ b : ℤ))
                    (fun c => (C₀ c : ℤ)) σ (β₁ : ℤ))) else 0) else 0) else 0)) := by
    intro j k
    rw [hent j k, waveEv_d1d0_C_mul]
    congr 1
    simp only [map_add]
    have hA : waveEv (waveDer 1 (waveDer 0 (∑ ℓ ∈ (Finset.Icc 1 L.M).filter
        (fun ℓ => L.M < ℓ + k.val), waveC (landingR L ℓ) *
          (if k.val + ℓ ≤ (j.val + 1) + (L.M + τ) then coeff ((j.val + 1) + (L.M + τ) -
            (k.val + ℓ)) (mixedTheta (alphabet H) r (fun b => (B₀ b : ℤ))
              (fun c => (C₀ c : ℤ)) σ (β : ℤ)) else 0))))
        = ∑ ℓ ∈ (Finset.Icc 1 L.M).filter (fun ℓ => L.M < ℓ + k.val), landingR L ℓ *
          (if k.val + ℓ ≤ (j.val + 1) + (L.M + τ) then
            (if (L.M - a) + (L.M - b) ≤ (j.val + 1) + (L.M + τ) - (k.val + ℓ) then
              D₁ (D₀ (coeff ((j.val + 1) + (L.M + τ) - (k.val + ℓ) - ((L.M - a) + (L.M - b)))
                  (mixedTheta (alphabet (wholeH L s t)) r (fun b => (B₀ b : ℤ))
                    (fun c => (C₀ c : ℤ)) σ (β : ℤ)))) else 0) else 0) := by
      simp only [map_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [waveEv_d1d0_C_mul]
      congr 1
      by_cases c1 : k.val + ℓ ≤ (j.val + 1) + (L.M + τ)
      · rw [if_pos c1, if_pos c1, hθ2]
      · rw [if_neg c1, if_neg c1, map_zero, map_zero, map_zero]
    have hB0 : waveEv (waveDer 1 (waveDer 0 (if L.M * r + v < k.val * r + e₀ then
        (-(MvPowerSeries.X 0 : WaveRing F)) *
          (if k.val + (L.M - a) ≤ (j.val + 1) + (L.M + τ₀) then
            coeff ((j.val + 1) + (L.M + τ₀) - (k.val + (L.M - a)))
              (mixedTheta (alphabet H) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ
                (β₀ : ℤ)) else 0) else 0)))
        = -(if L.M * r + v < k.val * r + e₀ then
            (if k.val + (L.M - a) ≤ (j.val + 1) + (L.M + τ₀) then
              (if L.M - b ≤ (j.val + 1) + (L.M + τ₀) - (k.val + (L.M - a)) then
                D₁ (coeff ((j.val + 1) + (L.M + τ₀) -
                  (k.val + (L.M - a)) - (L.M - b))
                  (mixedTheta (alphabet (wholeH L s t)) r (fun b => (B₀ b : ℤ))
                    (fun c => (C₀ c : ℤ)) σ (β₀ : ℤ))) else 0) else 0) else 0) := by
      by_cases p0 : L.M * r + v < k.val * r + e₀
      · rw [if_pos p0, if_pos p0, neg_mul, map_neg, map_neg, map_neg, waveEv_d1d0_X0_mul]
        congr 1
        by_cases c1 : k.val + (L.M - a) ≤ (j.val + 1) + (L.M + τ₀)
        · rw [if_pos c1, if_pos c1, hθ1₁ β₀ hd1 he1]
        · rw [if_neg c1, if_neg c1, map_zero, map_zero]
      · rw [if_neg p0, if_neg p0]; simp
    have hB1 : waveEv (waveDer 1 (waveDer 0 (if L.M * r + v < k.val * r + e₁ then
        (-(MvPowerSeries.X 1 : WaveRing F)) *
          (if k.val + (L.M - b) ≤ (j.val + 1) + (L.M + τ₁) then
            coeff ((j.val + 1) + (L.M + τ₁) - (k.val + (L.M - b)))
              (mixedTheta (alphabet H) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ
                (β₁ : ℤ)) else 0) else 0)))
        = -(if L.M * r + v < k.val * r + e₁ then
            (if k.val + (L.M - b) ≤ (j.val + 1) + (L.M + τ₁) then
              (if L.M - a ≤ (j.val + 1) + (L.M + τ₁) - (k.val + (L.M - b)) then
                D₀ (coeff ((j.val + 1) + (L.M + τ₁) -
                  (k.val + (L.M - b)) - (L.M - a))
                  (mixedTheta (alphabet (wholeH L s t)) r (fun b => (B₀ b : ℤ))
                    (fun c => (C₀ c : ℤ)) σ (β₁ : ℤ))) else 0) else 0) else 0) := by
      by_cases p1 : L.M * r + v < k.val * r + e₁
      · rw [if_pos p1, if_pos p1, neg_mul, map_neg, map_neg, map_neg, waveEv_d1d0_X1_mul]
        congr 1
        by_cases c1 : k.val + (L.M - b) ≤ (j.val + 1) + (L.M + τ₁)
        · rw [if_pos c1, if_pos c1, hθ1₀ β₁ hd0 he0]
        · rw [if_neg c1, if_neg c1, map_zero, map_zero]
      · rw [if_neg p1, if_neg p1]; simp
    rw [hA, hB0, hB1]
    ring
  have h := congrArg (fun x => waveEv (waveDer 1 (waveDer 0 x))) hcur
  simp only [map_sum, map_zero] at h
  refine Eq.trans ?_ h
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => (hsum j k).symm

end SkewRibbonRecognition.Comparison
