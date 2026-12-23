-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedWaveOrientation.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedWaveOrientation.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedWaveOrientation.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedWaveEntries
import SkewRibbonRecognition.Cofaces.MixedThetaPulse
import SkewRibbonRecognition.Cofaces.MixedThetaMap
import SkewRibbonRecognition.Comparison.LandingMixed4Currents
import SkewRibbonRecognition.Comparison.LandingWave2Cross

/-!
# The mixed high-wave orientation

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-whole-gradient`: "the second line
is one actual high-wave derivative of the first, including the inverse variation against its old
crossing".  The ε-derivative at the base point of the keyed current of the whole mixed chart with
a denominator wave `ε z^{(M - a) r + g}` is the cutoff-`a` orientation: the returned coefficients
read against the shifted coordinate variation `∂_g Θ_β`, minus the response `Θ_{β'}` of the wave
for each column beyond the source.

* `inDer_landingBaseG_mixed`: the coordinate `g` moves the mixed denominator at `z^g` only.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Endpoints

variable {L : LandingData}

local notation "F" => CoordField (LandingCoords L)

attribute [local instance] Classical.propDecidable
noncomputable local instance (priority := 2000) oreAlgMWO {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

theorem inDer_landingBaseG_mixed (s t : ℕ) (hc : L.μ.case = .d) (g : OutsideG L.μ.E L.μ.width)
    (n : ℕ) :
    partialField (landingGC L g) ((landingBaseG L s t).coeff n) = if n = g.val.toNat then 1 else 0 := by
  classical
  have h1 := inDer_baseGPoly (L := L) t (.inr g) n
  rw [show inCoord L (.inr g) = landingGC L g from rfl] at h1
  rw [landingBaseG_eq_mixed s t (isMixed_of_d hc), Polynomial.coeff_sub, map_sub, h1,
    der_coeff_returnedShift L s (landingGC L g) (fun m h => by simp [landingGC] at h) n]
  simp [inPos, inKind]

theorem waveDer_coeff_waveGK_ff (G₀ : F⟦X⟧) (e e' n : ℕ) :
    waveDer 0 (coeff n (waveGK G₀ false false e e')) = if n = e then 1 else 0 := by
  rw [coeff_waveGK]
  simp only [true_and, map_add, waveDer_C, zero_add]
  split_ifs <;> simp_all [waveDer_X]

theorem mvSerDer_coeff_waveGK_ff (D : Derivation ℚ F F) (G₀ : F⟦X⟧) (e e' n : ℕ) :
    mvSerDer D (coeff n (waveGK G₀ false false e e')) = waveC (D (coeff n G₀)) := by
  rw [coeff_waveGK]
  have h := mvSerDer_C (σ := Fin 2) D (coeff n G₀)
  simp only [true_and, map_add]
  change _ = waveC (D (coeff n G₀))
  rw [show waveC (D (coeff n G₀)) = MvPowerSeries.C (D (coeff n G₀)) from rfl, ← h]
  split_ifs <;> simp [mvSerDer_X] <;> rfl

theorem waveEv_waveDer_C_mul (c : F) (y : WaveRing F) :
    waveEv (waveDer 0 (waveC c * y)) = c * waveEv (waveDer 0 y) := by
  rw [Derivation.leibniz, waveDer_C, smul_zero, add_zero, smul_eq_mul, map_mul, waveEv_C]

theorem waveEv_waveDer_sum_X (Z : WaveRing F) (P : Prop) [Decidable P] :
    waveEv (waveDer 0 (∑ w ∈ (Finset.univ : Finset (Fin 2)).filter (fun _ => P),
      (-(MvPowerSeries.X w : WaveRing F)) * Z)) = if P then -waveEv Z else 0 := by
  by_cases hP : P
  · simp [hP, Fin.sum_univ_two, Derivation.leibniz, waveDer_X, waveEv_X]
  · simp [hP]

set_option maxHeartbeats 6400000 in
/-- **The mixed high-wave orientation at cutoff `a`, denominator input `g`.**  The ε-derivative at
the base point of the keyed current of the whole mixed chart with the denominator wave
`ε z^{(M - a) r + g}`.  The hypothesis `hwave` says that every column beyond the source also lies
beyond the fixed block of the wave residual; it is automatic when `τ' = 0`. -/
theorem mixed_wave_den_orientation (hc : L.μ.case = .d) {s t r v : ℕ}
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (hr : (r : ℤ) = L.μ.period)
    (hv : (v : ℤ) = L.μ.width) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ) (σ : Fin k') (hσ : C₀ σ = s)
    (hBinj : Function.Injective B₀) (hCinj : Function.Injective C₀)
    (hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, (B₀ i : ℤ) = y)
    (hκ : ∀ y, y ∈ nativeCols L.μ (t : ℤ) ↔ ∃ j, (C₀ j : ℤ) = y)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (hcurE : CurrentEq L) (Q : ℕ) (hQ : (Q : ℤ) = L.Q)
    (hQM : (Q : ℤ) = L.M * r + L.δ) (hM : Mates L.E L.w L.Q) (β τ : ℕ) (hβ : β < r) (hτ : τ ≤ 1)
    (hQβ : Q + β = (L.M + τ) * r + s) (a : ℕ) (haM : a ≤ L.M) (g : OutsideG L.μ.E L.μ.width)
    (hok : MixedWaveOK L.M r v s t B₀ C₀ false ((L.M - a) * r + g.val.toNat))
    (β' τ' : ℕ) (hβ' : β' < r) (hτ' : τ' ≤ 1) (hQβ' : Q + β' = (L.M + τ') * r + g.val.toNat)
    (hwave : ∀ k : Fin L.M, L.M * r + v < k.val * r + ((L.M - a) * r + g.val.toNat) →
      L.M + τ' ≤ (L.M - a) + k.val)
    (Ginv : PowerSeries (WaveRing F))
    (hGinv : Ginv * waveGK ((landingBaseG L s t : Polynomial F) : F⟦X⟧) false false
      ((L.M - a) * r + g.val.toNat) ((L.M - a) * r + g.val.toNat) = 1) :
    ∑ j : Fin L.M, ∑ k : Fin L.M, evalOne (landingEvMix L s)
        (absAdj (cellProfile L.V).2 ((j.val + 1 : ℕ) : ℤ) (k.val : ℤ) -
          absAdj (cellProfile L.V').2 ((j.val + 1 : ℕ) : ℤ) (k.val : ℤ)) *
      ((∑ ℓ ∈ (Finset.Icc 1 L.M).filter (fun ℓ => L.M < ℓ + k.val), landingR L ℓ *
          (if k.val + ℓ ≤ (j.val + 1) + (L.M + τ) then
            (if L.M - a ≤ (j.val + 1) + (L.M + τ) - (k.val + ℓ) then
              partialField (landingGC L g) (coeff ((j.val + 1) + (L.M + τ) - (k.val + ℓ) -
                (L.M - a)) (mixedTheta (alphabet (wholeH L s t)) r (fun b => (B₀ b : ℤ))
                  (fun c => (C₀ c : ℤ)) σ (β : ℤ))) else 0) else 0))
        - (if L.M * r + v < k.val * r + ((L.M - a) * r + g.val.toNat) then
            (if k.val + (L.M - a) ≤ (j.val + 1) + (L.M + τ') then
              coeff ((j.val + 1) + (L.M + τ') - (k.val + (L.M - a)))
                (mixedTheta (alphabet (wholeH L s t)) r (fun b => (B₀ b : ℤ))
                  (fun c => (C₀ c : ℤ)) σ (β' : ℤ)) else 0) else 0)) = 0 := by
  classical
  obtain ⟨hr1, hsp⟩ := period_span L.legal
  have hnar := L.legal.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨hB, hC, hCt, hBX, hBX1, hCY, hCY1, hrt⟩ := mixed_flags_of_lists hc hph hr hv B₀ C₀ hρ hκ
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases L.legal hc hph
  have hvr : v < r := by omega
  set e := (L.M - a) * r + g.val.toNat with he
  set Gp : F⟦X⟧ := ((landingBaseG L s t : Polynomial F) : F⟦X⟧) with hGp
  set Pp : F⟦X⟧ := ((landingBaseP L s : Polynomial F) : F⟦X⟧) with hPp
  set Pw := wavePK Pp false false e e with hPw
  set Gw := waveGK Gp false false e e with hGw
  set H : (WaveRing F)⟦X⟧ := Pw * Ginv with hHdef
  have hmapG := map_waveEv_GKinv Gp (landingBaseGinv s t) (landingBaseGinv_mul s t) false false
    e e Ginv hGinv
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
  have hΘ : ∀ n (b : ℤ), waveEv (coeff n (mixedTheta (alphabet H) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ)) σ b)) = coeff n (mixedTheta (alphabet (wholeH L s t)) r
        (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ b) := by
    intro n b
    have h1 := mixedTheta_map (waveEv : WaveRing F →+* F) (alphabet H) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ)) σ hDu b
    have h2 : (fun m => waveEv (alphabet H m)) = alphabet (wholeH L s t) := by
      funext m'
      rw [← hφH]
      exact (alphabet_map waveEv H m').symm
    rw [h2] at h1
    rw [h1, PowerSeries.coeff_map]
  -- the variation of the wave chart's alphabet
  set D := partialField (landingGC L g) with hDdef
  set g' : ℤ → WaveRing F := alphabet (kindS false Pw Ginv) with hg'
  have hGinv' : Ginv * Gw = 1 := hGinv
  have hPd : ∀ m, waveDer 0 (coeff m Pw) = if m = e then (if false then 1 else 0) else 0 :=
    fun m => by
      rw [hPw, coeff_wavePK]; simp [waveDer_C]
  have hGd : ∀ m, waveDer 0 (coeff m Gw) = if m = e then (if false then 0 else 1) else 0 :=
    fun m => by
      rw [hGw, waveDer_coeff_waveGK_ff]; simp
  have hP0d : ∀ m, D (coeff m Pp) = 0 := fun m => by
    rw [hPp, Polynomial.coeff_coe]
    exact der_coeff_landingBaseP s (landingGC L g) (fun k h => by simp [landingGC] at h)
      (fun p h => by simp [landingGC, landingPC] at h) (fun m h => by simp [landingGC] at h) m
  have hG0d : ∀ m, D (coeff m Gp) = if m = g.val.toNat then 1 else 0 := fun m => by
    rw [hGp, Polynomial.coeff_coe]
    exact inDer_landingBaseG_mixed s t hc g m
  have hPd₀ : ∀ m, mvSerDer D (coeff m Pw) = if m = g.val.toNat then (if false then 1 else 0)
      else 0 := fun m => by
    rw [hPw, coeff_wavePK]
    simp only [Bool.false_eq_true, false_and, ite_false, add_zero]
    rw [show waveC (coeff m Pp) = MvPowerSeries.C (coeff m Pp) from rfl, mvSerDer_C, hP0d]
    simp
  have hGd₀ : ∀ m, mvSerDer D (coeff m Gw) = if m = g.val.toNat then (if false then 0 else 1)
      else 0 := fun m => by
    rw [hGw, mvSerDer_coeff_waveGK_ff, hG0d]
    simp only [Bool.false_eq_true, ite_false]
    split_ifs <;> simp [waveC]
  have hd : ∀ m, waveDer 0 (alphabet H m) = g' (m - (((L.M - a : ℕ) : ℤ) * r + g.val.toNat)) := by
    intro m
    rw [hHdef, hg']
    have := der_alphabet_of_serDer (waveDer 0) (Pw * Ginv) (kindS false Pw Ginv) e
      (serDer_kind (waveDer 0) false Pw Gw Ginv e hGinv' hPd hGd) m
    rw [this]
    congr 1
  have hd₀ : ∀ m, mvSerDer D (alphabet H m) = g' (m - (g.val.toNat : ℤ)) := by
    intro m
    rw [hHdef, hg']
    exact der_alphabet_of_serDer (mvSerDer D) (Pw * Ginv) (kindS false Pw Ginv) g.val.toNat
      (serDer_kind (mvSerDer D) false Pw Gw Ginv g.val.toNat hGinv' hPd₀ hGd₀) m
  have hder : ∀ n (b : ℕ), waveEv (waveDer 0 (coeff n (mixedTheta (alphabet H) r
      (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ (b : ℤ))))
      = if L.M - a ≤ n then D (coeff (n - (L.M - a)) (mixedTheta (alphabet (wholeH L s t)) r
        (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ (b : ℤ))) else 0 := by
    intro n b
    have hgneg : ∀ m, m < 0 → g' m = 0 := fun m hm => alphabet_neg _ hm
    have := coeff_serDer_mixedTheta_wave (waveDer 0) (mvSerDer D) (alphabet H) g' r (L.M - a)
      (g.val.toNat : ℤ) (b : ℤ) hgneg hd hd₀ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ
      (fun b' c' => by
        have := hB b'
        have : (0 : ℤ) ≤ (C₀ c' : ℤ) := by positivity
        have : (0 : ℤ) ≤ (g.val.toNat : ℤ) := by positivity
        omega)
      (fun b' => by
        have := hB b'
        have : (0 : ℤ) ≤ (b : ℤ) := by positivity
        have : (0 : ℤ) ≤ (g.val.toNat : ℤ) := by positivity
        omega) hDu n
    rw [this]
    split_ifs
    · rw [waveEv_mvSerDer, hΘ]
    · exact map_zero _
  have hcur := mixed_wave_whole_current hc hph hr hv B₀ C₀ σ hσ hBinj hCinj hρ hκ hlo hcurE Q hQ
    false false e e hok hok Ginv hGinv
  have hent : ∀ j k : Fin L.M, mixedActualCompress H L.M r v t B₀ C₀ σ
      (fun j : Fin L.M => j.val + 1) (fun k : Fin L.M => k.val) Q j k
      = (∑ ℓ ∈ (Finset.Icc 1 L.M).filter (fun ℓ => L.M < ℓ + k.val), waveC (landingR L ℓ) *
          (if k.val + ℓ ≤ (j.val + 1) + (L.M + τ) then coeff ((j.val + 1) + (L.M + τ) -
            (k.val + ℓ)) (mixedTheta (alphabet H) r (fun b => (B₀ b : ℤ))
              (fun c => (C₀ c : ℤ)) σ (β : ℤ)) else 0)) +
        ∑ w ∈ (Finset.univ : Finset (Fin 2)).filter (fun _ => L.M * r + v < k.val * r + e),
          (-(MvPowerSeries.X w : WaveRing F)) *
          (if k.val + (L.M - a) ≤ (j.val + 1) + (L.M + τ') then
            coeff ((j.val + 1) + (L.M + τ') - (k.val + (L.M - a)))
              (mixedTheta (alphabet H) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ
                (β' : ℤ)) else 0) := by
    intro j k
    exact mixed_wave_entries hc hph hr hv B₀ C₀ σ hσ hBinj hCinj hρ hκ hlo Q β τ hβ hτ hQβ hQM hM
      (fun j : Fin L.M => j.val + 1) (fun k : Fin L.M => k.val) (fun j => by omega)
      (fun x y h => Fin.ext h) (fun k => by have := k.2; omega) (fun _ => e) (fun _ => hok) Ginv
      hGinv ((Finset.univ : Finset (Fin 2)).filter (fun _ => L.M * r + v < k.val * r + e))
      (fun _ => L.M - a) (fun _ => g.val.toNat) (fun _ => β') (fun _ => τ')
      (fun w => by simp only [he]) (fun _ => hβ') (fun _ => hτ') (fun _ => hQβ') k j
      (fun w => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (fun w hw => hwave k (by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hw))
  have hsum : ∀ j k : Fin L.M, waveEv (waveDer 0 (waveC (evalOne (landingEvMix L s)
        (absAdj (cellProfile L.V).2 ((j.val + 1 : ℕ) : ℤ) (k.val : ℤ) -
          absAdj (cellProfile L.V').2 ((j.val + 1 : ℕ) : ℤ) (k.val : ℤ))) *
      mixedActualCompress H L.M r v t B₀ C₀ σ (fun j : Fin L.M => j.val + 1)
        (fun k : Fin L.M => k.val) Q j k))
      = evalOne (landingEvMix L s)
        (absAdj (cellProfile L.V).2 ((j.val + 1 : ℕ) : ℤ) (k.val : ℤ) -
          absAdj (cellProfile L.V').2 ((j.val + 1 : ℕ) : ℤ) (k.val : ℤ)) *
      ((∑ ℓ ∈ (Finset.Icc 1 L.M).filter (fun ℓ => L.M < ℓ + k.val), landingR L ℓ *
          (if k.val + ℓ ≤ (j.val + 1) + (L.M + τ) then
            (if L.M - a ≤ (j.val + 1) + (L.M + τ) - (k.val + ℓ) then
              partialField (landingGC L g) (coeff ((j.val + 1) + (L.M + τ) - (k.val + ℓ) -
                (L.M - a)) (mixedTheta (alphabet (wholeH L s t)) r (fun b => (B₀ b : ℤ))
                  (fun c => (C₀ c : ℤ)) σ (β : ℤ))) else 0) else 0))
        - (if L.M * r + v < k.val * r + ((L.M - a) * r + g.val.toNat) then
            (if k.val + (L.M - a) ≤ (j.val + 1) + (L.M + τ') then
              coeff ((j.val + 1) + (L.M + τ') - (k.val + (L.M - a)))
                (mixedTheta (alphabet (wholeH L s t)) r (fun b => (B₀ b : ℤ))
                  (fun c => (C₀ c : ℤ)) σ (β' : ℤ)) else 0) else 0)) := by
    intro j k
    rw [hent j k, waveEv_waveDer_C_mul]
    congr 1
    rw [map_add, map_add]
    have h1 : waveEv (waveDer 0 (∑ ℓ ∈ (Finset.Icc 1 L.M).filter (fun ℓ => L.M < ℓ + k.val),
        waveC (landingR L ℓ) *
          (if k.val + ℓ ≤ (j.val + 1) + (L.M + τ) then coeff ((j.val + 1) + (L.M + τ) -
            (k.val + ℓ)) (mixedTheta (alphabet H) r (fun b => (B₀ b : ℤ))
              (fun c => (C₀ c : ℤ)) σ (β : ℤ)) else 0)))
        = ∑ ℓ ∈ (Finset.Icc 1 L.M).filter (fun ℓ => L.M < ℓ + k.val), landingR L ℓ *
          (if k.val + ℓ ≤ (j.val + 1) + (L.M + τ) then
            (if L.M - a ≤ (j.val + 1) + (L.M + τ) - (k.val + ℓ) then
              partialField (landingGC L g) (coeff ((j.val + 1) + (L.M + τ) - (k.val + ℓ) -
                (L.M - a)) (mixedTheta (alphabet (wholeH L s t)) r (fun b => (B₀ b : ℤ))
                  (fun c => (C₀ c : ℤ)) σ (β : ℤ))) else 0) else 0) := by
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [waveEv_waveDer_C_mul]
      congr 1
      by_cases c1 : k.val + ℓ ≤ (j.val + 1) + (L.M + τ)
      · rw [if_pos c1, if_pos c1, hder]
      · rw [if_neg c1, if_neg c1, map_zero, map_zero]
    rw [h1, waveEv_waveDer_sum_X]
    by_cases hP : L.M * r + v < k.val * r + e
    · have hP2 : L.M * r + v < k.val * r + ((L.M - a) * r + g.val.toNat) := hP
      by_cases c2 : k.val + (L.M - a) ≤ (j.val + 1) + (L.M + τ')
      · simp only [hP, hP2, c2, if_true, hΘ]; ring
      · simp only [hP, hP2, c2, if_true, if_false, map_zero]; ring
    · have hP2 : ¬ L.M * r + v < k.val * r + ((L.M - a) * r + g.val.toNat) := hP
      simp only [hP, hP2, if_false]; ring
  have h := congrArg (fun x => waveEv (waveDer 0 x)) hcur
  simp only [map_sum, map_zero] at h
  refine Eq.trans ?_ h
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => (hsum j k).symm
