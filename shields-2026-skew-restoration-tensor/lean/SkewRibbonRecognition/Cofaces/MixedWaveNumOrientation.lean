-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedWaveNumOrientation.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedWaveNumOrientation.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedWaveNumOrientation.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedWaveOrientation
import SkewRibbonRecognition.Cofaces.MixedWaveNumEntries

/-!
# The mixed high-wave orientation at a numerator input

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-whole-gradient` for an outside
input of numerator kind: the ε-derivative at the base point of the keyed current of the whole mixed
chart with a numerator wave `ε z^{(M - a) r + p}` is the cutoff-`a` orientation.  The returned
coefficients are read against the shifted coordinate variation `∂_p Θ_β`, and the wave contributes
the row record `ℓ_c` at the phase `B₀(c) = β'` instead of a response `Θ_{β'}`.

* `inDer_landingBaseP_mixed`: the coordinate `p` moves the mixed numerator at `z^p` only.
* `mixed_wave_num_orientation`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Endpoints

variable {L : LandingData}

local notation "F" => CoordField (LandingCoords L)

attribute [local instance] Classical.propDecidable
noncomputable local instance (priority := 2000) oreAlgMWNO {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

theorem inDer_landingBaseP_mixed (s : ℕ) (hc : L.μ.case = .d) (p : OutsideP L.μ.E L.μ.width)
    (n : ℕ) :
    partialField (landingPC L p) ((landingBaseP L s).coeff n) = if n = p.val.toNat then 1 else 0 := by
  rw [landingBaseP_eq_mixed s (isMixed_of_d hc)]
  exact landingOutDer_neutralP p n

theorem waveDer_coeff_waveGK_tt (G₀ : F⟦X⟧) (e n : ℕ) :
    waveDer 0 (coeff n (waveGK G₀ true true e e)) = 0 := by
  rw [coeff_waveGK]
  simp [waveDer_C]

theorem mvSerDer_coeff_waveGK_tt (D : Derivation ℚ F F) (G₀ : F⟦X⟧) (e n : ℕ) :
    mvSerDer D (coeff n (waveGK G₀ true true e e)) = waveC (D (coeff n G₀)) := by
  rw [coeff_waveGK]
  have h := mvSerDer_C (σ := Fin 2) D (coeff n G₀)
  simp only [Bool.true_eq_false, false_and, if_false, add_zero]
  change _ = waveC (D (coeff n G₀))
  rw [show waveC (D (coeff n G₀)) = MvPowerSeries.C (D (coeff n G₀)) from rfl, ← h]
  rfl

theorem waveEv_waveDer_sum_X_num (Z : WaveRing F) :
    waveEv (waveDer 0 (∑ w : Fin 2, (MvPowerSeries.X w : WaveRing F) * Z)) = waveEv Z := by
  simp [Fin.sum_univ_two, Derivation.leibniz, waveDer_X, waveEv_X]

set_option maxHeartbeats 6400000 in
/-- **The mixed high-wave orientation at cutoff `a`, numerator input `p`.**  The ε-derivative at
the base point of the keyed current of the whole mixed chart with the numerator wave
`ε z^{(M - a) r + p}`. -/
theorem mixed_wave_num_orientation (hc : L.μ.case = .d) {s t r v : ℕ}
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (hr : (r : ℤ) = L.μ.period)
    (hv : (v : ℤ) = L.μ.width) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ) (σ : Fin k') (hσ : C₀ σ = s)
    (hBinj : Function.Injective B₀) (hCinj : Function.Injective C₀)
    (hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, (B₀ i : ℤ) = y)
    (hκ : ∀ y, y ∈ nativeCols L.μ (t : ℤ) ↔ ∃ j, (C₀ j : ℤ) = y)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (hcurE : CurrentEq L) (Q : ℕ) (hQ : (Q : ℤ) = L.Q)
    (hQM : (Q : ℤ) = L.M * r + L.δ) (hM : Mates L.E L.w L.Q) (β τ : ℕ) (hβ : β < r) (hτ : τ ≤ 1)
    (hQβ : Q + β = (L.M + τ) * r + s) (a : ℕ) (haM : a ≤ L.M) (p : OutsideP L.μ.E L.μ.width)
    (hok : MixedWaveOK L.M r v s t B₀ C₀ true ((L.M - a) * r + p.val.toNat))
    (β' τ' : ℕ) (hβ' : β' < r) (hQβ' : Q + β' = (L.M + τ') * r + p.val.toNat)
    (Ginv : PowerSeries (WaveRing F))
    (hGinv : Ginv * waveGK ((landingBaseG L s t : Polynomial F) : F⟦X⟧) true true
      ((L.M - a) * r + p.val.toNat) ((L.M - a) * r + p.val.toNat) = 1) :
    ∑ j : Fin L.M, ∑ k : Fin L.M, evalOne (landingEvMix L s)
        (absAdj (cellProfile L.V).2 ((j.val + 1 : ℕ) : ℤ) (k.val : ℤ) -
          absAdj (cellProfile L.V').2 ((j.val + 1 : ℕ) : ℤ) (k.val : ℤ)) *
      ((∑ ℓ ∈ (Finset.Icc 1 L.M).filter (fun ℓ => L.M < ℓ + k.val), landingR L ℓ *
          (if k.val + ℓ ≤ (j.val + 1) + (L.M + τ) then
            (if L.M - a ≤ (j.val + 1) + (L.M + τ) - (k.val + ℓ) then
              partialField (landingPC L p) (coeff ((j.val + 1) + (L.M + τ) - (k.val + ℓ) -
                (L.M - a)) (mixedTheta (alphabet (wholeH L s t)) r (fun b => (B₀ b : ℤ))
                  (fun c => (C₀ c : ℤ)) σ (β : ℤ))) else 0) else 0))
        + ∑ b : Fin k', if B₀ b = β' then
            (if L.M + τ' ≤ k.val + (L.M - a) ∧ k.val + (L.M - a) - (L.M + τ') ≤ j.val + 1 then
              coeff ((j.val + 1) - (k.val + (L.M - a) - (L.M + τ')))
                (mixedEll (alphabet (wholeH L s t)) r (fun b => (B₀ b : ℤ))
                  (fun c => (C₀ c : ℤ)) σ b) else 0) else 0) = 0 := by
  classical
  obtain ⟨hr1, hsp⟩ := period_span L.legal
  have hnar := L.legal.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨hB, hC, hCt, hBX, hBX1, hCY, hCY1, hrt⟩ := mixed_flags_of_lists hc hph hr hv B₀ C₀ hρ hκ
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases L.legal hc hph
  have hvr : v < r := by omega
  set e := (L.M - a) * r + p.val.toNat with he
  set Gp : F⟦X⟧ := ((landingBaseG L s t : Polynomial F) : F⟦X⟧) with hGp
  set Pp : F⟦X⟧ := ((landingBaseP L s : Polynomial F) : F⟦X⟧) with hPp
  set Pw := wavePK Pp true true e e with hPw
  set Gw := waveGK Gp true true e e with hGw
  set H : (WaveRing F)⟦X⟧ := Pw * Ginv with hHdef
  have hmapG := map_waveEv_GKinv Gp (landingBaseGinv s t) (landingBaseGinv_mul s t) true true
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
  have hEll : ∀ n (b : Fin k'), waveEv (coeff n (mixedEll (alphabet H) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ)) σ b)) = coeff n (mixedEll (alphabet (wholeH L s t)) r
        (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ b) := by
    intro n b
    have h1 := mixedEll_map (waveEv : WaveRing F →+* F) (alphabet H) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ)) σ hDu b
    rw [hmapA] at h1
    rw [h1, PowerSeries.coeff_map]
  set D := partialField (landingPC L p) with hDdef
  set g' : ℤ → WaveRing F := alphabet (kindS true Pw Ginv) with hg'
  have hGinv' : Ginv * Gw = 1 := hGinv
  have hPd : ∀ m, waveDer 0 (coeff m Pw) = if m = e then (if true then 1 else 0) else 0 :=
    fun m => by
      rw [hPw, coeff_wavePK]
      by_cases h : m = e <;> simp [waveDer_C, waveDer_X, h]
  have hGd : ∀ m, waveDer 0 (coeff m Gw) = if m = e then (if true then 0 else 1) else 0 :=
    fun m => by
      rw [hGw, waveDer_coeff_waveGK_tt]; simp
  have hP0d : ∀ m, D (coeff m Pp) = if m = p.val.toNat then 1 else 0 := fun m => by
    rw [hPp, Polynomial.coeff_coe]
    exact inDer_landingBaseP_mixed s hc p m
  have hG0d : ∀ m, D (coeff m Gp) = 0 := fun m => by
    rw [hGp, Polynomial.coeff_coe]
    have := inDer_baseGPoly (L := L) t (.inl p) m
    rw [landingBaseG_eq_mixed s t (isMixed_of_d hc), Polynomial.coeff_sub, map_sub,
      der_coeff_returnedShift L s (landingPC L p) (fun m h => by simp [landingPC] at h) m]
    simpa [inKind, inCoord, inPos] using this
  have hPd₀ : ∀ m, mvSerDer D (coeff m Pw) = if m = p.val.toNat then (if true then 1 else 0)
      else 0 := fun m => by
    rw [hPw, coeff_wavePK]
    simp only [true_and, mvSerDer_X, map_add]
    rw [show waveC (coeff m Pp) = MvPowerSeries.C (coeff m Pp) from rfl, mvSerDer_C, hP0d]
    split_ifs <;> simp [mvSerDer_X] <;> rfl
  have hGd₀ : ∀ m, mvSerDer D (coeff m Gw) = if m = p.val.toNat then (if true then 0 else 1)
      else 0 := fun m => by
    rw [hGw, mvSerDer_coeff_waveGK_tt, hG0d]
    simp [waveC]
  have hd : ∀ m, waveDer 0 (alphabet H m) = g' (m - (((L.M - a : ℕ) : ℤ) * r + p.val.toNat)) := by
    intro m
    rw [hHdef, hg']
    have := der_alphabet_of_serDer (waveDer 0) (Pw * Ginv) (kindS true Pw Ginv) e
      (serDer_kind (waveDer 0) true Pw Gw Ginv e hGinv' hPd hGd) m
    rw [this]
    congr 1
  have hd₀ : ∀ m, mvSerDer D (alphabet H m) = g' (m - (p.val.toNat : ℤ)) := by
    intro m
    rw [hHdef, hg']
    exact der_alphabet_of_serDer (mvSerDer D) (Pw * Ginv) (kindS true Pw Ginv) p.val.toNat
      (serDer_kind (mvSerDer D) true Pw Gw Ginv p.val.toNat hGinv' hPd₀ hGd₀) m
  have hder : ∀ n (b : ℕ), waveEv (waveDer 0 (coeff n (mixedTheta (alphabet H) r
      (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ (b : ℤ))))
      = if L.M - a ≤ n then D (coeff (n - (L.M - a)) (mixedTheta (alphabet (wholeH L s t)) r
        (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ (b : ℤ))) else 0 := by
    intro n b
    have hgneg : ∀ m, m < 0 → g' m = 0 := fun m hm => alphabet_neg _ hm
    have := coeff_serDer_mixedTheta_wave (waveDer 0) (mvSerDer D) (alphabet H) g' r (L.M - a)
      (p.val.toNat : ℤ) (b : ℤ) hgneg hd hd₀ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ
      (fun b' c' => by
        have := hB b'
        have : (0 : ℤ) ≤ (C₀ c' : ℤ) := by positivity
        have : (0 : ℤ) ≤ (p.val.toNat : ℤ) := by positivity
        omega)
      (fun b' => by
        have := hB b'
        have : (0 : ℤ) ≤ (b : ℤ) := by positivity
        have : (0 : ℤ) ≤ (p.val.toNat : ℤ) := by positivity
        omega) hDu n
    rw [this]
    split_ifs
    · rw [waveEv_mvSerDer, hΘ]
    · exact map_zero _
  have hcur := mixed_wave_whole_current hc hph hr hv B₀ C₀ σ hσ hBinj hCinj hρ hκ hlo hcurE Q hQ
    true true e e hok hok Ginv hGinv
  have hent : ∀ j k : Fin L.M, mixedActualCompress H L.M r v t B₀ C₀ σ
      (fun j : Fin L.M => j.val + 1) (fun k : Fin L.M => k.val) Q j k
      = (∑ ℓ ∈ (Finset.Icc 1 L.M).filter (fun ℓ => L.M < ℓ + k.val), waveC (landingR L ℓ) *
          (if k.val + ℓ ≤ (j.val + 1) + (L.M + τ) then coeff ((j.val + 1) + (L.M + τ) -
            (k.val + ℓ)) (mixedTheta (alphabet H) r (fun b => (B₀ b : ℤ))
              (fun c => (C₀ c : ℤ)) σ (β : ℤ)) else 0)) +
        ∑ w : Fin 2, (MvPowerSeries.X w : WaveRing F) * ∑ b : Fin k',
          if B₀ b = β' then
            (if L.M + τ' ≤ k.val + (L.M - a) ∧ k.val + (L.M - a) - (L.M + τ') ≤ j.val + 1 then
              coeff ((j.val + 1) - (k.val + (L.M - a) - (L.M + τ')))
                (mixedEll (alphabet H) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ b)
              else 0) else 0 := by
    intro j k
    exact mixed_wave_num_entries hc hph hr hv B₀ C₀ σ hσ hBinj hCinj hρ hκ hlo Q β τ hβ hτ hQβ hQM
      hM (fun j : Fin L.M => j.val + 1) (fun k : Fin L.M => k.val) (fun j => by omega)
      (fun x y h => Fin.ext h) (fun k => by have := k.2; omega) e hok Ginv hGinv (L.M - a)
      p.val.toNat β' τ' he (by omega) hβ' hQβ' k j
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
              partialField (landingPC L p) (coeff ((j.val + 1) + (L.M + τ) - (k.val + ℓ) -
                (L.M - a)) (mixedTheta (alphabet (wholeH L s t)) r (fun b => (B₀ b : ℤ))
                  (fun c => (C₀ c : ℤ)) σ (β : ℤ))) else 0) else 0))
        + ∑ b : Fin k', if B₀ b = β' then
            (if L.M + τ' ≤ k.val + (L.M - a) ∧ k.val + (L.M - a) - (L.M + τ') ≤ j.val + 1 then
              coeff ((j.val + 1) - (k.val + (L.M - a) - (L.M + τ')))
                (mixedEll (alphabet (wholeH L s t)) r (fun b => (B₀ b : ℤ))
                  (fun c => (C₀ c : ℤ)) σ b) else 0) else 0) := by
    intro j k
    rw [hent j k, waveEv_waveDer_C_mul]
    congr 1
    rw [map_add, map_add, waveEv_waveDer_sum_X_num]
    congr 1
    · rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [waveEv_waveDer_C_mul]
      congr 1
      by_cases c1 : k.val + ℓ ≤ (j.val + 1) + (L.M + τ)
      · rw [if_pos c1, if_pos c1, hder]
      · rw [if_neg c1, if_neg c1, map_zero, map_zero]
    · rw [map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases h1 : B₀ b = β'
      · simp only [h1, if_true]
        split_ifs
        · exact hEll _ _
        · exact map_zero _
      · simp [h1]
  have h := congrArg (fun x => waveEv (waveDer 0 x)) hcur
  simp only [map_sum, map_zero] at h
  refine Eq.trans ?_ h
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => (hsum j k).symm

end SkewRibbonRecognition.Comparison
