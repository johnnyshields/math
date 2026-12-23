-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedOrientationE2.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedOrientationE2.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedOrientationE2.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedOrientationE1
import SkewRibbonRecognition.Cofaces.MixedWaveOrientation2

/-!
# The second-derivative cutoff identity of the mixed finite block, without the half-turn

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers` ("the genuine second
derivative at cutoffs `a`, `b`"): the second orientation `mixed_wave_den_orientation2` in the
array form `respPart + respPart + orientationSum = 0`, with the second coordinate variation
`T₂ = ∂_{g₁} ∂_{g₀} [u^{n - (M-a) - (M-b)}] Θ_β` as the baseline and the first variation of the
other wave's response as the two response parts.  No `HalfTurnPair`.

* `mixedRespDer`, `mixed_respOrientation2_den`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Endpoints

variable {L : LandingData}

local notation "F" => CoordField (LandingCoords L)

attribute [local instance] Classical.propDecidable
noncomputable local instance (priority := 2000) oreAlgMOE2 {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

/-- The first variation of a wave response: `D [u^{n + τ' - c}] Θ_{β'}`, and `0` below. -/
noncomputable def mixedRespDer (L : LandingData) (s t r : ℕ) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ)
    (σ : Fin k') (D : Derivation ℚ (CoordField (LandingCoords L)) (CoordField (LandingCoords L)))
    (β' τ' c : ℕ) (n : ℤ) : CoordField (LandingCoords L) :=
  if (c : ℤ) ≤ n + τ' then D (coeff ((n + τ').toNat - c) (mixedTheta (alphabet (wholeH L s t)) r
    (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ (β' : ℤ))) else 0

set_option maxHeartbeats 12800000 in
/-- **The second-derivative cutoff identity, two denominator inputs.** -/
theorem mixed_respOrientation2_den (hM : Mates L.E L.w L.Q) (hcurE : CurrentEq L)
    (hc : L.μ.case = .d) {s t : ℕ} (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
    (σ : Fin (landingRows L).card) (hσ : natColsMix L s t σ = s) {r v : ℕ}
    (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width) (Q β τ : ℕ) (hQ : (Q : ℤ) = L.Q)
    (hβ : β < r) (hτ : τ ≤ 1) (hQβ : Q + β = (L.M + τ) * r + s) (a b : ℕ) (haM : a ≤ L.M)
    (hbM : b ≤ L.M) (g₀ g₁ : OutsideG L.μ.E L.μ.width)
    (hgv₀ : v < g₀.val.toNat) (hgr₀ : g₀.val.toNat < r + v)
    (hgv₁ : v < g₁.val.toNat) (hgr₁ : g₁.val.toNat < r + v)
    (hok₀ : MixedWaveOK L.M r v s t (natRows L) (natColsMix L s t) false
      ((L.M - a) * r + g₀.val.toNat))
    (hok₁ : MixedWaveOK L.M r v s t (natRows L) (natColsMix L s t) false
      ((L.M - b) * r + g₁.val.toNat))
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
    respPart (mixedArray L s)
        (fun n : ℤ => -mixedRespDer L s t r (natRows L) (natColsMix L s t) σ
          (partialField (landingGC L g₁)) β₀ τ₀ (L.M - b) n) L.M a +
      respPart (mixedArray L s)
        (fun n : ℤ => -mixedRespDer L s t r (natRows L) (natColsMix L s t) σ
          (partialField (landingGC L g₀)) β₁ τ₁ (L.M - a) n) L.M b +
      orientationSum (mixedArray L s) (landingR L)
        (fun n => if (L.M - a) + (L.M - b) ≤ n then
          partialField (landingGC L g₁) (partialField (landingGC L g₀)
            (coeff (n - ((L.M - a) + (L.M - b)))
              (mixedTheta (alphabet (wholeH L s t)) r (fun b => ((natRows L b : ℕ) : ℤ))
                (fun c => ((natColsMix L s t c : ℕ) : ℤ)) σ (β : ℤ)))) else 0) L.M τ false
      = 0 := by
  classical
  obtain ⟨hr1, hsp⟩ := period_span L.legal
  have nl := mixedListFacts hc hph
  have hlo : ∀ b, natRows L b ≤ v ↔ natColsMix L s t b ≤ v := fun b => by
    have := nl.hlo b; omega
  have hQM : (Q : ℤ) = L.M * r + L.δ := by
    have hN' : (span L.E : ℤ) = (span L.V : ℤ) * L.μ.period + L.μ.width :=
      MarkedInner.span_compose L.connV L.legal
    have : L.Q = (span L.E : ℤ) - L.w := rfl
    have hMM : (L.M : ℤ) = span L.V := rfl
    have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
    rw [hQ, this, hN', hMM.symm, hδ, hr]; ring
  have h1 := mixed_wave_den_orientation2 hc hph hr hv (natRows L) (natColsMix L s t) σ hσ
    nl.hBinj nl.hCinj nl.hρ nl.hκ hlo hcurE Q hQ hQM hM β τ hβ hτ hQβ a b haM hbM g₀ g₁ hok₀ hok₁
    β₀ τ₀ β₁ τ₁ hβ₀ hτ₀ hβ₁ hτ₁ hQβ₀ hQβ₁ hwave₀ hwave₁ Ginv hGinv
  set D₀ := partialField (landingGC L g₀) with hD₀
  set D₁ := partialField (landingGC L g₁) with hD₁
  set θβ := mixedTheta (alphabet (wholeH L s t)) r (fun b => ((natRows L b : ℕ) : ℤ))
    (fun c => ((natColsMix L s t c : ℕ) : ℤ)) σ (β : ℤ) with hθβ
  set T : ℕ → F := fun n => if (L.M - a) + (L.M - b) ≤ n then
    D₁ (D₀ (coeff (n - ((L.M - a) + (L.M - b))) θβ)) else 0 with hT
  have hbeyond : ∀ (c g : ℕ) (hgv : v < g) (hgr : g < r + v) (hcM : c ≤ L.M) (k : ℕ), k < L.M →
      (L.M * r + v < k * r + ((L.M - c) * r + g) ↔ c ≤ k) := by
    intro c g hgv hgr hcM k hk
    constructor
    · intro h
      by_contra hna
      have h1 : (k + (L.M - c) + 1) * r ≤ L.M * r := Nat.mul_le_mul_right r (by omega)
      rw [add_mul, add_mul, one_mul] at h1
      omega
    · intro h
      have h1 : L.M * r ≤ (k + (L.M - c)) * r := Nat.mul_le_mul_right r (by omega)
      rw [add_mul] at h1
      omega
  have hresp : ∀ (c₁ c₂ g : ℕ) (hgv : v < g) (hgr : g < r + v) (hcM : c₁ ≤ L.M) (D : Derivation ℚ F F)
      (β' τ' : ℕ) (j k : ℕ) (hk : k < L.M),
      (if L.M * r + v < k * r + ((L.M - c₁) * r + g) then
        (if k + (L.M - c₁) ≤ j + (L.M + τ') then
          (if L.M - c₂ ≤ j + (L.M + τ') - (k + (L.M - c₁)) then
            D (coeff (j + (L.M + τ') - (k + (L.M - c₁)) - (L.M - c₂)) (mixedTheta
              (alphabet (wholeH L s t)) r (fun b => ((natRows L b : ℕ) : ℤ)) (fun c => ((natColsMix L s t c : ℕ) : ℤ)) σ
              (β' : ℤ))) else 0) else 0) else 0)
      = (if c₁ ≤ k then mixedRespDer L s t r (natRows L) (natColsMix L s t) σ D β' τ' (L.M - c₂)
          ((j : ℤ) + c₁ - k) else 0) := by
    intro c₁ c₂ g hgv hgr hcM D β' τ' j k hk
    by_cases hc1 : c₁ ≤ k
    · rw [if_pos ((hbeyond c₁ g hgv hgr hcM k hk).mpr hc1), if_pos hc1]
      unfold mixedRespDer
      by_cases c2 : k + (L.M - c₁) ≤ j + (L.M + τ')
      · by_cases c3 : L.M - c₂ ≤ j + (L.M + τ') - (k + (L.M - c₁))
        · have c3' : ((L.M - c₂ : ℕ) : ℤ) ≤ ((j : ℤ) + c₁ - k) + τ' := by omega
          rw [if_pos c2, if_pos c3, if_pos c3']
          have e1 : j + (L.M + τ') - (k + (L.M - c₁)) = ((j : ℤ) + c₁ - k + τ').toNat := by
            omega
          rw [e1]
        · have c3' : ¬ ((L.M - c₂ : ℕ) : ℤ) ≤ ((j : ℤ) + c₁ - k) + τ' := by omega
          rw [if_pos c2, if_neg c3, if_neg c3']
      · have c3' : ¬ ((L.M - c₂ : ℕ) : ℤ) ≤ ((j : ℤ) + c₁ - k) + τ' := by omega
        rw [if_neg c2, if_neg c3']
    · rw [if_neg (fun h => hc1 ((hbeyond c₁ g hgv hgr hcM k hk).mp h)), if_neg hc1]
  have hr0 := hresp a b g₀.val.toNat hgv₀ hgr₀ haM D₁ β₀ τ₀
  have hr1' := hresp b a g₁.val.toNat hgv₁ hgr₁ hbM D₀ β₁ τ₁
  have h2 : ∑ j ∈ Finset.Icc 1 L.M, ∑ k ∈ Finset.range L.M, mixedArray L s j k *
      (((∑ ℓ ∈ (Finset.Icc 1 L.M).filter (fun ℓ => L.M < ℓ + k), landingR L ℓ *
          (if ℓ + k ≤ j + L.M + τ then T (j + L.M + τ - (ℓ + k)) else 0))
        - (if a ≤ k then mixedRespDer L s t r (natRows L) (natColsMix L s t) σ D₁ β₀ τ₀
            (L.M - b) ((j : ℤ) + a - k) else 0))
        - (if b ≤ k then mixedRespDer L s t r (natRows L) (natColsMix L s t) σ D₀ β₁ τ₁
            (L.M - a) ((j : ℤ) + b - k) else 0)) = 0 := by
    refine Eq.trans ?_ h1
    rw [← sum_fin_ranges L.M (fun j k => mixedArray L s j k *
      (((∑ ℓ ∈ (Finset.Icc 1 L.M).filter (fun ℓ => L.M < ℓ + k), landingR L ℓ *
          (if ℓ + k ≤ j + L.M + τ then T (j + L.M + τ - (ℓ + k)) else 0))
        - (if a ≤ k then mixedRespDer L s t r (natRows L) (natColsMix L s t) σ D₁ β₀ τ₀
            (L.M - b) ((j : ℤ) + a - k) else 0))
        - (if b ≤ k then mixedRespDer L s t r (natRows L) (natColsMix L s t) σ D₀ β₁ τ₁
            (L.M - a) ((j : ℤ) + b - k) else 0)))]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    have hk := k.2
    simp only [mixedArray]
    congr 1
    rw [← hr0 (j.val + 1) k.val hk, ← hr1' (j.val + 1) k.val hk]
    congr 1
    refine sub_left_inj.mpr ?_
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    congr 1
    by_cases c1 : ℓ + k.val ≤ j.val + 1 + L.M + τ
    · have c1' : k.val + ℓ ≤ (j.val + 1) + (L.M + τ) := by omega
      rw [if_pos c1, if_pos c1']
      have e1 : j.val + 1 + L.M + τ - (ℓ + k.val) = (j.val + 1) + (L.M + τ) - (k.val + ℓ) := by
        omega
      rw [e1]
    · rw [if_neg c1, if_neg (by omega)]
  have hs : (cellProfile L.V).2.schur = (cellProfile L.V').2.schur := by
    have := L.schur_eq
    rwa [cellSchur_of_isConnectedSkew L.connV, cellSchur_of_isConnectedSkew L.connV'] at this
  obtain ⟨hcol, hrow⟩ := dup_relations_of_coequal (evalOne (landingEvMix L s)) (cellProfile L.V).2
    (cellProfile L.V').2 hs L.M (span_profile_xi L) (span_profile_xi' L) (landingR L)
    (fun ℓ hℓ => evalOne_coherentLetter_mix L s ℓ hℓ)
  have hrow' : ∀ j ∈ Finset.Icc 1 L.M, ∑ k ∈ Finset.range L.M,
      mixedArray L s j k * landingR L (L.M - k) = 0 := by
    intro j hj
    rw [← hrow j hj]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    have h1 : (1 : ℤ) ≤ (L.M : ℤ) - k := by omega
    have h2 : (((L.M : ℤ) - k).toNat : ℕ) = L.M - k := by omega
    simp only [mixedArray, h1, if_true, h2]
  rw [← mixedOrientationSum_eq _ _ _ _ _ hτ hrow']
  refine Eq.trans ?_ h2
  unfold mixedOrientationSum respPart
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [mixedRespDer]
  split_ifs <;> ring

/-- **The baseline dies by order.**  If the baseline series vanishes in degrees `≤ M`, the
baseline orientation sum vanishes: its indices are `j + M + τ - (ℓ + k) ≤ j ≤ M`. -/
theorem orientationSum_eq_zero_of_low {K : Type*} [CommRing K] (a : ℕ → ℕ → K) (R T : ℕ → K)
    (M τ : ℕ) (hT : ∀ n ≤ M, T n = 0) : orientationSum a R T M τ false = 0 := by
  unfold orientationSum
  refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun k _ => ?_
  have hjM := (Finset.mem_Icc.mp hj).2
  rw [Finset.sum_eq_zero, mul_zero]
  intro ℓ _
  by_cases h : ℓ + k ≤ j + M + τ ∧ (false = false → M + τ ≤ ℓ + k) ∧ (false = true → j + τ ≤ ℓ)
  · rw [if_pos h, hT _ (by have := h.2.1 rfl; omega), mul_zero]
  · rw [if_neg h, mul_zero]

/-- **The second-derivative baseline of `mixed_respOrientation2_den` vanishes when the two cutoffs
exceed the span**: `(M - a) + (M - b) > M`. -/
theorem mixed_respOrientation2_baseline_zero (A : ℕ → ℕ → F) (R : ℕ → F) (M τ c : ℕ)
    (hc : M < c) (T₂ : ℕ → F) :
    orientationSum A R (fun n => if c ≤ n then T₂ n else 0) M τ false = 0 :=
  orientationSum_eq_zero_of_low A R _ M τ fun n hn => by rw [if_neg (by omega)]

set_option maxHeartbeats 12800000 in
/-- **Both response parts sum to zero when the two cutoffs exceed the span.** -/
theorem mixed_respParts_zero_den (hM : Mates L.E L.w L.Q) (hcurE : CurrentEq L)
    (hc : L.μ.case = .d) {s t : ℕ} (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
    (σ : Fin (landingRows L).card) (hσ : natColsMix L s t σ = s) {r v : ℕ}
    (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width) (Q β τ : ℕ) (hQ : (Q : ℤ) = L.Q)
    (hβ : β < r) (hτ : τ ≤ 1) (hQβ : Q + β = (L.M + τ) * r + s) (a b : ℕ) (haM : a ≤ L.M)
    (hbM : b ≤ L.M) (g₀ g₁ : OutsideG L.μ.E L.μ.width)
    (hgv₀ : v < g₀.val.toNat) (hgr₀ : g₀.val.toNat < r)
    (hgv₁ : v < g₁.val.toNat) (hgr₁ : g₁.val.toNat < r)
    (hok₀ : MixedWaveOK L.M r v s t (natRows L) (natColsMix L s t) false
      ((L.M - a) * r + g₀.val.toNat))
    (hok₁ : MixedWaveOK L.M r v s t (natRows L) (natColsMix L s t) false
      ((L.M - b) * r + g₁.val.toNat))
    (β₀ τ₀ β₁ τ₁ : ℕ) (hβ₀ : β₀ < r) (hτ₀ : τ₀ ≤ 1) (hβ₁ : β₁ < r) (hτ₁ : τ₁ ≤ 1)
    (hQβ₀ : Q + β₀ = (L.M + τ₀) * r + g₀.val.toNat)
    (hQβ₁ : Q + β₁ = (L.M + τ₁) * r + g₁.val.toNat)
    (hwave₀ : ∀ k : Fin L.M, L.M * r + v < k.val * r + ((L.M - a) * r + g₀.val.toNat) →
      L.M + τ₀ ≤ (L.M - a) + k.val)
    (hwave₁ : ∀ k : Fin L.M, L.M * r + v < k.val * r + ((L.M - b) * r + g₁.val.toNat) →
      L.M + τ₁ ≤ (L.M - b) + k.val)
    (Ginv : PowerSeries (WaveRing F))
    (hGinv : Ginv * waveGK ((landingBaseG L s t : Polynomial F) : F⟦X⟧) false false
      ((L.M - a) * r + g₀.val.toNat) ((L.M - b) * r + g₁.val.toNat) = 1)
    (hcut : L.M < (L.M - a) + (L.M - b)) :
    respPart (mixedArray L s)
        (fun n : ℤ => -mixedRespDer L s t r (natRows L) (natColsMix L s t) σ
          (partialField (landingGC L g₁)) β₀ τ₀ (L.M - b) n) L.M a +
      respPart (mixedArray L s)
        (fun n : ℤ => -mixedRespDer L s t r (natRows L) (natColsMix L s t) σ
          (partialField (landingGC L g₀)) β₁ τ₁ (L.M - a) n) L.M b = 0 := by
  have h := mixed_respOrientation2_den hM hcurE hc hph σ hσ hr hv Q β τ hQ hβ hτ hQβ a b haM hbM g₀ g₁
    hgv₀ (by omega) hgv₁ (by omega) hok₀ hok₁ β₀ τ₀ β₁ τ₁ hβ₀ hτ₀ hβ₁ hτ₁ hQβ₀ hQβ₁ hwave₀ hwave₁
    Ginv hGinv
  rw [mixed_respOrientation2_baseline_zero _ _ _ _ _ hcut, add_zero] at h
  exact h

end SkewRibbonRecognition.Comparison
