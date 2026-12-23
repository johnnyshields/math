-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedOrientationE1.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedOrientationE1.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedOrientationE1.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedCutoffNum

/-!
# The first-orientation cutoff identity of the mixed finite block, without the half-turn

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-whole-gradient` and
`ph:matrix-powers`: the single orientation of the all-wave current, combined with the high-wave
derivative, gives the one-sided identity `respPart + orientationSum = 0` with no `HalfTurnPair`.
The second (rotated) orientation enters only when `cutoff_of_orientations` symmetrizes the
response part into `[k < a] - [M < j + a]`.

* `mixed_respOrientation_den`, `mixed_respOrientation_num`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Endpoints

variable {L : LandingData}

local notation "F" => CoordField (LandingCoords L)

attribute [local instance] Classical.propDecidable
noncomputable local instance (priority := 2000) oreAlgMOE {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

set_option maxHeartbeats 6400000 in
theorem mixed_respOrientation_den (hM : Mates L.E L.w L.Q) (hcurE : CurrentEq L) (hc : L.μ.case = .d)
    {s t : ℕ} (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
    (σ : Fin (landingRows L).card) (hσ : natColsMix L s t σ = s) {r v : ℕ}
    (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width) (Q β τ : ℕ) (hQ : (Q : ℤ) = L.Q)
    (hβ : β < r) (hτ : τ ≤ 1) (hQβ : Q + β = (L.M + τ) * r + s) (a : ℕ) (haM : a ≤ L.M)
    (g : OutsideG L.μ.E L.μ.width) (hgv : v < g.val.toNat) (hgr : g.val.toNat < r)
    (hok : MixedWaveOK L.M r v s t (natRows L) (natColsMix L s t) false
      ((L.M - a) * r + g.val.toNat))
    (β' τ' : ℕ) (hβ' : β' < r) (hτ' : τ' ≤ 1) (hQβ' : Q + β' = (L.M + τ') * r + g.val.toNat)
    (hwave : ∀ k : Fin L.M, L.M * r + v < k.val * r + ((L.M - a) * r + g.val.toNat) →
      L.M + τ' ≤ (L.M - a) + k.val)
    (Ginv : PowerSeries (WaveRing F))
    (hGinv : Ginv * waveGK ((landingBaseG L s t : Polynomial F) : F⟦X⟧) false false
      ((L.M - a) * r + g.val.toNat) ((L.M - a) * r + g.val.toNat) = 1) :
    respPart (mixedArray L s)
        (fun n : ℤ => -mixedResp L s t r (natRows L) (natColsMix L s t) σ β' τ' n) L.M a +
      orientationSum (mixedArray L s) (landingR L)
        (fun n => if L.M - a ≤ n then partialField (landingGC L g) (coeff (n - (L.M - a))
          (mixedTheta (alphabet (wholeH L s t)) r (fun b => ((natRows L b : ℕ) : ℤ))
            (fun c => ((natColsMix L s t c : ℕ) : ℤ)) σ (β : ℤ))) else 0) L.M τ false = 0 := by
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
  have h1 := mixed_wave_den_orientation hc hph hr hv (natRows L) (natColsMix L s t) σ hσ
    nl.hBinj nl.hCinj nl.hρ nl.hκ hlo hcurE Q hQ hQM hM β τ hβ hτ hQβ a haM g hok β' τ' hβ' hτ'
    hQβ' hwave Ginv hGinv
  set D := partialField (landingGC L g) with hD
  set θβ := mixedTheta (alphabet (wholeH L s t)) r (fun b => ((natRows L b : ℕ) : ℤ))
    (fun c => ((natColsMix L s t c : ℕ) : ℤ)) σ (β : ℤ) with hθβ
  set T : ℕ → F := fun n => if L.M - a ≤ n then D (coeff (n - (L.M - a)) θβ) else 0 with hT
  have hbeyond : ∀ k : ℕ, k < L.M →
      (L.M * r + v < k * r + ((L.M - a) * r + g.val.toNat) ↔ a ≤ k) := by
    intro k hk
    constructor
    · intro h
      by_contra hna
      have h1 : (k + (L.M - a) + 1) * r ≤ L.M * r := Nat.mul_le_mul_right r (by omega)
      rw [add_mul, add_mul, one_mul] at h1
      omega
    · intro h
      have h1 : L.M * r ≤ (k + (L.M - a)) * r := Nat.mul_le_mul_right r (by omega)
      rw [add_mul] at h1
      omega
  have h2 : ∑ j ∈ Finset.Icc 1 L.M, ∑ k ∈ Finset.range L.M, mixedArray L s j k *
      ((∑ ℓ ∈ (Finset.Icc 1 L.M).filter (fun ℓ => L.M < ℓ + k), landingR L ℓ *
          (if ℓ + k ≤ j + L.M + τ then T (j + L.M + τ - (ℓ + k)) else 0))
        - (if a ≤ k then mixedResp L s t r (natRows L) (natColsMix L s t) σ β' τ'
            ((j : ℤ) + a - k) else 0)) = 0 := by
    refine Eq.trans ?_ h1
    rw [← sum_fin_ranges L.M (fun j k => mixedArray L s j k *
      ((∑ ℓ ∈ (Finset.Icc 1 L.M).filter (fun ℓ => L.M < ℓ + k), landingR L ℓ *
          (if ℓ + k ≤ j + L.M + τ then T (j + L.M + τ - (ℓ + k)) else 0))
        - (if a ≤ k then mixedResp L s t r (natRows L) (natColsMix L s t) σ β' τ'
            ((j : ℤ) + a - k) else 0)))]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    have hk := k.2
    have hbk := hbeyond k.val hk
    simp only [mixedArray]
    congr 1
    congr 1
    · refine Finset.sum_congr rfl fun ℓ _ => ?_
      congr 1
      by_cases c1 : ℓ + k.val ≤ j.val + 1 + L.M + τ
      · have c1' : k.val + ℓ ≤ (j.val + 1) + (L.M + τ) := by omega
        rw [if_pos c1, if_pos c1']
        have e1 : j.val + 1 + L.M + τ - (ℓ + k.val) = (j.val + 1) + (L.M + τ) - (k.val + ℓ) := by
          omega
        rw [e1]
      · rw [if_neg c1, if_neg (by omega)]
    · by_cases ha : a ≤ k.val
      · rw [if_pos ha, if_pos (hbk.mpr ha)]
        unfold mixedResp
        by_cases c2 : k.val + (L.M - a) ≤ (j.val + 1) + (L.M + τ')
        · have c2' : 0 ≤ (((j.val + 1 : ℕ) : ℤ) + a - k.val) + τ' := by omega
          rw [if_pos c2, if_pos c2']
          congr 2
          omega
        · have c2' : ¬ 0 ≤ (((j.val + 1 : ℕ) : ℤ) + a - k.val) + τ' := by omega
          rw [if_neg c2, if_neg c2']
      · rw [if_neg ha, if_neg (fun h => ha (hbk.mp h))]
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
  set F' : ℤ → F := fun n => -mixedResp L s t r (natRows L) (natColsMix L s t) σ β' τ' n with hF'
  have E1 : respPart (mixedArray L s) F' L.M a +
      orientationSum (mixedArray L s) (landingR L) T L.M τ false = 0 := by
    rw [← mixedOrientationSum_eq _ _ _ _ _ hτ hrow']
    rw [add_comm]
    refine Eq.trans ?_ h2
    unfold mixedOrientationSum respPart
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hF']
    split_ifs <;> ring
  exact E1

set_option maxHeartbeats 6400000 in
theorem mixed_respOrientation_num (hM : Mates L.E L.w L.Q) (hcurE : CurrentEq L) (hc : L.μ.case = .d)
    {s t : ℕ} (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
    (σ : Fin (landingRows L).card) (hσ : natColsMix L s t σ = s) {r v : ℕ}
    (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width) (Q β τ : ℕ) (hQ : (Q : ℤ) = L.Q)
    (hβ : β < r) (hτ : τ ≤ 1) (hQβ : Q + β = (L.M + τ) * r + s) (a : ℕ) (haM : a ≤ L.M)
    (p : OutsideP L.μ.E L.μ.width)
    (hok : MixedWaveOK L.M r v s t (natRows L) (natColsMix L s t) true
      ((L.M - a) * r + p.val.toNat))
    (β' τ' : ℕ) (hβ' : β' < r) (hτ' : τ' ≤ 1) (hQβ' : Q + β' = (L.M + τ') * r + p.val.toNat)
    (Ginv : PowerSeries (WaveRing F))
    (hGinv : Ginv * waveGK ((landingBaseG L s t : Polynomial F) : F⟦X⟧) true true
      ((L.M - a) * r + p.val.toNat) ((L.M - a) * r + p.val.toNat) = 1) :
    respPart (mixedArray L s)
        (fun n : ℤ => mixedRespNum L s t r (natRows L) (natColsMix L s t) σ β' n) L.M (a + τ') +
      orientationSum (mixedArray L s) (landingR L)
        (fun n => if L.M - a ≤ n then partialField (landingPC L p) (coeff (n - (L.M - a))
          (mixedTheta (alphabet (wholeH L s t)) r (fun b => ((natRows L b : ℕ) : ℤ))
            (fun c => ((natColsMix L s t c : ℕ) : ℤ)) σ (β : ℤ))) else 0) L.M τ false = 0 := by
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
  have h1 := mixed_wave_num_orientation hc hph hr hv (natRows L) (natColsMix L s t) σ hσ
    nl.hBinj nl.hCinj nl.hρ nl.hκ hlo hcurE Q hQ hQM hM β τ hβ hτ hQβ a haM p hok β' τ' hβ'
    hQβ' Ginv hGinv
  set D := partialField (landingPC L p) with hD
  set θβ := mixedTheta (alphabet (wholeH L s t)) r (fun b => ((natRows L b : ℕ) : ℤ))
    (fun c => ((natColsMix L s t c : ℕ) : ℤ)) σ (β : ℤ) with hθβ
  set T : ℕ → F := fun n => if L.M - a ≤ n then D (coeff (n - (L.M - a)) θβ) else 0 with hT
  have h2 : ∑ j ∈ Finset.Icc 1 L.M, ∑ k ∈ Finset.range L.M, mixedArray L s j k *
      ((∑ ℓ ∈ (Finset.Icc 1 L.M).filter (fun ℓ => L.M < ℓ + k), landingR L ℓ *
          (if ℓ + k ≤ j + L.M + τ then T (j + L.M + τ - (ℓ + k)) else 0))
        + (if a + τ' ≤ k then mixedRespNum L s t r (natRows L) (natColsMix L s t) σ β'
            ((j : ℤ) + (a + τ' : ℕ) - k) else 0)) = 0 := by
    refine Eq.trans ?_ h1
    rw [← sum_fin_ranges L.M (fun j k => mixedArray L s j k *
      ((∑ ℓ ∈ (Finset.Icc 1 L.M).filter (fun ℓ => L.M < ℓ + k), landingR L ℓ *
          (if ℓ + k ≤ j + L.M + τ then T (j + L.M + τ - (ℓ + k)) else 0))
        + (if a + τ' ≤ k then mixedRespNum L s t r (natRows L) (natColsMix L s t) σ β'
            ((j : ℤ) + (a + τ' : ℕ) - k) else 0)))]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    have hk := k.2
    simp only [mixedArray]
    congr 1
    congr 1
    · refine Finset.sum_congr rfl fun ℓ _ => ?_
      congr 1
      by_cases c1 : ℓ + k.val ≤ j.val + 1 + L.M + τ
      · have c1' : k.val + ℓ ≤ (j.val + 1) + (L.M + τ) := by omega
        rw [if_pos c1, if_pos c1']
        have e1 : j.val + 1 + L.M + τ - (ℓ + k.val) = (j.val + 1) + (L.M + τ) - (k.val + ℓ) := by
          omega
        rw [e1]
      · rw [if_neg c1, if_neg (by omega)]
    · unfold mixedRespNum
      by_cases ha : a + τ' ≤ k.val
      · rw [if_pos ha]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : natRows L b = β'
        · rw [if_pos hb, if_pos hb]
          by_cases c2 : k.val + (L.M - a) - (L.M + τ') ≤ j.val + 1
          · have c2' : 0 ≤ (((j.val + 1 : ℕ) : ℤ) + (a + τ' : ℕ) - k.val) := by omega
            rw [if_pos c2', if_pos ⟨by omega, c2⟩]
            congr 2
            omega
          · have c2' : ¬ 0 ≤ (((j.val + 1 : ℕ) : ℤ) + (a + τ' : ℕ) - k.val) := by omega
            rw [if_neg c2', if_neg (fun h => c2 h.2)]
        · rw [if_neg hb, if_neg hb]
      · rw [if_neg ha]
        refine (Finset.sum_eq_zero fun b _ => ?_).symm
        by_cases hb : natRows L b = β'
        · rw [if_pos hb, if_neg (fun h => ha (by omega))]
        · rw [if_neg hb]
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
  set F' : ℤ → F := fun n => mixedRespNum L s t r (natRows L) (natColsMix L s t) σ β' n with hF'
  have E1 : respPart (mixedArray L s) F' L.M (a + τ') +
      orientationSum (mixedArray L s) (landingR L) T L.M τ false = 0 := by
    rw [← mixedOrientationSum_eq _ _ _ _ _ hτ hrow']
    rw [add_comm]
    refine Eq.trans ?_ h2
    unfold mixedOrientationSum respPart
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hF']
    split_ifs <;> ring
  exact E1

end SkewRibbonRecognition.Comparison
