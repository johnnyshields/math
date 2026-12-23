-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedCutoffNum.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedCutoffNum.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedCutoffNum.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedCutoff
import SkewRibbonRecognition.Cofaces.MixedWaveNumOrientation

/-!
# The mixed cutoff equation at a numerator input

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-whole-gradient` for an outside
input of numerator kind: in the reflected branch the high-wave orientation of the whole mixed chart
and its half-turn sum to the cutoff equation at `a + τ'`,
`∑ ΔA(j,k)([k < a₀] - [M < j + a₀]) F_{j-k+a₀} + ∑_{m ≤ a} ∂_p T_m J_{a+τ+1-m} = 0`,
`a₀ = a + τ'`, `F_n = [u^n] ℓ_c` the row record at the phase `B₀(c) = β'` of the raised row hit by
the wave, and `T_m = [u^m] Θ_β` the contact residual.

* `mixedRespNum`, `mixed_cutoff_num`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Endpoints

variable {L : LandingData}

local notation "F" => CoordField (LandingCoords L)

attribute [local instance] Classical.propDecidable
noncomputable local instance (priority := 2000) oreAlgMCN {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

/-- The response of the numerator wave: `F_n = [u^n] ℓ_c` at the row phase `B₀(c) = β'`, and `0`
below. -/
noncomputable def mixedRespNum (L : LandingData) (s t r : ℕ) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ)
    (σ : Fin k') (β' : ℕ) (n : ℤ) : CoordField (LandingCoords L) :=
  ∑ b : Fin k', if B₀ b = β' then
    (if 0 ≤ n then coeff n.toNat (mixedEll (alphabet (wholeH L s t)) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ)) σ b) else 0) else 0

set_option maxHeartbeats 6400000 in
/-- **The mixed cutoff equation at cutoff `a`, numerator input `p`.** -/
theorem mixed_cutoff_num (hM : Mates L.E L.w L.Q) (hcurE : CurrentEq L) (hc : L.μ.case = .d)
    (hHT : HalfTurnPair L) {s t : ℕ} (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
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
    ∑ j ∈ Finset.Icc 1 L.M, ∑ k ∈ Finset.range L.M,
        mixedArray L s j k * (((if k < a + τ' then 1 else 0) - (if L.M < j + (a + τ') then 1 else 0)) *
          mixedRespNum L s t r (natRows L) (natColsMix L s t) σ β' ((j : ℤ) + (a + τ' : ℕ) - k))
      + ∑ m ∈ Finset.range (a + 1),
        partialField (landingPC L p) (mixedThetaRecord L s t r (natRows L) (natColsMix L s t) σ β m) *
          jacobiForm (mixedArray L s)
            (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M (a - m + 1 + τ) = 0 := by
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
  set ar : ℕ → ℕ → F := fun j k => evalOne (landingEvMix L s)
    (absAdj (cellProfile L.V).2.rotate (j : ℤ) k - absAdj (cellProfile L.V').2.rotate (j : ℤ) k)
    with har_def
  have har_neg : ar = fun j k => -mixedArray L s j k := by
    funext j k
    simp only [har_def]
    rw [absAdj_rotate_V hHT, absAdj_rotate_V' hHT]
    unfold mixedArray
    rw [← map_neg, neg_sub]
  have E1r : respPart ar F' L.M (a + τ') + orientationSum ar (landingR L) T L.M τ false = 0 := by
    rw [har_neg]
    have h0 : orientationSum (fun j k => -mixedArray L s j k) (landingR L) T L.M τ false =
        -orientationSum (mixedArray L s) (landingR L) T L.M τ false := by
      unfold orientationSum
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [neg_mul]
    have h0' : respPart (fun j k => -mixedArray L s j k) F' L.M (a + τ') =
        -respPart (mixedArray L s) F' L.M (a + τ') := by
      unfold respPart
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [neg_mul]
    rw [h0, h0', ← neg_add, E1, neg_zero]
  have hxi := span_profile_xi L
  have hxi' := span_profile_xi' L
  have hcut := cutoff_of_orientations (mixedArray L s) ar F' (landingR L) T L.M τ (a + τ') hτ
    (fun j k h1 h2 h3 => by
      simp only [har_def, mixedArray, absAdj_rotate, hxi, hxi']
      rw [show ((L.M - k : ℕ) : ℤ) = (L.M : ℤ) - k by omega,
        show ((L.M - j : ℕ) : ℤ) = (L.M : ℤ) - j by omega])
    hcol hrow E1 E1r
  have hsh := jacobi_shift_eq
    (fun b => jacobiForm (mixedArray L s)
      (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M b)
    (fun m => D (coeff m θβ)) L.M a τ haM
  simp only [hT] at hcut
  rw [hsh] at hcut
  exact hcut

end SkewRibbonRecognition.Comparison

