-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedCutoff.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedCutoff.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedCutoff.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedWaveOrientation
import SkewRibbonRecognition.Cofaces.MixedBaselineJ
import SkewRibbonRecognition.Comparison.LandingWaveCutoff
import SkewRibbonRecognition.Comparison.LandingWaveRange

/-!
# The mixed cutoff equation at a denominator input

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-whole-gradient` and
`ph:second-cutoffs`: in the reflected branch the high-wave orientation of the whole mixed chart
and its half-turn sum to the cutoff-`a` equation
`-∑ ΔA(j,k)([k < a] - [M < j + a]) F_{j-k+a} + ∑_{m ≤ a} ∂_g T_m J_{a+τ+1-m} = 0`,
`F_n = [u^{n+τ'}] Θ_{β'}` the response of the wave and `T_m = [u^m] Θ_β` the contact residual.

* `mixedResp`, `mixed_cutoff_den`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Endpoints

variable {L : LandingData}

local notation "F" => CoordField (LandingCoords L)

attribute [local instance] Classical.propDecidable
noncomputable local instance (priority := 2000) oreAlgMCO {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

/-- The response of the denominator wave: `F_n = [u^{n + τ'}] Θ_{β'}`, and `0` below. -/
noncomputable def mixedResp (L : LandingData) (s t r : ℕ) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ)
    (σ : Fin k') (β' τ' : ℕ) (n : ℤ) : CoordField (LandingCoords L) :=
  if 0 ≤ n + τ' then coeff (n + τ').toNat (mixedTheta (alphabet (wholeH L s t)) r
    (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ (β' : ℤ)) else 0

set_option maxHeartbeats 6400000 in
/-- **The mixed cutoff equation at cutoff `a`, denominator input `g`.** -/
theorem mixed_cutoff_den (hM : Mates L.E L.w L.Q) (hcurE : CurrentEq L) (hc : L.μ.case = .d)
    (hHT : HalfTurnPair L) {s t : ℕ} (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
    (σ : Fin (landingRows L).card) (hσ : natColsMix L s t σ = s) {r v : ℕ}
    (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width) (Q β τ : ℕ) (hQ : (Q : ℤ) = L.Q)
    (hβ : β < r) (hτ : τ ≤ 1) (hQβ : Q + β = (L.M + τ) * r + s) (a : ℕ) (haM : a ≤ L.M)
    (g : OutsideG L.μ.E L.μ.width) (hgv : v < g.val.toNat) (hgr : g.val.toNat < r + v)
    (hok : MixedWaveOK L.M r v s t (natRows L) (natColsMix L s t) false
      ((L.M - a) * r + g.val.toNat))
    (β' τ' : ℕ) (hβ' : β' < r) (hτ' : τ' ≤ 1) (hQβ' : Q + β' = (L.M + τ') * r + g.val.toNat)
    (hwave : ∀ k : Fin L.M, L.M * r + v < k.val * r + ((L.M - a) * r + g.val.toNat) →
      L.M + τ' ≤ (L.M - a) + k.val)
    (Ginv : PowerSeries (WaveRing F))
    (hGinv : Ginv * waveGK ((landingBaseG L s t : Polynomial F) : F⟦X⟧) false false
      ((L.M - a) * r + g.val.toNat) ((L.M - a) * r + g.val.toNat) = 1) :
    ∑ j ∈ Finset.Icc 1 L.M, ∑ k ∈ Finset.range L.M,
        mixedArray L s j k * (((if k < a then 1 else 0) - (if L.M < j + a then 1 else 0)) *
          (-mixedResp L s t r (natRows L) (natColsMix L s t) σ β' τ' ((j : ℤ) + a - k)))
      + ∑ m ∈ Finset.range (a + 1),
        partialField (landingGC L g) (mixedThetaRecord L s t r (natRows L) (natColsMix L s t) σ β m) *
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
  set ar : ℕ → ℕ → F := fun j k => evalOne (landingEvMix L s)
    (absAdj (cellProfile L.V).2.rotate (j : ℤ) k - absAdj (cellProfile L.V').2.rotate (j : ℤ) k)
    with har_def
  have har_neg : ar = fun j k => -mixedArray L s j k := by
    funext j k
    simp only [har_def]
    rw [absAdj_rotate_V hHT, absAdj_rotate_V' hHT]
    unfold mixedArray
    rw [← map_neg, neg_sub]
  have E1r : respPart ar F' L.M a + orientationSum ar (landingR L) T L.M τ false = 0 := by
    rw [har_neg]
    have h0 : orientationSum (fun j k => -mixedArray L s j k) (landingR L) T L.M τ false =
        -orientationSum (mixedArray L s) (landingR L) T L.M τ false := by
      unfold orientationSum
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [neg_mul]
    have h0' : respPart (fun j k => -mixedArray L s j k) F' L.M a =
        -respPart (mixedArray L s) F' L.M a := by
      unfold respPart
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [neg_mul]
    rw [h0, h0', ← neg_add, E1, neg_zero]
  have hxi := span_profile_xi L
  have hxi' := span_profile_xi' L
  have hcut := cutoff_of_orientations (mixedArray L s) ar F' (landingR L) T L.M τ a hτ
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

set_option maxHeartbeats 6400000 in
/-- The mixed cutoff equation for an unwrapped shifted denominator target.
The bound `0 ≤ g - δ < r` gives `τ' = 0` and `β' = g - δ`, even if `r ≤ g`. -/
theorem mixed_cutoff_den_unwrapped (hM : Mates L.E L.w L.Q) (hcurE : CurrentEq L)
    (hc : L.μ.case = .d) (hHT : HalfTurnPair L) {s t : ℕ}
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : natColsMix L s t σ = s) {r v : ℕ} (hr : (r : ℤ) = L.μ.period)
    (hv : (v : ℤ) = L.μ.width) (Q β τ : ℕ) (hQ : (Q : ℤ) = L.Q) (hβ : β < r) (hτ : τ ≤ 1)
    (hQβ : Q + β = (L.M + τ) * r + s) (a : ℕ) (haM : a ≤ L.M)
    (g : OutsideG L.μ.E L.μ.width) (hgv : v < g.val.toNat) (hgr : g.val.toNat < r + v)
    (hok : MixedWaveOK L.M r v s t (natRows L) (natColsMix L s t) false
      ((L.M - a) * r + g.val.toNat))
    (hpriv : 0 ≤ (g.val.toNat : ℤ) - L.δ) (hprivr : (g.val.toNat : ℤ) - L.δ < r)
    (Ginv : PowerSeries (WaveRing F))
    (hGinv : Ginv * waveGK ((landingBaseG L s t : Polynomial F) : F⟦X⟧) false false
      ((L.M - a) * r + g.val.toNat) ((L.M - a) * r + g.val.toNat) = 1) :
    ∑ j ∈ Finset.Icc 1 L.M, ∑ k ∈ Finset.range L.M,
        mixedArray L s j k * (((if k < a then 1 else 0) - (if L.M < j + a then 1 else 0)) *
          (-mixedResp L s t r (natRows L) (natColsMix L s t) σ ((g.val.toNat : ℤ) - L.δ).toNat 0
            ((j : ℤ) + a - k)))
      + ∑ m ∈ Finset.range (a + 1),
        partialField (landingGC L g) (mixedThetaRecord L s t r (natRows L) (natColsMix L s t) σ β m) *
          jacobiForm (mixedArray L s)
            (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M (a - m + 1 + τ) = 0 := by
  have hr1 := (period_span L.legal).1
  have hQM : (Q : ℤ) = L.M * r + L.δ := by
    have hN' : (span L.E : ℤ) = (span L.V : ℤ) * L.μ.period + L.μ.width :=
      MarkedInner.span_compose L.connV L.legal
    have : L.Q = (span L.E : ℤ) - L.w := rfl
    have hMM : (L.M : ℤ) = span L.V := rfl
    have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
    rw [hQ, this, hN', hMM.symm, hδ, hr]; ring
  have hQβ' : Q + ((g.val.toNat : ℤ) - L.δ).toNat = (L.M + 0) * r + g.val.toNat := by
    have h0 : (0 : ℤ) ≤ (g.val.toNat : ℤ) - L.δ := by omega
    have : ((Q + ((g.val.toNat : ℤ) - L.δ).toNat : ℕ) : ℤ) =
        (((L.M + 0) * r + g.val.toNat : ℕ) : ℤ) := by
      push_cast
      rw [Int.toNat_of_nonneg h0, hQM]; ring
    exact_mod_cast this
  have hbeyond : ∀ k : Fin L.M, L.M * r + v < k.val * r + ((L.M - a) * r + g.val.toNat) →
      L.M + 0 ≤ (L.M - a) + k.val := by
    intro k h
    by_contra hna
    have hk := k.2
    have h1 : (k.val + (L.M - a) + 1) * r ≤ L.M * r := Nat.mul_le_mul_right r (by omega)
    rw [add_mul, add_mul, one_mul] at h1
    omega
  exact mixed_cutoff_den hM hcurE hc hHT hph σ hσ hr hv Q β τ hQ hβ hτ hQβ a haM g hgv hgr hok
    ((g.val.toNat : ℤ) - L.δ).toNat 0 (by omega) (by omega) hQβ' hbeyond Ginv hGinv

end SkewRibbonRecognition.Comparison
