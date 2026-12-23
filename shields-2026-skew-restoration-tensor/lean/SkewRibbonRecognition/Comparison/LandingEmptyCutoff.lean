-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingEmptyCutoff.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingEmptyCutoff.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingEmptyCutoff.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingEmptyHyp
import SkewRibbonRecognition.Comparison.LandingWave2Cutoff

/-!
# The cutoff equations of both kinds at an empty finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `app:first-responses`, `ph:gradient`,
equations `ph:ordinary-baseline` and `ph:ordinary-gradient`, at an empty finer.  The numerator and denominator wave orientations on the full ranges, summed with the half-turn orientation, from `EmptyRotSameData`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Endpoints

variable {L : LandingData}


/-- **The numerator wave orientation on the full ranges.** -/
theorem empty_wave_numerator_range (L : LandingData) {s t r v : ℕ} {k' : ℕ}
    {B₀ C₀ : Fin k' → ℕ} {Q β τ : ℕ} (H : EmptyBaselineHyp L s t r v B₀ C₀ Q β τ)
    (p : OutsideP L.μ.E L.μ.width) (a : ℕ) (ha : 1 ≤ a) (haM : a ≤ L.M) :
    respPart (landingArray L s) (landingResp L s t r B₀ C₀ p) L.M a
      + orientationSum (landingArray L s) (landingR L) (waveRecord L s t r B₀ C₀ β p a) L.M τ
          false = 0 := by
  have hb := profile_flag_bounds (cellProfile L.V).2 L.M (span_profile_xi L)
  have hb' := profile_flag_bounds (cellProfile L.V').2 L.M (span_profile_xi' L)
  have := landing_wave_numerator_orientation_noδ (L := L) H.o H.hcurE H.hc H.hph H.hr H.hv B₀ C₀
    H.hBinj H.hCinj H.hρ H.hκ p a ha haM H.hBset H.hCset H.hlo Q H.hQ β τ H.hβ H.hQβ H.hsβ
    (m := Fin L.M) (fun j => j.val + 1) (fun k => k.val)
    (fun a b h => Fin.ext (by simpa using h)) (fun j => by omega)
    (fun j => by have := j.2; omega) (fun a b h => Fin.ext h) (fun k => by have := k.2; omega)
    (fun x hx => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨h1, h2⟩ := hb.1 i
      exact ⟨⟨((cellProfile L.V).2.xi i).toNat - 1, by omega⟩, by simp; omega⟩)
    (fun y hy => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨h1, h2⟩ := hb.2 i
      exact ⟨⟨((cellProfile L.V).2.zeta i).toNat, by omega⟩, by simp; omega⟩)
    (fun x hx => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨h1, h2⟩ := hb'.1 i
      exact ⟨⟨((cellProfile L.V').2.xi i).toNat - 1, by omega⟩, by simp; omega⟩)
    (fun y hy => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨h1, h2⟩ := hb'.2 i
      exact ⟨⟨((cellProfile L.V').2.zeta i).toNat, by omega⟩, by simp; omega⟩)
  have h2 := sum_fin_ranges L.M (fun j k => landingArray L s j k *
    ((if a ≤ k then landingResp L s t r B₀ C₀ p ((j : ℤ) + a - k) else 0)
      + ∑ ℓ ∈ Finset.Icc 1 L.M, landingR L ℓ *
        (if L.M + τ ≤ ℓ + k ∧ ℓ + k - (L.M + τ) ≤ j then
          (if L.M - a ≤ j - (ℓ + k - (L.M + τ)) then
            partialField (landingPC L p) (landingRecord L s t r B₀ C₀ β
              (j - (ℓ + k - (L.M + τ)) - (L.M - a))) else 0) else 0)))
  have h3 := h2.symm.trans this
  simp only [mul_add, Finset.sum_add_distrib] at h3
  rw [← h3]
  unfold respPart orientationSum
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  congr 1
  by_cases hc : L.M + τ ≤ ℓ + k ∧ ℓ + k - (L.M + τ) ≤ j
  · rw [if_pos hc, if_pos (by simp; omega)]
    have e1 : j + L.M + τ - (ℓ + k) = j - (ℓ + k - (L.M + τ)) := by omega
    unfold waveRecord
    rw [e1]
  · rw [if_neg hc, if_neg (by simp; omega)]

set_option maxHeartbeats 1600000 in
-- the coordinate fields of the two landings are elaborated side by side
/-- **The cutoff equation at a landing, numerator input.**  Summing the two coarse orientations of
the wave orientation: `∑_{j,k} ΔA(j,k) ([k < a] - [j > M - a]) F_{j-k+a,p} + ∑_{m=0}^{a} ∂_p T_m
J_{a+τ+1-m} = 0`, with `J_b = ∑_D C_{b,D} R_{D+b-1}` the Jacobi current of the difference array. -/
theorem empty_cutoff_numerator (L : LandingData) {s t r v : ℕ} {k' : ℕ}
    {B₀ C₀ : Fin k' → ℕ} {Q β τ : ℕ} (D : EmptyRotSameData L s t r v B₀ C₀ Q β τ) (hτ : τ ≤ 1)
    (p : OutsideP L.μ.E L.μ.width) (p' : OutsideP L.rotate.μ.E L.rotate.μ.width) (a : ℕ)
    (ha : 1 ≤ a) (haM : a ≤ L.M) (W : WaveRotTransport L s t r B₀ C₀ β p p' a) :
    ∑ j ∈ Finset.Icc 1 L.M, ∑ k ∈ Finset.range L.M,
        landingArray L s j k * (((if k < a then 1 else 0) - (if L.M < j + a then 1 else 0)) *
          landingResp L s t r B₀ C₀ p ((j : ℤ) + a - k))
      + ∑ m ∈ Finset.range (a + 1),
        partialField (landingPC L p) (landingRecord L s t r B₀ C₀ β m) *
          jacobiForm (landingArray L s)
            (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M (a - m + 1 + τ) = 0 := by
  have E1 := empty_wave_numerator_range L D.H p a ha haM
  have hMr : L.rotate.M = L.M := span_rotate
  have haM' : a ≤ L.rotate.M := by rw [hMr]; exact haM
  have E1r := empty_wave_numerator_range L.rotate D.Hrot p' a ha haM'
  have hV := L.connV
  have hV' := L.connV'
  have E2 := congrArg W.φ E1r
  rw [map_add, map_zero, orientationSum_map, respPart_map] at E2
  rw [hMr] at E2
  have hs : (cellProfile L.V).2.schur = (cellProfile L.V').2.schur := by
    have := L.schur_eq
    rwa [cellSchur_of_isConnectedSkew hV, cellSchur_of_isConnectedSkew hV'] at this
  set ar : ℕ → ℕ → CoordField (LandingCoords L) := fun j k => evalOne (landingEv L s)
      (absAdj (cellProfile L.V).2.rotate (j : ℤ) k - absAdj (cellProfile L.V').2.rotate (j : ℤ) k)
    with har_def
  have hArr : (fun j k => W.φ (landingArray L.rotate s j k)) = ar := by
    funext j k
    have e : landingArray L.rotate s j k = evalOne (landingEv L.rotate s)
        (absAdj (cellProfile (SkewGluing.rotate L.V)).2 (j : ℤ) k -
          absAdj (cellProfile (SkewGluing.rotate L.V')).2 (j : ℤ) k) := rfl
    rw [e, W.evalOne_comp, absAdj_cellProfile_rotate hV, absAdj_cellProfile_rotate hV']
  have hResp : (fun n : ℤ => W.φ (landingResp L.rotate s t r B₀ C₀ p' n))
      = landingResp L s t r B₀ C₀ p := funext W.resp
  have hRec : (fun n : ℕ => W.φ (waveRecord L.rotate s t r B₀ C₀ β p' a n))
      = waveRecord L s t r B₀ C₀ β p a := funext W.recVar
  rw [hArr, hResp, hRec,
    orientationSum_congr_R _ (fun l => W.φ (landingR L.rotate l)) (landingR L) _ _ _ _
      (fun ℓ h1 _ => W.ret ℓ h1)] at E2
  have hxi := span_profile_xi L
  have hxi' := span_profile_xi' L
  obtain ⟨hcol, hrow⟩ := dup_relations_of_coequal (evalOne (landingEv L s)) (cellProfile L.V).2
    (cellProfile L.V').2 hs L.M hxi hxi' (landingR L)
    (fun ℓ hℓ => evalOne_coherentLetter_landing L s ℓ hℓ)
  have hcutoff := cutoff_of_orientations (landingArray L s) ar (landingResp L s t r B₀ C₀ p)
    (landingR L) (waveRecord L s t r B₀ C₀ β p a) L.M τ a hτ
    (fun j k h1 h2 h3 => by
      simp only [har_def, landingArray, absAdj_rotate, hxi, hxi']
      rw [show ((L.M - k : ℕ) : ℤ) = (L.M : ℤ) - k by omega,
        show ((L.M - j : ℕ) : ℤ) = (L.M : ℤ) - j by omega])
    hcol hrow E1 E2
  have hsh := jacobi_shift_eq
    (fun b => jacobiForm (landingArray L s)
      (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M b)
    (fun m => partialField (landingPC L p) (landingRecord L s t r B₀ C₀ β m)) L.M a τ haM
  simp only [waveRecord] at hcutoff
  rw [← hsh]
  exact hcutoff

set_option maxHeartbeats 1600000 in
/-- **The denominator wave orientation on the full ranges.** -/
theorem empty_wave_denominator_range (L : LandingData) {s t r v : ℕ} {k' : ℕ}
    {B₀ C₀ : Fin k' → ℕ} {Q β τ : ℕ} (H : EmptyBaselineHyp L s t r v B₀ C₀ Q β τ)
    (g : OutsideG L.μ.E L.μ.width) (a : ℕ) (haM : a ≤ L.M)
    (hcur : DenWaveCurrent L s t r v B₀ C₀ Q g a) :
    respPart (landingArray L s) (landingRespG L s t r B₀ C₀ g) L.M a
      + orientationSum (landingArray L s) (landingR L) (waveRecordG L s t r B₀ C₀ β g a) L.M τ
          false = 0 := by
  have hb := profile_flag_bounds (cellProfile L.V).2 L.M (span_profile_xi L)
  have hb' := profile_flag_bounds (cellProfile L.V').2 L.M (span_profile_xi' L)
  have := landing_wave_denominator_orientation_noδ (L := L) H.o H.hc H.hph H.hr H.hv B₀ C₀
    H.hBinj H.hCinj H.hρ H.hκ g a haM H.hBset H.hCset H.hlo Q H.hQ β τ H.hβ H.hQβ H.hsβ
    (m := Fin L.M) (fun j => j.val + 1) (fun k => k.val) (fun j => by omega)
    (fun j => by have := j.2; omega) (fun a b h => Fin.ext h) (fun k => by have := k.2; omega)
    hcur
  have h2 := sum_fin_ranges L.M (fun j k => landingArray L s j k *
    ((if a ≤ k then landingRespG L s t r B₀ C₀ g ((j : ℤ) + a - k) else 0)
      + ∑ ℓ ∈ Finset.Icc 1 L.M, landingR L ℓ *
        (if L.M + τ ≤ ℓ + k ∧ ℓ + k - (L.M + τ) ≤ j then
          (if L.M - a ≤ j - (ℓ + k - (L.M + τ)) then
            partialField (landingGC L g) (landingRecord L s t r B₀ C₀ β
              (j - (ℓ + k - (L.M + τ)) - (L.M - a))) else 0) else 0)))
  have h3 := h2.symm.trans this
  simp only [mul_add, Finset.sum_add_distrib] at h3
  rw [← h3]
  unfold respPart orientationSum
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  congr 1
  by_cases hc : L.M + τ ≤ ℓ + k ∧ ℓ + k - (L.M + τ) ≤ j
  · rw [if_pos hc, if_pos (by simp; omega)]
    have e1 : j + L.M + τ - (ℓ + k) = j - (ℓ + k - (L.M + τ)) := by omega
    unfold waveRecordG
    rw [e1]
  · rw [if_neg hc, if_neg (by simp; omega)]

set_option maxHeartbeats 1600000 in
-- the coordinate fields of the two landings are elaborated side by side
/-- **The cutoff equation at a landing, denominator input.**  Summing the two coarse orientations
of the wave orientation: `∑_{j,k} ΔA(j,k) ([k<a] - [j > M - a]) F_{G_g, j-k+a} + ∑_{m=0}^{a} ∂_g T_m
J_{a+τ+1-m} = 0`, with `J_b = ∑_D C_{b,D} R_{D+b-1}` the Jacobi current of the difference array. -/
theorem empty_cutoff_denominator (L : LandingData) {s t r v : ℕ} {k' : ℕ}
    {B₀ C₀ : Fin k' → ℕ} {Q β τ : ℕ} (D : EmptyRotSameData L s t r v B₀ C₀ Q β τ) (hτ : τ ≤ 1)
    (g : OutsideG L.μ.E L.μ.width) (g' : OutsideG L.rotate.μ.E L.rotate.μ.width) (a : ℕ)
    (haM : a ≤ L.M) (W : WaveRotTransportG L s t r B₀ C₀ β g g' a)
    (hcur : DenWaveCurrent L s t r v B₀ C₀ Q g a)
    (hcurR : DenWaveCurrent L.rotate s t r v B₀ C₀ Q g' a) :
    ∑ j ∈ Finset.Icc 1 L.M, ∑ k ∈ Finset.range L.M,
        landingArray L s j k * (((if k < a then 1 else 0) - (if L.M < j + a then 1 else 0)) *
          landingRespG L s t r B₀ C₀ g ((j : ℤ) + a - k))
      + ∑ m ∈ Finset.range (a + 1),
        partialField (landingGC L g) (landingRecord L s t r B₀ C₀ β m) *
          jacobiForm (landingArray L s)
            (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M (a - m + 1 + τ) = 0 := by
  have E1 := empty_wave_denominator_range L D.H g a haM hcur
  have hMr : L.rotate.M = L.M := span_rotate
  have haM' : a ≤ L.rotate.M := by rw [hMr]; exact haM
  have E1r := empty_wave_denominator_range L.rotate D.Hrot g' a haM' hcurR
  have hV := L.connV
  have hV' := L.connV'
  have E2 := congrArg W.φ E1r
  rw [map_add, map_zero, orientationSum_map, respPart_map] at E2
  rw [hMr] at E2
  have hs : (cellProfile L.V).2.schur = (cellProfile L.V').2.schur := by
    have := L.schur_eq
    rwa [cellSchur_of_isConnectedSkew hV, cellSchur_of_isConnectedSkew hV'] at this
  set ar : ℕ → ℕ → CoordField (LandingCoords L) := fun j k => evalOne (landingEv L s)
      (absAdj (cellProfile L.V).2.rotate (j : ℤ) k - absAdj (cellProfile L.V').2.rotate (j : ℤ) k)
    with har_def
  have hArr : (fun j k => W.φ (landingArray L.rotate s j k)) = ar := by
    funext j k
    have e : landingArray L.rotate s j k = evalOne (landingEv L.rotate s)
        (absAdj (cellProfile (SkewGluing.rotate L.V)).2 (j : ℤ) k -
          absAdj (cellProfile (SkewGluing.rotate L.V')).2 (j : ℤ) k) := rfl
    rw [e, W.evalOne_comp, absAdj_cellProfile_rotate hV, absAdj_cellProfile_rotate hV']
  have hResp : (fun n : ℤ => W.φ (landingRespG L.rotate s t r B₀ C₀ g' n))
      = landingRespG L s t r B₀ C₀ g := funext W.resp
  have hRec : (fun n : ℕ => W.φ (waveRecordG L.rotate s t r B₀ C₀ β g' a n))
      = waveRecordG L s t r B₀ C₀ β g a := funext W.recVar
  rw [hArr, hResp, hRec,
    orientationSum_congr_R _ (fun l => W.φ (landingR L.rotate l)) (landingR L) _ _ _ _
      (fun ℓ h1 _ => W.ret ℓ h1)] at E2
  have hxi := span_profile_xi L
  have hxi' := span_profile_xi' L
  obtain ⟨hcol, hrow⟩ := dup_relations_of_coequal (evalOne (landingEv L s)) (cellProfile L.V).2
    (cellProfile L.V').2 hs L.M hxi hxi' (landingR L)
    (fun ℓ hℓ => evalOne_coherentLetter_landing L s ℓ hℓ)
  have hcutoff := cutoff_of_orientations (landingArray L s) ar (landingRespG L s t r B₀ C₀ g)
    (landingR L) (waveRecordG L s t r B₀ C₀ β g a) L.M τ a hτ
    (fun j k h1 h2 h3 => by
      simp only [har_def, landingArray, absAdj_rotate, hxi, hxi']
      rw [show ((L.M - k : ℕ) : ℤ) = (L.M : ℤ) - k by omega,
        show ((L.M - j : ℕ) : ℤ) = (L.M : ℤ) - j by omega])
    hcol hrow E1 E2
  have hsh := jacobi_shift_eq
    (fun b => jacobiForm (landingArray L s)
      (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M b)
    (fun m => partialField (landingGC L g) (landingRecord L s t r B₀ C₀ β m)) L.M a τ haM
  simp only [waveRecordG] at hcutoff
  rw [← hsh]
  exact hcutoff

/-- **The cutoff equations of both kinds at a landing.**  From the baseline data of the landing and
its half-turn and the transports of the wave data, every outside input of either kind satisfies the
cutoff equation at every cutoff `1 ≤ a ≤ M`. -/
theorem empty_cutoffEquations_of_baselineJ (L : LandingData) {s t r v : ℕ} {k' : ℕ}
    {B₀ C₀ : Fin k' → ℕ} {Q β τ : ℕ} (D : EmptyRotSameData L s t r v B₀ C₀ Q β τ) (hτ : τ ≤ 1)
    (T : WaveTransports L s t r v B₀ C₀ Q β) (a : ℕ) (ha : 1 ≤ a) (haM : a ≤ L.M)
    (o : OutIn L) : CutoffEq L s t r B₀ C₀ β τ a o := by
  rcases o with p | g
  · obtain ⟨p', ⟨W⟩⟩ := T.num p a ha haM
    exact empty_cutoff_numerator L D hτ p p' a ha haM W
  · obtain ⟨g', ⟨W⟩, hc, hcR⟩ := T.den g a ha haM
    exact empty_cutoff_denominator L D hτ g g' a haM W hc hcR

end SkewRibbonRecognition.Comparison
