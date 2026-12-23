-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingWaveRange.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingWaveRange.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingWaveRange.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingWaveLanding
import SkewRibbonRecognition.Comparison.LandingWaveCutoff
import SkewRibbonRecognition.Comparison.LandingGradient2Landing

/-!
# The numerator wave orientation on the full ranges

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `app:first-responses`, `ph:gradient`,
equation `ph:ordinary-gradient`.

`landing_wave_numerator_orientation` read on the candidate lists `x_j = j + 1`, `y_k = k` of the
full ranges `1 ≤ j ≤ M`, `0 ≤ k < M`, as `respPart + orientationSum` of the difference array
`landingArray` against the responses `F_n = [u^n] Λ_{p - δ}`, the returned coefficients and the
shifted record variation `T'_n = ∂_p T_{n-(M-a)}`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Endpoints

section Range

variable {K : Type*} [CommRing K]

/-- A sum over the candidate lists of the full ranges. -/
theorem sum_fin_ranges (M : ℕ) (f : ℕ → ℕ → K) :
    ∑ j : Fin M, ∑ k : Fin M, f (j.val + 1) k.val
      = ∑ j ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range M, f j k := by
  have h1 : ∀ j : ℕ, ∑ k : Fin M, f j k.val = ∑ k ∈ Finset.range M, f j k := fun j =>
    Fin.sum_univ_eq_sum_range (fun k => f j k) M
  simp only [h1]
  rw [Fin.sum_univ_eq_sum_range (fun j => ∑ k ∈ Finset.range M, f (j + 1) k) M]
  rw [Finset.range_eq_Ico]
  rw [Finset.sum_Ico_add' (fun j => ∑ k ∈ Finset.Ico 0 M, f j k) 0 M 1,
    Finset.Ico_add_one_right_eq_Icc]

end Range

section Landing

variable {L : LandingData}

/-- The responses `F_n = [u^n] Λ_{p - δ}` of the wave-free chart at the numerator input `p`. -/
noncomputable def landingResp (L : LandingData) (s t r : ℕ) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ)
    (p : OutsideP L.μ.E L.μ.width) (n : ℤ) : CoordField (LandingCoords L) :=
  coeffZ n (ordinaryFP (landingBaseAlphabet L s t) r s L.δ (fun b => (B₀ b : ℤ))
    (fun c => (C₀ c : ℤ)) p.val.toNat)

/-- The variation of the row record under the coordinate `p`, shifted by `u^{M-a}`:
`T'_n = ∂_p T_{n - (M - a)}` for `n ≥ M - a` and zero below. -/
noncomputable def waveRecord (L : LandingData) (s t r : ℕ) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ)
    (β : ℕ) (p : OutsideP L.μ.E L.μ.width) (a : ℕ) (n : ℕ) : CoordField (LandingCoords L) :=
  if L.M - a ≤ n then partialField (landingPC L p) (landingRecord L s t r B₀ C₀ β (n - (L.M - a)))
  else 0

/-- **The numerator wave orientation on the full ranges.** -/
theorem landing_wave_numerator_range (L : LandingData) {s t r v : ℕ} {k' : ℕ}
    {B₀ C₀ : Fin k' → ℕ} {Q β τ : ℕ} (H : BaselineHyp L s t r v B₀ C₀ Q β τ)
    (p : OutsideP L.μ.E L.μ.width) (a : ℕ) (ha : 1 ≤ a) (haM : a ≤ L.M) :
    respPart (landingArray L s) (landingResp L s t r B₀ C₀ p) L.M a
      + orientationSum (landingArray L s) (landingR L) (waveRecord L s t r B₀ C₀ β p a) L.M τ
          false = 0 := by
  have hb := profile_flag_bounds (cellProfile L.V).2 L.M (span_profile_xi L)
  have hb' := profile_flag_bounds (cellProfile L.V').2 L.M (span_profile_xi' L)
  have := landing_wave_numerator_orientation (L := L) H.o H.hcurE H.hc H.hph H.hr H.hv B₀ C₀
    H.hBinj H.hCinj H.hρ H.hκ p a ha haM H.hBset H.hCset H.hlo H.hδ Q H.hQ β τ H.hβ H.hQβ H.hsβ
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

end Landing

section Transport

variable {K K' : Type*} [CommRing K] [CommRing K']

theorem respPart_map (φ : K' →+* K) (a : ℕ → ℕ → K') (F : ℤ → K') (M a₀ : ℕ) :
    φ (respPart a F M a₀) = respPart (fun j k => φ (a j k)) (fun n => φ (F n)) M a₀ := by
  unfold respPart
  simp only [map_sum, map_mul, apply_ite φ, map_zero]

end Transport

section Final

variable {L : LandingData}

/-- The half-turn landing carries the same responses and the same variation of the row record at
the matching numerator input: a ring homomorphism transporting the data of `RotTransport` and, at
the inputs `p'` of the half-turn and `p` of the landing, the responses `F_n` and the variation
`∂ T`. -/
structure WaveRotTransport (L : LandingData) (s t r : ℕ) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ) (β : ℕ)
    (p : OutsideP L.μ.E L.μ.width) (p' : OutsideP L.rotate.μ.E L.rotate.μ.width) (a : ℕ)
    extends RotTransport L s t r B₀ C₀ β where
  resp : ∀ n : ℤ, φ (landingResp L.rotate s t r B₀ C₀ p' n) = landingResp L s t r B₀ C₀ p n
  recVar : ∀ n : ℕ, φ (waveRecord L.rotate s t r B₀ C₀ β p' a n) = waveRecord L s t r B₀ C₀ β p a n

set_option maxHeartbeats 1600000 in
-- the coordinate fields of the two landings are elaborated side by side
/-- **The cutoff equation at a landing, numerator input.**  Summing the two coarse orientations of
the wave orientation: `∑_{j,k} ΔA(j,k) ([k < a] - [j > M - a]) F_{j-k+a,p} + ∑_{m=0}^{a} ∂_p T_m
J_{a+τ+1-m} = 0`, with `J_b = ∑_D C_{b,D} R_{D+b-1}` the Jacobi current of the difference array. -/
theorem landing_cutoff_numerator (L : LandingData) {s t r v : ℕ} {k' : ℕ}
    {B₀ C₀ : Fin k' → ℕ} {Q β τ : ℕ} (D : RotSameData L s t r v B₀ C₀ Q β τ) (hτ : τ ≤ 1)
    (p : OutsideP L.μ.E L.μ.width) (p' : OutsideP L.rotate.μ.E L.rotate.μ.width) (a : ℕ)
    (ha : 1 ≤ a) (haM : a ≤ L.M) (W : WaveRotTransport L s t r B₀ C₀ β p p' a) :
    ∑ j ∈ Finset.Icc 1 L.M, ∑ k ∈ Finset.range L.M,
        landingArray L s j k * (((if k < a then 1 else 0) - (if L.M < j + a then 1 else 0)) *
          landingResp L s t r B₀ C₀ p ((j : ℤ) + a - k))
      + ∑ m ∈ Finset.range (a + 1),
        partialField (landingPC L p) (landingRecord L s t r B₀ C₀ β m) *
          jacobiForm (landingArray L s)
            (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M (a - m + 1 + τ) = 0 := by
  have E1 := landing_wave_numerator_range L D.H p a ha haM
  have hMr : L.rotate.M = L.M := span_rotate
  have haM' : a ≤ L.rotate.M := by rw [hMr]; exact haM
  have E1r := landing_wave_numerator_range L.rotate D.Hrot p' a ha haM'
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

end Final

end SkewRibbonRecognition.Comparison
