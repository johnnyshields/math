-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingWave2Range.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingWave2Range.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingWave2Range.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingWave2Landing
import SkewRibbonRecognition.Comparison.LandingWaveRange

/-!
# The denominator cutoff equation on the full ranges

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `app:first-responses`, `ph:gradient`,
equation `ph:ordinary-gradient`, for an outside denominator column `g`.

`landing_wave_denominator_range` reads `landing_wave_denominator_orientation` on the candidate lists
`x_j = j + 1`, `y_k = k` of the full ranges `1 ≤ j ≤ M`, `0 ≤ k < M` as `respPart + orientationSum`
of the difference array `landingArray` against the denominator responses `F_{G_g, n} = [u^n]
Θ_{g - δ}`, the returned coefficients and the shifted record variation `T'_n = ∂_g T_{n-(M-a)}`.
`landing_cutoff_denominator` sums it with the half-turn orientation: the cutoff equation
`∑ ΔA(j,k) ([k<a] - [M-a<j]) F_{G_g, j-k+a} + ∑_{m ≤ a} ∂_g T_m J_{a+τ+1-m} = 0`.

The effective current of the denominator wave chart (`DenWaveCurrent`) is the one hypothesis beyond
the baseline data; it is the denominator analogue of the wave currents of `landing_finite_block`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Endpoints

section Range

variable {L : LandingData}

/-- The denominator responses `F_{G_g, n} = [u^n] Θ_{g - δ}` of the wave-free chart at the outside
column `g`. -/
noncomputable def landingRespG (L : LandingData) (s t r : ℕ) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ)
    (g : OutsideG L.μ.E L.μ.width) (n : ℤ) : CoordField (LandingCoords L) :=
  coeffZ n (ordinaryFG (landingBaseAlphabet L s t) r s L.δ (fun b => (B₀ b : ℤ))
    (fun c => (C₀ c : ℤ)) g.val.toNat)

/-- The variation of the row record under the coordinate `g`, shifted by `u^{M-a}`:
`T'_n = ∂_g T_{n - (M - a)}` for `n ≥ M - a` and zero below. -/
noncomputable def waveRecordG (L : LandingData) (s t r : ℕ) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ)
    (β : ℕ) (g : OutsideG L.μ.E L.μ.width) (a : ℕ) (n : ℕ) : CoordField (LandingCoords L) :=
  if L.M - a ≤ n then partialField (landingGC L g) (landingRecord L s t r B₀ C₀ β (n - (L.M - a)))
  else 0

/-- **The effective current of the denominator wave chart at cutoff `a`**: the keyed difference
array of the full ranges is orthogonal to the compression of the whole chart with the wave
`T z^{(M - a) r + g}` added to the denominator, for every inverse of the wave denominator. -/
def DenWaveCurrent (L : LandingData) (s t r v : ℕ) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ) (Q : ℕ)
    (g : OutsideG L.μ.E L.μ.width) (a : ℕ) : Prop :=
  ∀ Ginv : PowerSeries (WaveRing (CoordField (LandingCoords L))),
    Ginv * waveG ((landingBaseG L s t : Polynomial (CoordField (LandingCoords L))) :
      PowerSeries (CoordField (LandingCoords L))) ((L.M - a) * r + g.val.toNat) = 1 →
    ∑ j : Fin L.M, ∑ k : Fin L.M, waveC (landingArray L s (j.val + 1) k.val) *
      actualCompress (waveLift ((landingBaseP L s : Polynomial (CoordField (LandingCoords L))) :
        PowerSeries (CoordField (LandingCoords L))) * Ginv) L.M r v s t B₀ C₀
        (fun j : Fin L.M => j.val + 1) (fun k : Fin L.M => k.val) Q j k = 0

set_option maxHeartbeats 1600000 in
/-- **The denominator wave orientation on the full ranges.** -/
theorem landing_wave_denominator_range (L : LandingData) {s t r v : ℕ} {k' : ℕ}
    {B₀ C₀ : Fin k' → ℕ} {Q β τ : ℕ} (H : BaselineHyp L s t r v B₀ C₀ Q β τ)
    (g : OutsideG L.μ.E L.μ.width) (a : ℕ) (haM : a ≤ L.M)
    (hcur : DenWaveCurrent L s t r v B₀ C₀ Q g a) :
    respPart (landingArray L s) (landingRespG L s t r B₀ C₀ g) L.M a
      + orientationSum (landingArray L s) (landingR L) (waveRecordG L s t r B₀ C₀ β g a) L.M τ
          false = 0 := by
  have hb := profile_flag_bounds (cellProfile L.V).2 L.M (span_profile_xi L)
  have hb' := profile_flag_bounds (cellProfile L.V').2 L.M (span_profile_xi' L)
  have := landing_wave_denominator_orientation (L := L) H.o H.hc H.hph H.hr H.hv B₀ C₀
    H.hBinj H.hCinj H.hρ H.hκ g a haM H.hBset H.hCset H.hlo H.hδ Q H.hQ β τ H.hβ H.hQβ H.hsβ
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

end Range

section Final

variable {L : LandingData}

/-- The half-turn landing carries the same denominator responses and the same variation of the row
record at the matching denominator input: a ring homomorphism transporting the data of
`RotTransport` and, at the inputs `g'` of the half-turn and `g` of the landing, the responses
`F_{G, n}` and the variation `∂ T`. -/
structure WaveRotTransportG (L : LandingData) (s t r : ℕ) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ) (β : ℕ)
    (g : OutsideG L.μ.E L.μ.width) (g' : OutsideG L.rotate.μ.E L.rotate.μ.width) (a : ℕ)
    extends RotTransport L s t r B₀ C₀ β where
  resp : ∀ n : ℤ, φ (landingRespG L.rotate s t r B₀ C₀ g' n) = landingRespG L s t r B₀ C₀ g n
  recVar : ∀ n : ℕ, φ (waveRecordG L.rotate s t r B₀ C₀ β g' a n) = waveRecordG L s t r B₀ C₀ β g a n

set_option maxHeartbeats 1600000 in
-- the coordinate fields of the two landings are elaborated side by side
/-- **The cutoff equation at a landing, denominator input.**  Summing the two coarse orientations
of the wave orientation: `∑_{j,k} ΔA(j,k) ([k<a] - [j > M - a]) F_{G_g, j-k+a} + ∑_{m=0}^{a} ∂_g T_m
J_{a+τ+1-m} = 0`, with `J_b = ∑_D C_{b,D} R_{D+b-1}` the Jacobi current of the difference array. -/
theorem landing_cutoff_denominator (L : LandingData) {s t r v : ℕ} {k' : ℕ}
    {B₀ C₀ : Fin k' → ℕ} {Q β τ : ℕ} (D : RotSameData L s t r v B₀ C₀ Q β τ) (hτ : τ ≤ 1)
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
  have E1 := landing_wave_denominator_range L D.H g a haM hcur
  have hMr : L.rotate.M = L.M := span_rotate
  have haM' : a ≤ L.rotate.M := by rw [hMr]; exact haM
  have E1r := landing_wave_denominator_range L.rotate D.Hrot g' a haM' hcurR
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

end Final

end SkewRibbonRecognition.Comparison
