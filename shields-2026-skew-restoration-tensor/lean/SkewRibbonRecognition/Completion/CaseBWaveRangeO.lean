-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/CaseBWaveRangeO.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/CaseBWaveRangeO.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/CaseBWaveRangeO.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.CaseBWaveOrientO
import SkewRibbonRecognition.Comparison.LandingEmptyCutoff
import SkewRibbonRecognition.Comparison.LandingWave2Range

/-!
# The wave orientations on the full ranges, for the opposite field

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `app:first-responses` and `ph:gradient`
(equations `ph:ordinary-baseline`, `ph:ordinary-gradient`) for the opposite field over the coarse
pair `(V†, V'†)`.  Source: `DenWaveCurrent` (`Comparison/LandingWave2Range.lean`) and
`empty_wave_numerator_range`, `empty_wave_denominator_range` (`Comparison/LandingEmptyCutoff.lean`),
with the case-(a) phase pair `(s, t)` read as `(t, s)` and the difference array `landingArray`
replaced by `landingArrayO`.  The phase `v - t` is not used.

* `DenWaveCurrentO`: the effective current of the denominator wave chart of the opposite field.
* `empty_wave_numerator_rangeBO`, `empty_wave_denominator_rangeBO`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Endpoints

/-- **The effective current of the denominator wave chart at cutoff `a`**: the keyed difference
array of the full ranges is orthogonal to the compression of the whole chart with the wave
`T z^{(M - a) r + g}` added to the denominator, for every inverse of the wave denominator. -/
def DenWaveCurrentO (L : LandingData) (t s r v : ℕ) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ) (Q : ℕ)
    (g : OutsideG L.μ.E L.μ.width) (a : ℕ) : Prop :=
  ∀ Ginv : PowerSeries (WaveRing (CoordField (LandingCoords L))),
    Ginv * waveG ((landingBaseG L t s : Polynomial (CoordField (LandingCoords L))) :
      PowerSeries (CoordField (LandingCoords L))) ((L.M - a) * r + g.val.toNat) = 1 →
    ∑ j : Fin L.M, ∑ k : Fin L.M, waveC (landingArrayO L t (j.val + 1) k.val) *
      actualCompress (waveLift ((landingBaseP L t : Polynomial (CoordField (LandingCoords L))) :
        PowerSeries (CoordField (LandingCoords L))) * Ginv) L.M r v t s B₀ C₀
        (fun j : Fin L.M => j.val + 1) (fun k : Fin L.M => k.val) Q j k = 0

set_option maxHeartbeats 1600000 in
-- the coordinate fields of the two landings are elaborated side by side
/-- **The numerator wave orientation on the full ranges.** -/
theorem empty_wave_numerator_rangeBO (L : LandingData) {t s r v : ℕ} {k' : ℕ}
    {B₀ C₀ : Fin k' → ℕ} {Q β τ : ℕ} (H : EmptyBaselineHypB L t s r v B₀ C₀ Q β τ)
    (p : OutsideP L.μ.E L.μ.width) (a : ℕ) (ha : 1 ≤ a) (haM : a ≤ L.M) :
    respPart (landingArrayO L t) (landingResp L t s r B₀ C₀ p) L.M a
      + orientationSum (landingArrayO L t) (landingR L) (waveRecord L t s r B₀ C₀ β p a) L.M τ
          false = 0 := by
  have hb := profile_flag_bounds (cellProfile (antitranspose L.V)).2 L.M (oppPair_data L).2.2.1
  have hb' := profile_flag_bounds (cellProfile (antitranspose L.V')).2 L.M (oppPair_data L).2.2.2.1
  have := landing_wave_numerator_orientation_noδBO (L := L) H.o H.hcurE H.hc H.hph H.hW H.hr H.hv B₀ C₀
    H.hBinj H.hCinj H.hρ H.hκ p a ha haM H.hBset H.hCset H.hlo Q H.hQ β τ H.hβ H.hQβ H.hsβ
    (m := Fin L.M) (fun j => j.val + 1) (fun k => k.val)
    (fun a b h => Fin.ext (by simpa using h)) (fun j => by omega)
    (fun j => by have := j.2; omega) (fun a b h => Fin.ext h) (fun k => by have := k.2; omega)
    (fun x hx => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨h1, h2⟩ := hb.1 i
      exact ⟨⟨((cellProfile (antitranspose L.V)).2.xi i).toNat - 1, by omega⟩, by simp; omega⟩)
    (fun y hy => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨h1, h2⟩ := hb.2 i
      exact ⟨⟨((cellProfile (antitranspose L.V)).2.zeta i).toNat, by omega⟩, by simp; omega⟩)
    (fun x hx => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨h1, h2⟩ := hb'.1 i
      exact ⟨⟨((cellProfile (antitranspose L.V')).2.xi i).toNat - 1, by omega⟩, by simp; omega⟩)
    (fun y hy => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨h1, h2⟩ := hb'.2 i
      exact ⟨⟨((cellProfile (antitranspose L.V')).2.zeta i).toNat, by omega⟩, by simp; omega⟩)
  have h2 := sum_fin_ranges L.M (fun j k => landingArrayO L t j k *
    ((if a ≤ k then landingResp L t s r B₀ C₀ p ((j : ℤ) + a - k) else 0)
      + ∑ ℓ ∈ Finset.Icc 1 L.M, landingR L ℓ *
        (if L.M + τ ≤ ℓ + k ∧ ℓ + k - (L.M + τ) ≤ j then
          (if L.M - a ≤ j - (ℓ + k - (L.M + τ)) then
            partialField (landingPC L p) (landingRecord L t s r B₀ C₀ β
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
/-- **The denominator wave orientation on the full ranges.** -/
theorem empty_wave_denominator_rangeBO (L : LandingData) {t s r v : ℕ} {k' : ℕ}
    {B₀ C₀ : Fin k' → ℕ} {Q β τ : ℕ} (H : EmptyBaselineHypB L t s r v B₀ C₀ Q β τ)
    (g : OutsideG L.μ.E L.μ.width) (a : ℕ) (haM : a ≤ L.M)
    (hcur : DenWaveCurrentO L t s r v B₀ C₀ Q g a) :
    respPart (landingArrayO L t) (landingRespG L t s r B₀ C₀ g) L.M a
      + orientationSum (landingArrayO L t) (landingR L) (waveRecordG L t s r B₀ C₀ β g a) L.M τ
          false = 0 := by
  have hb := profile_flag_bounds (cellProfile (antitranspose L.V)).2 L.M (oppPair_data L).2.2.1
  have hb' := profile_flag_bounds (cellProfile (antitranspose L.V')).2 L.M (oppPair_data L).2.2.2.1
  have := landing_wave_denominator_orientation_noδBO (L := L) H.o H.hc H.hph H.hW H.hr H.hv B₀ C₀
    H.hBinj H.hCinj H.hρ H.hκ g a haM H.hBset H.hCset H.hlo Q H.hQ β τ H.hβ H.hQβ H.hsβ
    (m := Fin L.M) (fun j => j.val + 1) (fun k => k.val) (fun j => by omega)
    (fun j => by have := j.2; omega) (fun a b h => Fin.ext h) (fun k => by have := k.2; omega)
    hcur
  have h2 := sum_fin_ranges L.M (fun j k => landingArrayO L t j k *
    ((if a ≤ k then landingRespG L t s r B₀ C₀ g ((j : ℤ) + a - k) else 0)
      + ∑ ℓ ∈ Finset.Icc 1 L.M, landingR L ℓ *
        (if L.M + τ ≤ ℓ + k ∧ ℓ + k - (L.M + τ) ≤ j then
          (if L.M - a ≤ j - (ℓ + k - (L.M + τ)) then
            partialField (landingGC L g) (landingRecord L t s r B₀ C₀ β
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

end SkewRibbonRecognition.Comparison
