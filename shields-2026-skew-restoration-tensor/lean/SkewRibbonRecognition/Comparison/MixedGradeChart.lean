-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/MixedGradeChart.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/MixedGradeChart.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/MixedGradeChart.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.MixedGradeClip
import SkewRibbonRecognition.Comparison.MixedWaveOK

/-!
# The graded chart of a two-wave mixed landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient` (`ph:mixed-whole-gradient`):
the chart over the grading variable `ε` of a mixed landing with two formal waves of arbitrary
kinds.  The numerator is the grade-zero one; the denominator is the grade-zero one minus `ε` times
the returned shift, so `ε = 1` is the actual chart.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix SkewGluing Endpoints

section Eps

variable {L : LandingData}

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgMGC {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

local notation "F" => CoordField (LandingCoords L)

variable (L) in
/-- The denominator of the graded two-wave mixed chart. -/
noncomputable def mEpsG (M r s t : ℕ) (κ κ' : Bool) (e e' : ℕ) : ((WaveRing F)⟦X⟧)⟦X⟧ :=
  PowerSeries.map PowerSeries.C
      (waveGK ((baseGPoly L (landingX L) t : Polynomial F) : F⟦X⟧) κ κ' e e') -
    PowerSeries.C PowerSeries.X * PowerSeries.map PowerSeries.C (waveLift (landingRetS (L := L) M r s))

variable (L) in
/-- The numerator of the graded two-wave mixed chart, constant in the grading variable. -/
noncomputable def mEpsP (κ κ' : Bool) (e e' : ℕ) : ((WaveRing F)⟦X⟧)⟦X⟧ :=
  PowerSeries.map PowerSeries.C
    (wavePK ((landingNeutralP L : Polynomial F) : F⟦X⟧) κ κ' e e')

theorem coeff_mEpsG (M r s t : ℕ) (κ κ' : Bool) (e e' n : ℕ) :
    coeff n (mEpsG L M r s t κ κ' e e') =
      PowerSeries.C (coeff n (waveGK ((baseGPoly L (landingX L) t : Polynomial F) : F⟦X⟧)
        κ κ' e e')) - PowerSeries.X * PowerSeries.C
          (waveC ((returnedShift M r s (landingR L)).coeff n)) := by
  unfold mEpsG landingRetS
  rw [map_sub, PowerSeries.coeff_map, PowerSeries.coeff_C_mul, PowerSeries.coeff_map,
    coeff_waveLift, Polynomial.coeff_coe]

theorem coeff_mEpsP (κ κ' : Bool) (e e' n : ℕ) :
    coeff n (mEpsP L κ κ' e e') = PowerSeries.C (waveC ((landingNeutralP L).coeff n)
        + (if κ = true ∧ n = e then MvPowerSeries.X 0 else 0)
        + (if κ' = true ∧ n = e' then MvPowerSeries.X 1 else 0)) := by
  unfold mEpsP
  rw [PowerSeries.coeff_map, coeff_wavePK, Polynomial.coeff_coe]

theorem map_constantCoeff_mEpsG (M r s t : ℕ) (κ κ' : Bool) (e e' : ℕ) :
    PowerSeries.map PowerSeries.constantCoeff (mEpsG L M r s t κ κ' e e') =
      waveGK ((baseGPoly L (landingX L) t : Polynomial F) : F⟦X⟧) κ κ' e e' := by
  ext n
  rw [PowerSeries.coeff_map, coeff_mEpsG]
  simp

theorem map_constantCoeff_mEpsP (κ κ' : Bool) (e e' : ℕ) :
    PowerSeries.map PowerSeries.constantCoeff (mEpsP L κ κ' e e') =
      wavePK ((landingNeutralP L : Polynomial F) : F⟦X⟧) κ κ' e e' := by
  ext n
  rw [PowerSeries.coeff_map, coeff_mEpsP, coeff_wavePK, Polynomial.coeff_coe]
  simp

theorem isUnit_mEpsG {s t : ℕ} (M r : ℕ) (hr0 : 0 < r) (κ κ' : Bool) (e e' : ℕ) :
    IsUnit (mEpsG L M r s t κ κ' e e') := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have h0 : PowerSeries.constantCoeff (mEpsG L M r s t κ κ' e e') =
      PowerSeries.C (coeff 0 (waveGK ((baseGPoly L (landingX L) t : Polynomial F) : F⟦X⟧)
        κ κ' e e')) := by
    have hz := coeff_returnedShift_lt M r s (landingR L) (n := 0) (by omega)
    rw [Polynomial.coeff_coe] at hz
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_mEpsG, hz]
    simp
  rw [h0]
  refine (isUnit_of_isUnit_waveEv ?_).map PowerSeries.C
  have h1 := congrArg (PowerSeries.coeff 0) (map_waveEv_waveGK
    ((baseGPoly L (landingX L) t : Polynomial F) : F⟦X⟧) κ κ' e e')
  rw [PowerSeries.coeff_map, Polynomial.coeff_coe] at h1
  rw [h1]
  exact isUnit_iff_ne_zero.mpr (coeff_zero_baseGPoly_ne_zero t)

end Eps

section Letters

variable {L : LandingData}

local notation "F" => CoordField (LandingCoords L)

/-- **The graded letter equation of the mixed chart.**  At the letter positions `d r + s` the
denominator of the graded chart is minus the graded evaluation of the coherent letter. -/
theorem mEpsG_hlet (hc : L.μ.case = .d) {s t r : ℕ} (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
    (hr : (r : ℤ) = L.μ.period) (κ κ' : Bool) (e e' : ℕ)
    (hnw : ∀ d : ℕ, d ≤ L.M → ¬ (κ = false ∧ d * r + s = e)) (hnw' : ∀ d : ℕ, d ≤ L.M →
      ¬ (κ' = false ∧ d * r + s = e')) (x y : ℕ) (hyx : y ≤ x) (hxM : x ≤ L.M) :
    coeff ((x - y) * r + s) (mEpsG L L.M r s t κ κ' e e') =
      -gradedEval (landingEvMix L s) (coherentLetter ((x : ℤ) - y)) := by
  obtain ⟨d, rfl⟩ : ∃ d, x = y + d := ⟨x - y, by omega⟩
  rw [show y + d - y = d by omega, show ((y + d : ℕ) : ℤ) - y = d by push_cast; ring]
  have hact := landingBaseG_hlet_mixed (L := L) hc hph hr (y + d) y (by omega) hxM
  rw [show y + d - y = d by omega, show ((y + d : ℕ) : ℤ) - y = d by push_cast; ring,
    landingBaseG_eq_mixed _ _ (isMixed_of_d hc), Polynomial.coeff_coe, Polynomial.coeff_sub] at hact
  have hdM : d ≤ L.M := by omega
  rw [coeff_mEpsG, coeff_waveGK, if_neg (hnw d hdM), if_neg (hnw' d hdM), add_zero, add_zero,
    Polynomial.coeff_coe]
  have hrt : L.μ.period.toNat = r := by
    have := (period_span L.legal).1; omega
  rw [hrt] at hact
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hz := coeff_returnedShift_lt L.M r s (landingR L) (n := 0 * r + s) (by
      have := (period_span L.legal).1; omega)
    rw [Polynomial.coeff_coe] at hz
    simp only [Nat.cast_zero, coherentLetter, lt_self_iff_false, dite_false, dite_true,
      gradedEval_C] at hact ⊢
    rw [hz] at hact ⊢
    rw [evalOne_C] at hact
    have hb : (baseGPoly L (landingX L) t).coeff (0 * r + s) = -landingEvMix L s (MvPolynomial.X none) := by
      linear_combination hact
    rw [hb]
    simp
  · have hd0 : ¬ ((d : ℤ) < 0) := by omega
    have hd1 : ¬ ((d : ℤ) = 0) := by omega
    have hret : (returnedShift L.M r s (landingR L)).coeff (d * r + s) = landingR L d := by
      rw [show d * r + s = s + d * r by ring]
      exact coeff_returnedShift_at L.M r s _ (by have := (period_span L.legal).1; omega)
        (Finset.mem_Icc.mpr ⟨hd, hdM⟩)
    simp only [coherentLetter, hd0, hd1, dite_false, map_mul, gradedEval_X, gradedEval_C,
      evalOne_X, evalOne_C, one_mul, Int.toNat_natCast] at hact ⊢
    erw [landingEvMix_x] at hact ⊢
    rw [hret] at hact ⊢
    have hact2 : (baseGPoly L (landingX L) t).coeff (d * r + s) - landingR L d
        = -landingR L d := hact
    have hb : (baseGPoly L (landingX L) t).coeff (d * r + s) = 0 := by
      linear_combination hact2
    rw [hb]
    simp

end Letters

section Support

variable {L : LandingData}

local notation "F" => CoordField (LandingCoords L)

theorem shiftCoeff_mEpsG (M r s t : ℕ) (κ κ' : Bool) (e e' c y : ℕ)
    (h1 : κ = false → c ≤ y → y - c ≠ e) (h2 : κ' = false → c ≤ y → y - c ≠ e') :
    shiftCoeff (mEpsG L M r s t κ κ' e e') c y =
      PowerSeries.C (waveC (shiftCoeff ((baseGPoly L (landingX L) t : Polynomial F) : F⟦X⟧) c y))
        - PowerSeries.X * PowerSeries.C
          (waveC (shiftCoeff ((returnedShift M r s (landingR L) : Polynomial F) : F⟦X⟧) c y)) := by
  unfold shiftCoeff
  by_cases hc : c ≤ y
  · simp only [hc, if_true]
    rw [coeff_mEpsG, coeff_waveGK, if_neg (fun h => h1 h.1 hc h.2),
      if_neg (fun h => h2 h.1 hc h.2), add_zero, add_zero]
    simp only [Polynomial.coeff_coe]
  · simp [hc]

/-- **`hcoarse` on the graded two-wave mixed chart.** -/
theorem mEpsG_hcoarse (hc : L.μ.case = .d) {s t r v : ℕ} (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
    (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ)
    (hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, (B₀ i : ℤ) = y)
    (hκ : ∀ y, y ∈ nativeCols L.μ (t : ℤ) ↔ ∃ j, (C₀ j : ℤ) = y) (κ κ' : Bool) (e e' : ℕ)
    (hok : MixedWaveOK L.M r v s t B₀ C₀ κ e) (hok' : MixedWaveOK L.M r v s t B₀ C₀ κ' e')
    {m : Type*} [DecidableEq m] (ky : m → ℕ) (hky : Function.Injective ky) (k₀ k : m) :
    shiftCoeff (mEpsG L L.M r s t κ κ' e e') (ky k₀ * r) (ky k * r + t) =
      if k = k₀ then 1 else 0 := by
  classical
  obtain ⟨hr1, hsp⟩ := period_span L.legal
  have hnar := L.legal.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨hB, hC, hCt, hBX, hBX1, hCY, hCY1, hrt⟩ := mixed_flags_of_lists hc hph hr hv B₀ C₀ hρ hκ
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases L.legal hc hph
  have hvr : v < r := by omega
  have hact := landingBaseG_hcoarse_mixed (L := L) (v := v) hc hph hr ky hky k₀ k
  have hbase := mixed_hcoarse (L := L) t r v hr hv hvr (by omega) hrt ky hky k₀ k
  rw [landingBaseG_eq_mixed _ _ (isMixed_of_d hc)] at hact
  have hret : shiftCoeff ((returnedShift L.M r s (landingR L) : Polynomial F) : F⟦X⟧)
      (ky k₀ * r) (ky k * r + t) = 0 := by
    unfold shiftCoeff at hact hbase ⊢
    by_cases hle : ky k₀ * r ≤ ky k * r + t
    · simp only [hle, if_true, Polynomial.coeff_coe, Polynomial.coeff_sub] at hact hbase ⊢
      have hrt' : L.μ.period.toNat = r := by omega
      rw [hrt'] at hact
      rw [hbase] at hact
      linear_combination -hact
    · simp [hle]
  rw [shiftCoeff_mEpsG _ _ _ _ _ _ _ _ _ _ (fun h => (hok.2 h).2.1 _ _) (fun h => (hok'.2 h).2.1 _ _),
    hret, mixed_hcoarse (L := L) t r v hr hv hvr (by omega) hrt ky hky k₀ k]
  split_ifs <;> simp

/-- **`hfix` on the graded two-wave mixed chart.** -/
theorem mEpsP_hfix (hc : L.μ.case = .d) {s t r v : ℕ} (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
    (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ)
    (hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, (B₀ i : ℤ) = y)
    (hκ : ∀ y, y ∈ nativeCols L.μ (t : ℤ) ↔ ∃ j, (C₀ j : ℤ) = y) (κ κ' : Bool) (e e' : ℕ)
    (hok : MixedWaveOK L.M r v s t B₀ C₀ κ e) (hok' : MixedWaveOK L.M r v s t B₀ C₀ κ' e')
    {m : Type*} (ky : m → ℕ) (k₀ : m) (q : FixIdx L.M v B₀)
    (hq : ky k₀ * r ≤ q.1.1.val * r + B₀ q.1.2) :
    coeff (q.1.1.val * r + B₀ q.1.2 - ky k₀ * r) (mEpsP L κ κ' e e') = 0 := by
  have h0 := landingBaseP_hfix_mixed (L := L) hc hph hr hv B₀ C₀ hρ hκ ky k₀ q hq
  rw [Polynomial.coeff_coe, landingBaseP_eq_mixed s (isMixed_of_d hc)] at h0
  rw [coeff_mEpsP, h0, if_neg (fun h => (hok.1 h.1) _ q hq h.2),
    if_neg (fun h => (hok'.1 h.1) _ q hq h.2)]
  simp

end Support

section Records

variable {L : LandingData}

local notation "F" => CoordField (LandingCoords L)

/-- **`hY` on the graded two-wave mixed chart.** -/
theorem mEpsG_hY (hc : L.μ.case = .d) {s t r v : ℕ} (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
    (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ)
    (hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, (B₀ i : ℤ) = y)
    (hκ : ∀ y, y ∈ nativeCols L.μ (t : ℤ) ↔ ∃ j, (C₀ j : ℤ) = y)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (σ : Fin k') (hσ : C₀ σ = s) (κ κ' : Bool) (e e' : ℕ)
    (hok : MixedWaveOK L.M r v s t B₀ C₀ κ e) (hok' : MixedWaveOK L.M r v s t B₀ C₀ κ' e')
    {m : Type*} (ky : m → ℕ) (hky : ∀ k, ky k + 1 ≤ L.M) (k₀ : m) (n' : ℕ)
    (hn : coeff n' (mEpsG L L.M r s t κ κ' e e') ≠ 0) (hle : ky k₀ * r + n' ≤ L.M * r + v) :
    ∃ z, colVal (fun k => ky k * r + t)
      (fun q : FixIdx L.M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + n' := by
  obtain ⟨hr1, hsp⟩ := period_span L.legal
  have hnar := L.legal.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨hB, hC, hCt, hBX, hBX1, hCY, hCY1, hrt⟩ := mixed_flags_of_lists hc hph hr hv B₀ C₀ hρ hκ
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases L.legal hc hph
  have hvr : v < r := by omega
  by_cases hme : κ = false ∧ n' = e
  · obtain ⟨hκ0, rfl⟩ := hme
    obtain ⟨q, hq⟩ := (hok.2 hκ0).2.2 (ky k₀) (hky k₀) hle
    exact ⟨.inr q, hq⟩
  by_cases hme' : κ' = false ∧ n' = e'
  · obtain ⟨hκ0, rfl⟩ := hme'
    obtain ⟨q, hq⟩ := (hok'.2 hκ0).2.2 (ky k₀) (hky k₀) hle
    exact ⟨.inr q, hq⟩
  by_cases hb : (baseGPoly L (landingX L) t).coeff n' = 0
  · refine landingBaseG_hY_mixed (L := L) hc hph hr hv B₀ C₀ hρ hκ hlo σ hσ ky hky k₀ n' ?_ hle
    intro h0
    apply hn
    rw [Polynomial.coeff_coe, landingBaseG_eq_mixed _ _ (isMixed_of_d hc), Polynomial.coeff_sub,
      hb, zero_sub, neg_eq_zero, show L.μ.period.toNat = r by omega] at h0
    rw [coeff_mEpsG, coeff_waveGK, if_neg hme, if_neg hme', Polynomial.coeff_coe, hb, h0]
    simp
  · exact mixed_hY (L := L) t r v L.M hr hv hvr B₀ C₀ hlo hCY hCY1 ky hky k₀ n' hb

end Records

end SkewRibbonRecognition.Comparison
