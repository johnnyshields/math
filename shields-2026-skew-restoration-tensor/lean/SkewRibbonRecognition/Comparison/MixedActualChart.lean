-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/MixedActualChart.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/MixedActualChart.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/MixedActualChart.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.MixedChartCoeffs
import SkewRibbonRecognition.Comparison.MixedKeyedWaveCurrent
import SkewRibbonRecognition.Comparison.LandingBaselineEval
import SkewRibbonRecognition.Cofaces.LandingCurrent
import SkewRibbonRecognition.Comparison.LandingMixed5Units
import SkewRibbonRecognition.Comparison.LandingMixed4Flags

/-!
# The coherent evaluation at the actual mixed point

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:source-chart` and
`ph:mixed-whole-gradient` (mixed case): on the actual mixed chart the coherent letter `R_0 = \rho`
is the denominator coordinate with `G'_s = -R_0`, and `R_\ell = -G'_{s + \ell r}`.  The evaluation
`landingEvMix` sends `\rho` to minus the low denominator coordinate at `s` and `x_\ell` to the
returned coordinate `R_\ell`; it is injective, and reads the denominator coefficients at the
positions `d r + s`, `0 \le d \le M`, as `-` the coherent letters.

* `landingEvMix_injective`: the evaluation is injective.
* `coeff_landingBaseG_low_mixed`: `[z^s] G' = ` the low denominator coordinate at `s`.
* `landingBaseG_hlet_mixed`: the `hlet` input of the keyed mixed current, for the wave-free chart.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial SkewGluing Endpoints

variable (L : LandingData)

/-- The chart coordinates of the coherent letters at the mixed point: `\rho \mapsto G'_s`,
`x_\ell \mapsto R_\ell`. -/
def landingEvMixCoord (s : ℕ) : Option ℕ+ → LandingCoords L
  | none => .inr (.inr (.inl (.inr s)))
  | some ℓ => .inr (.inr (.inr ℓ))

theorem landingEvMixCoord_injective (s : ℕ) : Function.Injective (landingEvMixCoord L s) := by
  rintro (_ | a) (_ | b) h <;> simp_all [landingEvMixCoord, PNat.coe_inj]

/-- The sign change `\rho \mapsto -\rho` of the coherent coordinate ring. -/
noncomputable def rhoNeg : CoordRing →+* CoordRing :=
  (MvPolynomial.aeval (fun o : Option ℕ+ => if o = none then -(MvPolynomial.X o : CoordRing)
    else MvPolynomial.X o) : CoordRing →ₐ[ℚ] CoordRing).toRingHom

theorem rhoNeg_rhoNeg (p : CoordRing) : rhoNeg (rhoNeg p) = p := by
  have : (MvPolynomial.aeval (fun o : Option ℕ+ => if o = none then
        -(MvPolynomial.X o : CoordRing) else MvPolynomial.X o)).comp
      (MvPolynomial.aeval (fun o : Option ℕ+ => if o = none then
        -(MvPolynomial.X o : CoordRing) else MvPolynomial.X o)) = AlgHom.id ℚ CoordRing := by
    apply MvPolynomial.algHom_ext
    intro o
    by_cases h : o = none
    · subst h; simp
    · simp [h]
  exact congrArg (fun f : CoordRing →ₐ[ℚ] CoordRing => f p) this

theorem rhoNeg_injective : Function.Injective rhoNeg :=
  Function.LeftInverse.injective rhoNeg_rhoNeg

/-- The evaluation of the coherent coordinates at the actual mixed point:
`\rho \mapsto -G'_s`, `x_\ell \mapsto R_\ell`. -/
noncomputable def landingEvMix (s : ℕ) : CoordRing →+* CoordField (LandingCoords L) :=
  ((algebraMap (MvPolynomial (LandingCoords L) ℚ) (CoordField (LandingCoords L))).comp
    (MvPolynomial.rename (landingEvMixCoord L s)).toRingHom).comp rhoNeg

theorem landingEvMix_injective (s : ℕ) : Function.Injective (landingEvMix L s) :=
  ((IsFractionRing.injective _ _).comp (MvPolynomial.rename_injective _
    (landingEvMixCoord_injective L s))).comp rhoNeg_injective

theorem landingEvMix_rho (s : ℕ) :
    landingEvMix L s (MvPolynomial.X none)
      = -landingX L (.inr (.inr (.inl (.inr s)))) := by
  simp [landingEvMix, rhoNeg, landingEvMixCoord, landingX, coordElt]

theorem landingEvMix_x (s : ℕ) (ℓ : ℕ+) :
    landingEvMix L s (MvPolynomial.X (some ℓ)) = landingR L ℓ := by
  simp [landingEvMix, rhoNeg, landingEvMixCoord, landingR, landingX, coordElt]

variable {L}

section Coeffs

variable (hc : L.μ.case = .d)
include hc

/-- **The low denominator coordinate at `s`** is the coefficient of `z^s` of `G'`. -/
theorem coeff_landingBaseG_low_mixed {s t : ℕ} (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) :
    (landingBaseG L s t).coeff s = landingX L (.inr (.inr (.inl (.inr s)))) := by
  classical
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨hYs, -, -, -⟩ := mixed_slots hl hc hph
  have hN := span_landing (L := L)
  obtain ⟨hr1, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hsY : (s : ℤ) ∈ betaY L.μ.E := (mem_betaY_iff_Yw hJ _).2 ⟨by omega, by omega, hYs⟩
  have hlow : s ∈ lowGPositions L t := by
    simp only [lowGPositions, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by omega, hsY⟩
  have hr0 : 0 < L.μ.period.toNat := by omega
  have hlowsum : ∑ k ∈ lowGPositions L t,
      (C (landingX L (.inr (.inr (.inl (.inr k))))) * X ^ k :
        (CoordField (LandingCoords L))[X]).coeff s
      = landingX L (.inr (.inr (.inl (.inr s)))) := by
    rw [Finset.sum_eq_single s]
    · simp [coeff_C_mul_X_pow]
    · intro k _ hk
      rw [coeff_C_mul_X_pow, if_neg (Ne.symm hk)]
    · intro h; exact absurd hlow h
  have hout : ∑ g : OutsideG L.μ.E L.μ.width,
      (C (landingX L (landingGC L g)) * X ^ g.val.toNat :
        (CoordField (LandingCoords L))[X]).coeff s = 0 :=
    Finset.sum_eq_zero fun g _ => by
      rw [coeff_C_mul_X_pow, if_neg]
      have hg := g.2
      simp only [availableCols, Finset.mem_filter, Finset.mem_Ioo] at hg
      omega
  have hret : (returnedShift L.M L.μ.period.toNat s (landingR L)).coeff s = 0 :=
    coeff_returnedShift_of_not L.M L.μ.period.toNat s _ fun j hj h => by
      have := (Finset.mem_Icc.mp hj).1
      have : 0 < j * L.μ.period.toNat := Nat.mul_pos (by omega) hr0
      omega
  unfold landingBaseG
  rw [if_pos (isMixed_of_d hc), Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_X_pow, finset_sum_coeff, finset_sum_coeff, hlowsum, hout, hret,
    if_neg (by omega)]
  simp

/-- **`hlet` of the keyed mixed current, on the wave-free chart.**  The coefficient of `G'` at
`(x - y) r + s` is minus the coherent letter `R_{x - y}`. -/
theorem landingBaseG_hlet_mixed {s t r : ℕ} (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
    (hr : (r : ℤ) = L.μ.period) (x y : ℕ) (hyx : y ≤ x) (hxM : x ≤ L.M) :
    PowerSeries.coeff ((x - y) * r + s) ((landingBaseG L s t : Polynomial _) : PowerSeries _)
      = -evalOne (landingEvMix L s) (coherentLetter ((x : ℤ) - y)) := by
  have hrt : L.μ.period.toNat = r := by omega
  rw [Polynomial.coeff_coe]
  rcases Nat.eq_zero_or_pos (x - y) with h0 | hd
  · rw [h0, zero_mul, zero_add, coeff_landingBaseG_low_mixed hc hph]
    have : ((x : ℤ) - y) = 0 := by omega
    simp [coherentLetter, this, landingEvMix_rho]
  · have hb := coeff_landingBaseG_block_mixed (L := L) hc (s := (s : ℤ)) (t := (t : ℤ)) hph
      (x - y) hd (by omega)
    simp only [Int.toNat_natCast, hrt] at hb
    rw [hb]
    have hd0 : ¬ (((x : ℤ) - y) < 0) := by omega
    have hd1 : ¬ (((x : ℤ) - y) = 0) := by omega
    simp only [coherentLetter, hd0, hd1, dite_false, map_mul, evalOne_X, evalOne_C, one_mul]
    congr 1
    have e : ((x : ℤ) - y).toNat = x - y := by omega
    convert (landingEvMix_x L s ⟨x - y, hd⟩).symm using 3
    · rfl
    · exact congrArg some (PNat.eq e)

end Coeffs

section Generic

/-- **The actual mixed denominator** is the wave-free grade-zero denominator minus the returned
shift. -/
theorem landingBaseG_eq_mixed (s t : ℕ) (hmix : L.μ.case.IsMixed) :
    landingBaseG L s t
      = baseGPoly L (landingX L) t - returnedShift L.M L.μ.period.toNat s (landingR L) := by
  unfold landingBaseG baseGPoly
  rw [if_pos hmix]

/-- **The actual mixed numerator** is the grade-zero numerator. -/
theorem landingBaseP_eq_mixed (s : ℕ) (hmix : L.μ.case.IsMixed) :
    landingBaseP L s = landingNeutralP L := by
  unfold landingBaseP landingNeutralP
  rw [if_pos hmix, add_zero]

/-- The low coefficients of a quotient depend only on the low coefficients of the divisor. -/
theorem coeff_quot_congr {K : Type*} [CommRing K] (P G Gn Gi Gni : PowerSeries K)
    (hGi : Gi * G = 1) (hGni : Gni * Gn = 1) {N n : ℕ} (hn : n < N)
    (hD : ∀ i, i < N → PowerSeries.coeff i G = PowerSeries.coeff i Gn) :
    PowerSeries.coeff n (P * Gi) = PowerSeries.coeff n (P * Gni) := by
  have h : P * Gi - P * Gni = (Gn - G) * (P * Gi * Gni) := by
    linear_combination (-(P * Gi)) * hGni + (P * Gni) * hGi
  have h0 : PowerSeries.coeff n ((Gn - G) * (P * Gi * Gni)) = 0 :=
    coeff_mul_lt_of_coeff_lt (Gn - G) _ (N := N) (fun i hi => by
      rw [map_sub, hD i hi, sub_self]) hn
  rw [← h] at h0
  rw [map_sub] at h0
  exact sub_eq_zero.mp h0

end Generic

section Units

variable (L) in
/-- The alphabet `P'/G'` of the wave-free actual chart. -/
noncomputable def mixedActualH (s t : ℕ) : PowerSeries (CoordField (LandingCoords L)) :=
  (landingBaseP L s : PowerSeries (CoordField (LandingCoords L))) *
    (landingBaseG L s t : PowerSeries (CoordField (LandingCoords L)))⁻¹

variable (hc : L.μ.case = .d)
include hc

/-- **The fixed blocks at the actual mixed alphabet are units.**  The returned shift of the
denominator starts at `z^{r + s}`, so the alphabet agrees with the grade-zero one below `r`, where
the fixed blocks read it. -/
theorem mixed_actual_fixed_units {s t : ℕ} (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) {r v : ℕ}
    (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ)
    (hBinj : Function.Injective B₀) (hCinj : Function.Injective C₀)
    (hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, (B₀ i : ℤ) = y)
    (hκ : ∀ y, y ∈ nativeCols L.μ (t : ℤ) ↔ ∃ j, (C₀ j : ℤ) = y)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) :
    IsUnit (fixedBlock (alphabet (mixedActualH L s t)) r
        (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))).det ∧
    IsUnit (actualFixed (mixedActualH L s t) L.M r v B₀ C₀).det := by
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hr1, hsp⟩ := period_span hl
  have hmix := isMixed_of_d hc
  have hrt : L.μ.period.toNat = r := by omega
  obtain ⟨hB, -⟩ := mixed_flags_of_lists hc hph hr hv B₀ C₀ hρ hκ
  obtain ⟨h1, h2⟩ := mixed_fixed_units hc hph L.M r v hr hv B₀ C₀ hBinj hCinj hρ hκ hlo
  have hG0 : PowerSeries.constantCoeff (landingBaseG L s t : PowerSeries (CoordField (LandingCoords L))) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
    simpa using coeff_landingBaseG_zero_ne_mixed (L := L) hc hph
  have hGn0 : PowerSeries.constantCoeff
      (baseGPoly L (landingX L) t : PowerSeries (CoordField (LandingCoords L))) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
    exact coeff_zero_baseGPoly_ne_zero t
  have hHH : ∀ n, n < r → PowerSeries.coeff n (mixedActualH L s t) =
      PowerSeries.coeff n (mixedNeutralH L t) := fun n hn => by
    unfold mixedActualH
    rw [landingBaseP_eq_mixed s hmix]
    refine coeff_quot_congr _ (landingBaseG L s t : PowerSeries (CoordField (LandingCoords L)))
      (baseGPoly L (landingX L) t : PowerSeries (CoordField (LandingCoords L))) _ _
      (PowerSeries.inv_mul_cancel _ hG0) (PowerSeries.inv_mul_cancel _ hGn0) hn ?_
    intro i hi
    rw [landingBaseG_eq_mixed s t hmix, Polynomial.coeff_coe, Polynomial.coeff_coe,
      Polynomial.coeff_sub, coeff_returnedShift_of_not L.M L.μ.period.toNat s _ fun j hj h => ?_,
      sub_zero]
    rw [hrt] at h
    have := (Finset.mem_Icc.mp hj).1
    have : r ≤ j * r := Nat.le_mul_of_pos_left r (by omega)
    omega
  refine ⟨fixedBlock_isUnit_congr _ _ r B₀ C₀ hB hHH ?_, ?_⟩
  · exact h1
  · rw [actualFixed_det_congr _ (mixedNeutralH L t) L.M r v B₀ C₀ hB hHH]; exact h2

end Units

section Support

variable (hc : L.μ.case = .d)
include hc

/-- **`hcoarse` on the wave-free actual mixed chart.**  The record `z^{k₀ r} G'` has coefficient
`[k = k₀]` at the coarse columns `k r + t`. -/
theorem landingBaseG_hcoarse_mixed {s t r v : ℕ} (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
    (hr : (r : ℤ) = L.μ.period) {m : Type*} [DecidableEq m] (ky : m → ℕ)
    (hky : Function.Injective ky)
    (k₀ k : m) :
    shiftCoeff (landingBaseG L s t : PowerSeries (CoordField (LandingCoords L)))
        (ky k₀ * r) (ky k * r + t) = if k = k₀ then 1 else 0 := by
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨hr1, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hrt : L.μ.period.toNat = r := by omega
  unfold shiftCoeff
  rw [Polynomial.coeff_coe]
  by_cases hkk : k = k₀
  · subst hkk
    rw [if_pos (by omega), if_pos rfl, show ky k * r + t - ky k * r = t by omega]
    have := coeff_landingBaseG_t_mixed (L := L) hc hph
    simpa using this
  · rw [if_neg hkk]
    split_ifs with hle
    · have hlt : ky k₀ < ky k := by
        by_contra hh
        have hne : ky k ≠ ky k₀ := fun h => hkk (hky h)
        have : (ky k + 1) * r ≤ ky k₀ * r := Nat.mul_le_mul_right r (by omega)
        rw [add_mul] at this; omega
      obtain ⟨d, hd⟩ : ∃ d, ky k = ky k₀ + d ∧ 1 ≤ d := ⟨ky k - ky k₀, by omega, by omega⟩
      have he : ky k * r + t - ky k₀ * r = d * r + t := by
        rw [hd.1, add_mul]; omega
      rw [he]
      have := coeff_landingBaseG_tblock_mixed (L := L) hc hph d hd.2
      simpa [hrt] using this
    · rfl

/-- **`hfix` on the wave-free actual mixed chart.**  The numerator vanishes at every fixed row met
by a record. -/
theorem landingBaseP_hfix_mixed {s t r v : ℕ} (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
    (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ)
    (hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, (B₀ i : ℤ) = y)
    (hκ : ∀ y, y ∈ nativeCols L.μ (t : ℤ) ↔ ∃ j, (C₀ j : ℤ) = y)
    {m : Type*} (ky : m → ℕ) (k₀ : m) (q : FixIdx L.M v B₀)
    (hq : ky k₀ * r ≤ q.1.1.val * r + B₀ q.1.2) :
    PowerSeries.coeff (q.1.1.val * r + B₀ q.1.2 - ky k₀ * r)
      (landingBaseP L s : PowerSeries (CoordField (LandingCoords L))) = 0 := by
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hr1, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨hB, hC, hCt, hBX, hBX1, hCY, hCY1, hrt⟩ := mixed_flags_of_lists hc hph hr hv B₀ C₀ hρ hκ
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  have hvr : v < r := by omega
  rw [Polynomial.coeff_coe, landingBaseP_eq_mixed s (isMixed_of_d hc)]
  exact neutral_hnull r v L.M hr hv hvr B₀ hB hBX hBX1 ky k₀ q hq

/-- **`hY` on the wave-free actual mixed chart.**  Every position of the support of the record
`z^{k₀ r} G'` inside the source is a source column: the grade-zero positions as for the neutral
chart, and the returned position `s + j r` is the baseline column `(k₀ + j, σ)`. -/
theorem landingBaseG_hY_mixed {s t r v : ℕ} (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
    (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ)
    (hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, (B₀ i : ℤ) = y)
    (hκ : ∀ y, y ∈ nativeCols L.μ (t : ℤ) ↔ ∃ j, (C₀ j : ℤ) = y)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (σ : Fin k') (hσ : C₀ σ = s)
    {m : Type*} (ky : m → ℕ) (hky : ∀ k, ky k + 1 ≤ L.M) (k₀ : m) (n' : ℕ)
    (hn : PowerSeries.coeff n' (landingBaseG L s t : PowerSeries (CoordField (LandingCoords L)))
      ≠ 0) (hle : ky k₀ * r + n' ≤ L.M * r + v) :
    ∃ z, colVal (fun k => ky k * r + t)
      (fun q : FixIdx L.M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + n' := by
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hr1, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨hB, hC, hCt, hBX, hBX1, hCY, hCY1, hrt⟩ := mixed_flags_of_lists hc hph hr hv B₀ C₀ hρ hκ
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  have hvr : v < r := by omega
  have hrt' : L.μ.period.toNat = r := by omega
  rw [Polynomial.coeff_coe] at hn
  by_cases hret : ∃ j, 1 ≤ j ∧ j ≤ L.M ∧ n' = s + j * r
  · obtain ⟨j, hj1, hjM, rfl⟩ := hret
    have hx : ky k₀ + j ≤ L.M := by
      by_contra hh
      have : (L.M + 1) * r ≤ (ky k₀ + j) * r := Nat.mul_le_mul_right r (by omega)
      rw [add_mul, add_mul] at this
      nlinarith
    refine ⟨.inr ⟨(⟨ky k₀ + j, by omega⟩, σ), Or.inr ((hlo σ).mpr (by omega))⟩, ?_⟩
    simp only [colVal, Sum.elim_inr]
    rw [hσ]; ring
  · refine mixed_hY (L := L) t r v L.M hr hv hvr B₀ C₀ hlo hCY hCY1 ky hky k₀ n' ?_
    intro h0
    apply hn
    rw [landingBaseG_eq_mixed s t (isMixed_of_d hc), Polynomial.coeff_sub, h0,
      coeff_returnedShift_of_not L.M L.μ.period.toNat s _ fun j hj h => hret ⟨j, ?_, ?_, ?_⟩,
      sub_zero]
    · exact (Finset.mem_Icc.mp hj).1
    · exact (Finset.mem_Icc.mp hj).2
    · rw [h, hrt']

end Support

end SkewRibbonRecognition.Comparison
