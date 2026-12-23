-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ChartBaseMixed.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ChartBaseMixed.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ChartBaseMixed.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ChartBaseSystem

/-!
# Coefficients of the wave-free mixed chart

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:source-chart`, `ph:zero-matrix`): at a mixed landing the
wave-free numerator `P'` has no returned part and vanishes at every row of `J`, while the
wave-free denominator `G'` is supported on the columns of `J` together with the returned
position `r + s`, where its coefficient is `-R_1`.

* `coeff_landingBaseP_row_mixed`: `[z^x] P' = 0` for every row `x` of `J` below `2r`.
* `coeff_landingBaseG_support_mixed`: `[z^y] G' = 0` off the columns of `J` and `r + s`.
* `coeff_landingBaseG_returned_mixed`: `[z^{r+s}] G' = -R_1`.
* `coeff_landingBaseG_t_mixed`, `coeff_landingBaseG_zero_ne_mixed`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison

section Row

variable {L : LandingData} (hc : L.μ.case = .d) {s : ℕ}
include hc

theorem coeff_landingBaseP_row_mixed (x : ℕ) (hxX : (x : ℤ) ∈ betaX L.μ.E) :
    (landingBaseP L s).coeff x = 0 := by
  classical
  unfold landingBaseP
  rw [if_pos (isMixed_of_d hc), add_zero, Polynomial.coeff_add]
  have h1 : (∑ k ∈ lowPPositions L, C (landingX L (.inr (.inr (.inl (.inl k))))) * X ^ k).coeff x
      = 0 := by
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Polynomial.coeff_C_mul_X_pow, if_neg]
    rintro rfl
    simp only [lowPPositions, Finset.mem_filter] at hk
    exact hk.2 hxX
  have h2 : (∑ p : OutsideP L.μ.E L.μ.width,
      C (landingX L (landingPC L p)) * X ^ p.val.toNat).coeff x = 0 := by
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow, if_neg]
    intro hxp
    have hp := p.2
    simp only [availableRows, Finset.mem_filter, Finset.mem_Ioo] at hp
    have hpos : 0 < p.val := by
      have := hp.1.1
      have : (0 : ℤ) ≤ L.μ.width := by positivity
      omega
    have : (x : ℤ) = p.val := by rw [hxp]; exact Int.toNat_of_nonneg hpos.le
    exact hp.2 (this ▸ hxX)
  rw [h1, h2, zero_add]

end Row

section Denominator

variable {L : LandingData} (hc : L.μ.case = .d) {s t : ℤ} (hph : L.μ.HasPhases s t)
include hc hph

/-- The sum of the low and outside denominator terms is supported on the columns of `J`. -/
theorem coeff_landingBaseG_core_support (y : ℕ) (hy : (y : ℤ) ∉ betaY L.μ.E) :
    (∑ k ∈ lowGPositions L t.toNat,
        C (landingX L (.inr (.inr (.inl (.inr k))))) * X ^ k +
      ∑ g : OutsideG L.μ.E L.μ.width, C (landingX L (landingGC L g)) * X ^ g.val.toNat).coeff y
      = 0 := by
  classical
  rw [Polynomial.coeff_add]
  have e2 : (∑ k ∈ lowGPositions L t.toNat,
      C (landingX L (.inr (.inr (.inl (.inr k))))) * X ^ k).coeff y = 0 := by
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Polynomial.coeff_C_mul_X_pow, if_neg]
    rintro rfl
    simp only [lowGPositions, Finset.mem_filter] at hk
    exact hy hk.2.2
  have e3 : (∑ g : OutsideG L.μ.E L.μ.width,
      C (landingX L (landingGC L g)) * X ^ g.val.toNat).coeff y = 0 := by
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun g _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow, if_neg]
    intro hyg
    have hg := g.2
    simp only [availableCols, Finset.mem_filter, Finset.mem_Ioo] at hg
    have hpos : 0 < g.val := by
      have := hg.1.1
      have : (0 : ℤ) ≤ L.μ.width := by positivity
      omega
    have : (y : ℤ) = g.val := by rw [hyg]; exact Int.toNat_of_nonneg hpos.le
    exact hy (this ▸ hg.2)
  rw [e2, e3, add_zero]

/-- The base denominator vanishes off the columns of `J` and the returned position `r + s`
below `2r`. -/
theorem coeff_landingBaseG_support_mixed (y : ℕ) (hy : (y : ℤ) ∉ betaY L.μ.E)
    (hyr : y ≠ s.toNat + L.μ.period.toNat) (hy2 : y < 2 * L.μ.period.toNat) :
    (landingBaseG L s.toNat t.toNat).coeff y = 0 := by
  classical
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨-, hYt, -, -⟩ := mixed_slots hl hc hph
  obtain ⟨hr1, hsp⟩ := period_span hl
  have htz : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg ht0
  have htY : t ∈ betaY L.μ.E := (mem_betaY_iff_Yw hJ t).2 ⟨ht0, by omega, hYt⟩
  unfold landingBaseG
  rw [if_pos (isMixed_of_d hc), Polynomial.coeff_sub,
    coeff_returnedShift_low _ _ _ _ (by have := L.span_ge; unfold LandingData.M; omega) hy2,
    if_neg (by omega), sub_zero, add_assoc, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    coeff_landingBaseG_core_support hc hph y hy]
  rw [if_neg]; · simp
  rintro rfl; exact hy (by rw [htz]; exact htY)

/-- The base denominator is `-R_1` at the returned position `r + s`. -/
theorem coeff_landingBaseG_returned_mixed :
    (landingBaseG L s.toNat t.toNat).coeff (s.toNat + L.μ.period.toNat) =
      - landingR L 1 := by
  classical
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨-, -, hYrs, -⟩ := mixed_slots hl hc hph
  obtain ⟨hr1, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hsz : ((s.toNat : ℕ) : ℤ) = s := Int.toNat_of_nonneg (by omega)
  have hnY : ((s.toNat + L.μ.period.toNat : ℕ) : ℤ) ∉ betaY L.μ.E := fun h =>
    by have := ((mem_betaY_iff_Yw hJ _).1 h).2.2; push_cast at this; rw [hsz, hrz, add_comm] at this
       omega
  unfold landingBaseG
  rw [if_pos (isMixed_of_d hc), Polynomial.coeff_sub,
    coeff_returnedShift_low _ _ _ _ (by have := L.span_ge; unfold LandingData.M; omega)
      (by omega), if_pos rfl, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_pow]
  have := coeff_landingBaseG_core_support hc hph (s.toNat + L.μ.period.toNat) hnY
  rw [Polynomial.coeff_add] at this
  rw [if_neg (by omega), zero_add, this]; simp [landingR]

/-- The base denominator is `1` at the returned column. -/
theorem coeff_landingBaseG_t_mixed : (landingBaseG L s.toNat t.toNat).coeff t.toNat = 1 := by
  classical
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨hr1, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have htz : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg ht0
  unfold landingBaseG
  rw [if_pos (isMixed_of_d hc), Polynomial.coeff_sub,
    coeff_returnedShift_low _ _ _ _ (by have := L.span_ge; unfold LandingData.M; omega)
      (by omega), if_neg (by omega), sub_zero, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_X_pow, if_pos rfl]
  have e2 : (∑ k ∈ lowGPositions L t.toNat,
      C (landingX L (.inr (.inr (.inl (.inr k))))) * X ^ k).coeff t.toNat = 0 := by
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Polynomial.coeff_C_mul_X_pow, if_neg]
    rintro rfl
    simp only [lowGPositions, Finset.mem_filter] at hk
    exact hk.2.1 rfl
  have e3 : (∑ g : OutsideG L.μ.E L.μ.width,
      C (landingX L (landingGC L g)) * X ^ g.val.toNat).coeff t.toNat = 0 := by
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun g _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow, if_neg]
    intro hyg
    have hg := g.2
    simp only [availableCols, Finset.mem_filter, Finset.mem_Ioo] at hg
    have hpos : 0 < g.val := by
      have := hg.1.1
      have : (0 : ℤ) ≤ L.μ.width := by positivity
      omega
    have : (t.toNat : ℤ) = g.val := by rw [hyg]; exact Int.toNat_of_nonneg hpos.le
    omega
  rw [e2, e3]; simp

/-- The constant term of the base denominator is nonzero. -/
theorem coeff_landingBaseG_zero_ne_mixed : (landingBaseG L s.toNat t.toNat).coeff 0 ≠ 0 := by
  classical
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨hr1, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  by_cases ht : t = 0
  · have : t.toNat = 0 := by omega
    rw [← this]; rw [coeff_landingBaseG_t_mixed hc hph]; exact one_ne_zero
  · unfold landingBaseG
    rw [if_pos (isMixed_of_d hc), Polynomial.coeff_sub,
      coeff_returnedShift_low _ _ _ _ (by have := L.span_ge; unfold LandingData.M; omega)
        (by omega), if_neg (by omega), sub_zero, Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_X_pow, if_neg (by omega)]
    have e3 : (∑ g : OutsideG L.μ.E L.μ.width,
        C (landingX L (landingGC L g)) * X ^ g.val.toNat).coeff 0 = 0 := by
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun g _ => ?_
      rw [Polynomial.coeff_C_mul_X_pow, if_neg]
      intro hyg
      have hg := g.2
      simp only [availableCols, Finset.mem_filter, Finset.mem_Ioo] at hg
      have := hg.1.1
      have : (0 : ℤ) ≤ L.μ.width := by positivity
      omega
    have h0mem : 0 ∈ lowGPositions L t.toNat := by
      simp only [lowGPositions, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, by omega, ?_⟩
      exact (mem_betaY_iff_Yw hJ 0).2 ⟨le_rfl, by omega, Yw_zero _⟩
    rw [e3, add_zero, zero_add, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single 0]
    · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
      exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (MvPolynomial.X_ne_zero _)
    · intro k hk hk0
      rw [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hk0)]
    · intro h; exact absurd h0mem h

end Denominator

end SkewRibbonRecognition
