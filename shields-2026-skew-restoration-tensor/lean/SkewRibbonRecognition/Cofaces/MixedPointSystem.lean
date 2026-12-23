-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedPointSystem.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedPointSystem.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedPointSystem.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ChartBaseMixed
import SkewRibbonRecognition.Cofaces.LandingBasePoint

/-!
# The system of the wave-free mixed chart at an arbitrary point

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:source-chart`, `ph:zero-matrix`): the coefficient
lemmas of `ChartBaseMixed`, and the row system of the wave-free alphabet, at an arbitrary
assignment `c` of the landing coordinates over a commutative ring, respectively a field.

* `coeff_chartBaseP_row_mixed`, `coeff_chartBaseG_support_mixed`,
  `coeff_chartBaseG_returned_mixed`, `coeff_chartBaseG_t_mixed`.
* `point_system_mixed`: at a point whose wave-free alphabet is `hk` on `[0, N_J]`, every row `x`
  of `J` satisfies `∑_{y ∈ Y_J ∖ t} g_y hk_{x-y} + hk_{x-t} - R_1 hk_{x-(r+s)} = 0`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison

section Row

variable {L : LandingData} (hc : L.μ.case = .d) {s : ℕ} {A : Type*} [CommRing A]
  (c : LandingCoords L → A)
include hc

theorem coeff_chartBaseP_row_mixed (x : ℕ) (hxX : (x : ℤ) ∈ betaX L.μ.E) :
    (chartBaseP L c s).coeff x = 0 := by
  classical
  unfold chartBaseP
  rw [if_pos (isMixed_of_d hc), add_zero, Polynomial.coeff_add]
  have h1 : (∑ k ∈ lowPPositions L, C (c (.inr (.inr (.inl (.inl k))))) * X ^ k).coeff x
      = 0 := by
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Polynomial.coeff_C_mul_X_pow, if_neg]
    rintro rfl
    simp only [lowPPositions, Finset.mem_filter] at hk
    exact hk.2 hxX
  have h2 : (∑ p : OutsideP L.μ.E L.μ.width,
      C (c (landingPC L p)) * X ^ p.val.toNat).coeff x = 0 := by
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
  {A : Type*} [CommRing A] (c : LandingCoords L → A)
include hc hph

/-- The sum of the low and outside denominator terms is supported on the columns of `J`. -/
theorem coeff_chartBaseG_core_support (y : ℕ) (hy : (y : ℤ) ∉ betaY L.μ.E) :
    (∑ k ∈ lowGPositions L t.toNat,
        C (c (.inr (.inr (.inl (.inr k))))) * X ^ k +
      ∑ g : OutsideG L.μ.E L.μ.width, C (c (landingGC L g)) * X ^ g.val.toNat).coeff y
      = 0 := by
  classical
  rw [Polynomial.coeff_add]
  have e2 : (∑ k ∈ lowGPositions L t.toNat,
      C (c (.inr (.inr (.inl (.inr k))))) * X ^ k).coeff y = 0 := by
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Polynomial.coeff_C_mul_X_pow, if_neg]
    rintro rfl
    simp only [lowGPositions, Finset.mem_filter] at hk
    exact hy hk.2.2
  have e3 : (∑ g : OutsideG L.μ.E L.μ.width,
      C (c (landingGC L g)) * X ^ g.val.toNat).coeff y = 0 := by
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
theorem coeff_chartBaseG_support_mixed (y : ℕ) (hy : (y : ℤ) ∉ betaY L.μ.E)
    (hyr : y ≠ s.toNat + L.μ.period.toNat) (hy2 : y < 2 * L.μ.period.toNat) :
    (chartBaseG L c s.toNat t.toNat).coeff y = 0 := by
  classical
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨-, hYt, -, -⟩ := mixed_slots hl hc hph
  obtain ⟨hr1, hsp⟩ := period_span hl
  have htz : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg ht0
  have htY : t ∈ betaY L.μ.E := (mem_betaY_iff_Yw hJ t).2 ⟨ht0, by omega, hYt⟩
  unfold chartBaseG
  rw [if_pos (isMixed_of_d hc), Polynomial.coeff_sub,
    coeff_returnedShift_low _ _ _ _ (by have := L.span_ge; unfold LandingData.M; omega) hy2,
    if_neg (by omega), sub_zero, add_assoc, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    coeff_chartBaseG_core_support hc hph c y hy]
  rw [if_neg]; · simp
  rintro rfl; exact hy (by rw [htz]; exact htY)

/-- The base denominator is `-R_1` at the returned position `r + s`. -/
theorem coeff_chartBaseG_returned_mixed :
    (chartBaseG L c s.toNat t.toNat).coeff (s.toNat + L.μ.period.toNat) =
      - c (.inr (.inr (.inr 1))) := by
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
  unfold chartBaseG
  rw [if_pos (isMixed_of_d hc), Polynomial.coeff_sub,
    coeff_returnedShift_low _ _ _ _ (by have := L.span_ge; unfold LandingData.M; omega)
      (by omega), if_pos rfl, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_pow]
  have := coeff_chartBaseG_core_support hc hph c (s.toNat + L.μ.period.toNat) hnY
  rw [Polynomial.coeff_add] at this
  rw [if_neg (by omega), zero_add, this]; simp

/-- The base denominator is `1` at the returned column. -/
theorem coeff_chartBaseG_t_mixed : (chartBaseG L c s.toNat t.toNat).coeff t.toNat = 1 := by
  classical
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨hr1, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have htz : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg ht0
  unfold chartBaseG
  rw [if_pos (isMixed_of_d hc), Polynomial.coeff_sub,
    coeff_returnedShift_low _ _ _ _ (by have := L.span_ge; unfold LandingData.M; omega)
      (by omega), if_neg (by omega), sub_zero, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_X_pow, if_pos rfl]
  have e2 : (∑ k ∈ lowGPositions L t.toNat,
      C (c (.inr (.inr (.inl (.inr k))))) * X ^ k).coeff t.toNat = 0 := by
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Polynomial.coeff_C_mul_X_pow, if_neg]
    rintro rfl
    simp only [lowGPositions, Finset.mem_filter] at hk
    exact hk.2.1 rfl
  have e3 : (∑ g : OutsideG L.μ.E L.μ.width,
      C (c (landingGC L g)) * X ^ g.val.toNat).coeff t.toNat = 0 := by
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

end Denominator


section System

variable {K : Type*} [Field K] {L : LandingData} (hc : L.μ.case = .d) {s t : ℤ}
  (hph : L.μ.HasPhases s t) (c : LandingCoords L → K) (hk : ℤ → K)
  (hneg : ∀ m < 0, hk m = 0)
  (hG0 : (chartBaseG L c s.toNat t.toNat).coeff 0 ≠ 0)
  (hal : ∀ n : ℕ, (n : ℤ) ≤ span L.μ.E →
    PowerSeries.coeff n ((chartBaseP L c s.toNat : PowerSeries K) *
      (chartBaseG L c s.toNat t.toNat : PowerSeries K)⁻¹) = hk n)
include hc hph hneg hG0 hal

/-- **The system of the base chart at a point.** -/
theorem point_system_mixed (x : ℤ) (hxX : x ∈ betaX L.μ.E) :
    ∑ y ∈ (betaY L.μ.E).erase t, (chartBaseG L c s.toNat t.toNat).coeff y.toNat * hk (x - y) +
      hk (x - t) - c (.inr (.inr (.inr 1))) * hk (x - (L.μ.period + s)) = 0 := by
  classical
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨-, hYt, hYrs, -⟩ := mixed_slots hl hc hph
  obtain ⟨hr1, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hszn : ((s.toNat : ℕ) : ℤ) = s := Int.toNat_of_nonneg (by omega)
  have htz : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg ht0
  have htY : t ∈ betaY L.μ.E := (mem_betaY_iff_Yw hJ t).2 ⟨ht0, by omega, hYt⟩
  have hnY : L.μ.period + s ∉ betaY L.μ.E := fun h => by
    have := ((mem_betaY_iff_Yw hJ _).1 h).2.2; omega
  have hxm := (mem_betaX_iff_Xw hJ x).1 hxX
  have hx0 : 0 ≤ x := by omega
  have hxN : x ≤ span L.μ.E := hxm.2.1
  set Gb := chartBaseG L c s.toNat t.toNat
  set Pb := chartBaseP L c s.toNat
  have hG0' : PowerSeries.constantCoeff (Gb : PowerSeries K) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]; exact hG0
  have hmul : (Gb : PowerSeries K) * ((Pb : PowerSeries K) * (Gb : PowerSeries K)⁻¹) = Pb := by
    rw [mul_left_comm, PowerSeries.mul_inv_cancel _ hG0', mul_one]
  have hser := congrArg (PowerSeries.coeff x.toNat) hmul
  rw [PowerSeries.coeff_mul, Polynomial.coeff_coe,
    coeff_chartBaseP_row_mixed hc c x.toNat (by rw [Int.toNat_of_nonneg hx0]; exact hxX)] at hser
  have hxn : ((x.toNat : ℕ) : ℤ) = x := Int.toNat_of_nonneg hx0
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hser
  simp only [Polynomial.coeff_coe] at hser
  set gI : ℤ → K := fun y => Gb.coeff y.toNat with hgI
  have hnat : ∀ a ∈ Finset.range (x.toNat + 1),
      Gb.coeff (a, x.toNat - a).1 *
        PowerSeries.coeff (a, x.toNat - a).2 ((Pb : PowerSeries K) * (Gb : PowerSeries K)⁻¹) =
      gI (a : ℤ) * hk (x - a) := by
    intro a ha
    have hax : a ≤ x.toNat := by simpa [Nat.lt_succ_iff] using ha
    simp only [hgI, Int.toNat_natCast]
    congr 1
    rw [hal (x.toNat - a) (by omega)]
    congr 1
    push_cast [hax]; omega
  have hser2 : ∑ a ∈ Finset.range (x.toNat + 1), gI (a : ℤ) * hk (x - a) = 0 := by
    rw [← Finset.sum_congr rfl hnat]; exact hser
  have hY : ∑ a ∈ Finset.range (x.toNat + 1), gI (a : ℤ) * hk (x - a) =
      ∑ y ∈ insert (L.μ.period + s) (betaY L.μ.E), gI y * hk (x - y) := by
    refine Finset.sum_bij_ne_zero (fun a _ _ => (a : ℤ)) ?_ ?_ ?_ ?_
    · intro a ha0 ha
      by_cases hay : (a : ℤ) ∈ betaY L.μ.E
      · exact Finset.mem_insert_of_mem hay
      by_cases hr : (a : ℤ) = L.μ.period + s
      · exact Finset.mem_insert.2 (Or.inl hr)
      exfalso; apply ha
      have hax : a ≤ x.toNat := by simpa [Nat.lt_succ_iff] using ha0
      have : gI (a : ℤ) = 0 := by
        simp only [hgI, Int.toNat_natCast]
        exact coeff_chartBaseG_support_mixed hc hph c a hay (by omega) (by omega)
      rw [this, zero_mul]
    · intro a _ _ b _ _ hab; exact_mod_cast hab
    · intro y hy hne
      have hy0 : 0 ≤ y := by
        rcases Finset.mem_insert.1 hy with rfl | hy'
        · omega
        · exact ((mem_betaY_iff_Yw hJ y).1 hy').1
      have hyx : y ≤ x := by
        by_contra hlt
        push Not at hlt
        apply hne
        rw [hneg _ (by omega), mul_zero]
      refine ⟨y.toNat, ?_, ?_, ?_⟩
      · simp only [Finset.mem_range]; omega
      · simpa [hgI, hy0] using hne
      · exact Int.toNat_of_nonneg hy0
    · intro a _ _; rfl
  rw [hY, Finset.sum_insert hnY, ← Finset.add_sum_erase _ _ htY] at hser2
  have hgt : gI t = 1 := by
    simp only [hgI]; exact coeff_chartBaseG_t_mixed hc hph c
  have hgr : gI (L.μ.period + s) = - c (.inr (.inr (.inr 1))) := by
    simp only [hgI]
    have := coeff_chartBaseG_returned_mixed hc hph c
    have e : (L.μ.period + s).toNat = s.toNat + L.μ.period.toNat := by omega
    rw [e, this]
  rw [hgt, hgr, one_mul] at hser2
  linear_combination hser2

end System

end SkewRibbonRecognition
