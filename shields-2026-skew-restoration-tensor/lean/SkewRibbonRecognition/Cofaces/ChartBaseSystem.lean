-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ChartBaseSystem.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ChartBaseSystem.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ChartBaseSystem.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ChartDenominatorCramer
import SkewRibbonRecognition.Cofaces.ChartCoeffOrd
import SkewRibbonRecognition.Cofaces.LandingF1Ord

/-!
# The linear system of the wave-free ordinary chart

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:source-chart`): the wave-free denominator `G'` and
numerator `P'` of the chart of an ordinary landing satisfy `P' = G' · H`, where `H` is the chart
alphabet, and `P'` has no coordinate at a row `x` of `J` other than `r + s`.  Hence at such a row
`∑_y G'_y h_{x - y} = 0`.

* `series_identity`: for polynomials `P`, `G` over a field with `G(0) ≠ 0`, the alphabet
  `h = chartAlphabet P G` satisfies `∑_{a + b = x} G_a h_b = P_x`.
* `coeff_landingBaseP_row`: `[z^x] P' = 0` for a row `x ≠ r + s` of `J`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing SkewRibbonRecognition.Comparison

section Series

variable {ι : Type*}

/-- **`P = G · H`**, coefficientwise. -/
theorem series_identity (P G : (CoordField ι)[X]) (h0 : G.coeff 0 ≠ 0) (x : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal x, G.coeff p.1 * chartAlphabet P G (p.2 : ℤ) = P.coeff x := by
  have hG0 : PowerSeries.constantCoeff (G : PowerSeries (CoordField ι)) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]; exact h0
  have hmul : (G : PowerSeries (CoordField ι)) * ((P : PowerSeries (CoordField ι)) * (G : PowerSeries (CoordField ι))⁻¹) = P := by
    rw [mul_left_comm, PowerSeries.mul_inv_cancel _ hG0, mul_one]
  have := congrArg (PowerSeries.coeff x) hmul
  rw [PowerSeries.coeff_mul, Polynomial.coeff_coe] at this
  rw [← this]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Polynomial.coeff_coe, chartAlphabet, if_neg (by omega)]
  simp

end Series

section Row

variable {L : LandingData} (hc : L.μ.case = .a) {s : ℕ}
include hc

theorem coeff_landingBaseP_row (x : ℕ) (hxX : (x : ℤ) ∈ betaX L.μ.E)
    (hxN : (x : ℤ) < 2 * L.μ.period) (hxs : x ≠ s + L.μ.period.toNat) :
    (landingBaseP L s).coeff x = 0 := by
  classical
  unfold landingBaseP
  rw [if_neg (not_isMixed_of_a hc), Polynomial.coeff_add, Polynomial.coeff_add]
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := by
    have := L.legal.period_pos
    exact Int.toNat_of_nonneg (by omega)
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
  rw [h1, h2, zero_add, zero_add]
  rw [coeff_returnedShift_low _ _ _ _ (by have := L.span_ge; unfold LandingData.M; omega)
    (by omega)]
  rw [if_neg hxs]

end Row


section Denominator

variable {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty) {s t : ℤ}
  (hph : L.μ.IsPhases s t)
include hc hW hph

/-- The base denominator vanishes off the columns of `J`. -/
theorem coeff_landingBaseG_support (y : ℕ) (hy : (y : ℤ) ∉ betaY L.μ.E) :
    (landingBaseG L s.toNat t.toNat).coeff y = 0 := by
  classical
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -, -, -, -, -, -, hYt, -⟩ := ordWords hl hW hc hph
  have htz : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg ht0
  have htY : t ∈ betaY L.μ.E := (mem_betaY_iff_Yw hJ t).2 ⟨ht0, by omega, hYt⟩
  unfold landingBaseG
  rw [if_neg (not_isMixed_of_a hc), sub_zero, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_X_pow]
  have e1 : (if y = t.toNat then (1 : CoordField (LandingCoords L)) else 0) = 0 := by
    rw [if_neg]; rintro rfl; exact hy (by rw [htz]; exact htY)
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
  rw [e1, e2, e3]; simp

/-- The base denominator is `1` at the returned column. -/
theorem coeff_landingBaseG_t : (landingBaseG L s.toNat t.toNat).coeff t.toNat = 1 := by
  classical
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWords hl hW hc hph
  have htz : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg ht0
  unfold landingBaseG
  rw [if_neg (not_isMixed_of_a hc), sub_zero, Polynomial.coeff_add, Polynomial.coeff_add,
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
theorem coeff_landingBaseG_zero_ne : (landingBaseG L s.toNat t.toNat).coeff 0 ≠ 0 := by
  classical
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWords hl hW hc hph
  by_cases ht : t = 0
  · have : t.toNat = 0 := by omega
    rw [← this]; rw [coeff_landingBaseG_t hc hW hph]; exact one_ne_zero
  · unfold landingBaseG
    rw [if_neg (not_isMixed_of_a hc), sub_zero, Polynomial.coeff_add, Polynomial.coeff_add,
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

set_option maxHeartbeats 800000 in
/-- **The system of the base chart.**  For listings `ξ` of the rows `X \ {r + s}` and `ζ` of the
columns `Y \ {t}` of `J`, the base denominator `g_y = [z^y] G'` satisfies
`∑_j g_{ζ j} h_{ξ i - ζ j} + h_{ξ i - t} = 0`, `h` the wave-free alphabet. -/
theorem base_chart_system {k : ℕ} (ξ ζ : Fin k → ℤ) (hξi : Function.Injective ξ)
    (hζi : Function.Injective ζ)
    (hξ : ∀ x, x ∈ Finset.univ.image ξ ↔ x ∈ (betaX L.μ.E).erase (L.μ.period + s))
    (hζ : ∀ y, y ∈ Finset.univ.image ζ ↔ y ∈ (betaY L.μ.E).erase t) (i : Fin k) :
    ∑ j, (landingBaseG L s.toNat t.toNat).coeff (ζ j).toNat *
        landingBaseAlphabet L s.toNat t.toNat (ξ i - ζ j) +
      landingBaseAlphabet L s.toNat t.toNat (ξ i - t) = 0 := by
  classical
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -, -, -, -, -, -, hYt, -⟩ := ordWords hl hW hc hph
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := by
    have := L.legal.period_pos
    exact Int.toNat_of_nonneg (by omega)
  have hszn : ((s.toNat : ℕ) : ℤ) = s := Int.toNat_of_nonneg (by omega)
  have htz : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg ht0
  have htY : t ∈ betaY L.μ.E := (mem_betaY_iff_Yw hJ t).2 ⟨ht0, by omega, hYt⟩
  set Pb := landingBaseP L s.toNat
  set Gb := landingBaseG L s.toNat t.toNat
  set hb := landingBaseAlphabet L s.toNat t.toNat with hbdef
  have hx := (hξ (ξ i)).1 (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  obtain ⟨hxr, hxX⟩ := Finset.mem_erase.1 hx
  have hxmem := (mem_betaX_iff_Xw hJ (ξ i)).1 hxX
  set x := ξ i with hxdef
  have hx0 : 0 ≤ x := by omega
  have hxn : ((x.toNat : ℕ) : ℤ) = x := Int.toNat_of_nonneg hx0
  have hser := series_identity Pb Gb (coeff_landingBaseG_zero_ne hc hW hph) x.toNat
  rw [coeff_landingBaseP_row hc x.toNat (by rw [hxn]; exact hxX)
    (by rw [hxn]; have := hxmem.2.1; rw [hsp] at this; omega) (by omega)] at hser
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hser
  -- the sum over the columns of `J`
  set gI : ℤ → CoordField (LandingCoords L) := fun y => Gb.coeff y.toNat with hgI
  have hnat : ∀ a ∈ Finset.range (x.toNat + 1),
      Gb.coeff (a, x.toNat - a).1 * hb ((x.toNat - a : ℕ) : ℤ) = gI (a : ℤ) * hb (x - a) := by
    intro a ha
    have : a ≤ x.toNat := by simpa [Nat.lt_succ_iff] using ha
    simp only [hgI, Int.toNat_natCast]
    congr 2
    push_cast [this]; omega
  have hser2 : ∑ a ∈ Finset.range (x.toNat + 1), gI (a : ℤ) * hb (x - a) = 0 := by
    rw [← hser]
    exact (Finset.sum_congr rfl fun a ha => (hnat a ha).symm)
  have hY : ∑ a ∈ Finset.range (x.toNat + 1), gI (a : ℤ) * hb (x - a) =
      ∑ y ∈ betaY L.μ.E, gI y * hb (x - y) := by
    refine Finset.sum_bij_ne_zero (fun a _ _ => (a : ℤ)) ?_ ?_ ?_ ?_
    · intro a _ ha
      by_contra hay
      apply ha
      have : gI (a : ℤ) = 0 := coeff_landingBaseG_support hc hW hph a hay
      rw [this, zero_mul]
    · intro a _ _ b _ _ hab; exact_mod_cast hab
    · intro y hy hne
      have hy0 := ((mem_betaY_iff_Yw hJ y).1 hy).1
      have hyx : y ≤ x := by
        by_contra hlt
        push Not at hlt
        apply hne
        have : hb (x - y) = 0 := by
          rw [hbdef]; unfold landingBaseAlphabet chartAlphabet; simp [show x - y < 0 by omega]
        rw [this, mul_zero]
      refine ⟨y.toNat, ?_, ?_, ?_⟩
      · simp only [Finset.mem_range]; omega
      · simpa [hgI, hy0] using hne
      · exact Int.toNat_of_nonneg hy0
    · intro a _ _; rfl
  rw [hY, ← Finset.add_sum_erase _ _ htY] at hser2
  have hgt : gI t = 1 := by
    simp only [hgI]; exact coeff_landingBaseG_t hc hW hph
  rw [hgt, one_mul] at hser2
  -- reindex the remaining sum by the listing `ζ`
  have himg : Finset.univ.image ζ = (betaY L.μ.E).erase t := by
    ext y; exact hζ y
  rw [← himg, Finset.sum_image (fun a _ b _ h => hζi h)] at hser2
  linear_combination hser2

end Denominator

end SkewRibbonRecognition
