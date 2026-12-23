/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Cofaces.ChartBaseMixed

/-!
# The system of the wave-free mixed chart

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:source-chart`, `ph:zero-matrix`): at a mixed landing the
wave-free alphabet `h` of `P' / G'` solves, at every row `x` of `J` below `2r`,

  `∑_{y ∈ Y_J ∖ t} g_y h_{x - y} + h_{x - t} - R_1 h_{x - (r + s)} = 0`,

where `g_y = [z^y] G'` and `-R_1 = [z^{r+s}] G'`.

* `base_chart_system_mixed`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison

section System

variable {L : LandingData} (hc : L.μ.case = .d) {s t : ℤ} (hph : L.μ.HasPhases s t)
include hc hph

set_option maxHeartbeats 800000 in
/-- **The system of the mixed base chart.** -/
theorem base_chart_system_mixed (x : ℤ) (hxX : x ∈ betaX L.μ.E)
    (hx2 : x < 2 * L.μ.period) :
    ∑ y ∈ (betaY L.μ.E).erase t, (landingBaseG L s.toNat t.toNat).coeff y.toNat *
        landingBaseAlphabet L s.toNat t.toNat (x - y) +
      landingBaseAlphabet L s.toNat t.toNat (x - t) -
      landingR L 1 * landingBaseAlphabet L s.toNat t.toNat (x - (L.μ.period + s)) = 0 := by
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
  set Gb := landingBaseG L s.toNat t.toNat
  set hb := landingBaseAlphabet L s.toNat t.toNat with hbdef
  have hx0 : 0 ≤ x := by have := ((mem_betaX_iff_Xw hJ x).1 hxX).1; omega
  have hxn : ((x.toNat : ℕ) : ℤ) = x := Int.toNat_of_nonneg hx0
  have hser := series_identity (landingBaseP L s.toNat) Gb
    (coeff_landingBaseG_zero_ne_mixed hc hph) x.toNat
  rw [coeff_landingBaseP_row_mixed hc x.toNat (by rw [hxn]; exact hxX)] at hser
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hser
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
      ∑ y ∈ insert (L.μ.period + s) (betaY L.μ.E), gI y * hb (x - y) := by
    refine Finset.sum_bij_ne_zero (fun a _ _ => (a : ℤ)) ?_ ?_ ?_ ?_
    · intro a _ ha
      by_cases hay : (a : ℤ) ∈ betaY L.μ.E
      · exact Finset.mem_insert_of_mem hay
      by_cases hr : (a : ℤ) = L.μ.period + s
      · exact Finset.mem_insert.2 (Or.inl hr)
      exfalso; apply ha
      have : gI (a : ℤ) = 0 := by
        simp only [hgI, Int.toNat_natCast]
        refine coeff_landingBaseG_support_mixed hc hph a hay (by omega) (by
          have : (a : ℤ) ≤ x := by
            have := Finset.mem_range.1 ‹a ∈ Finset.range (x.toNat + 1)›; omega
          omega)
        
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
        have : hb (x - y) = 0 := by
          rw [hbdef]; unfold landingBaseAlphabet chartAlphabet; simp [show x - y < 0 by omega]
        rw [this, mul_zero]
      refine ⟨y.toNat, ?_, ?_, ?_⟩
      · simp only [Finset.mem_range]; omega
      · simpa [hgI, hy0] using hne
      · exact Int.toNat_of_nonneg hy0
    · intro a _ _; rfl
  rw [hY, Finset.sum_insert hnY, ← Finset.add_sum_erase _ _ htY] at hser2
  have hgt : gI t = 1 := by
    simp only [hgI]; exact coeff_landingBaseG_t_mixed hc hph
  have hgr : gI (L.μ.period + s) = - landingR L 1 := by
    simp only [hgI]
    have := coeff_landingBaseG_returned_mixed hc hph
    have e : (L.μ.period + s).toNat = s.toNat + L.μ.period.toNat := by omega
    rw [e, this]
  rw [hgt, hgr, one_mul] at hser2
  linear_combination hser2

end System

end SkewRibbonRecognition
