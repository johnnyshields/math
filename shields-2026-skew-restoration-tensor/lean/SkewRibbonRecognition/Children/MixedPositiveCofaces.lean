-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/MixedPositiveCofaces.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/MixedPositiveCofaces.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/MixedPositiveCofaces.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.FinePointExistsHPt
import SkewRibbonRecognition.Cofaces.OrdinaryNormalizer
import SkewRibbonRecognition.Cofaces.MixedQPositions
import SkewRibbonRecognition.Cofaces.MixedEllEta
import SkewRibbonRecognition.Cofaces.MixedPointSystem
import SkewRibbonRecognition.Cofaces.ToepMixedCleared
import SkewRibbonRecognition.Cofaces.ToepLamPoint
import SkewRibbonRecognition.Children.RecognitionFinal
import SkewRibbonRecognition.Children.MixedFirstResponseOff
import SkewRibbonRecognition.Cofaces.MixedF1Den
import SkewRibbonRecognition.Children.MixedRowWeight

/-!
# The mixed first response at the physical one-period point

Formalizes `ph:CF0` from the clock derivative of an actual active row.
The evaluation retains both normalized outside cofaces and kills the
contact residual using the denominator solve.
-/

namespace SkewRibbonRecognition
open Polynomial SkewGluing Comparison Matrix
section Fine
variable {K : Type*} [Field K] {L : LandingData} (hc : L.μ.case = .d) {s t : ℤ} (hph : L.μ.HasPhases s t)
include hc hph
section Components
variable (hk Gp : ℤ → K)
theorem mixed_coeff_G_finePoint (hGt : Gp t = 1) (hGs : ∀ y, y ∉ betaY L.μ.E → Gp y = 0)
    (y : ℕ) :
    (chartBaseG L (finePoint L hk Gp) s.toNat t.toNat).coeff y = Gp y := by
  classical
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨hr1, hsp⟩ := period_span hl
  have hvr := hl.2.2.1.2
  have hYt := (mixed_slots hl hc hph).2.1
  have hmix : L.μ.case.IsMixed := Or.inr hc
  have htz : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg ht0
  have hY := mem_betaY_iff_Yw hJ
  have hret : returnedShift L.M L.μ.period.toNat s.toNat
      (fun m => finePoint L hk Gp (.inr (.inr (.inr m)))) = 0 := by
    unfold returnedShift
    exact Finset.sum_eq_zero fun m _ => by simp [finePoint]
  unfold chartBaseG
  rw [ite_eq_left hmix, hret, sub_zero, coeff_add, coeff_add, coeff_X_pow, finsetSum_coeff,
    finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hyt : y = t.toNat
  · subst hyt
    have h1 : ∑ k ∈ lowGPositions L t.toNat, (if t.toNat = k then
        finePoint L hk Gp (.inr (.inr (.inl (.inr k)))) else 0) = 0 :=
      Finset.sum_eq_zero fun k hk' => by
        have := (Finset.mem_filter.mp hk').2.1
        rw [ite_eq_right (fun h => this h.symm)]
    have h2 : ∑ g : OutsideG L.μ.E L.μ.width, (if t.toNat = g.val.toNat then
        finePoint L hk Gp (landingGC L g) else 0) = 0 :=
      Finset.sum_eq_zero fun g _ => by
        have hg := g.2
        simp only [availableCols, Finset.mem_filter, Finset.mem_Ioo] at hg
        rw [ite_eq_right]; omega
    rw [h1, h2, ite_eq_left rfl, add_zero, add_zero, htz, hGt]
  · rw [ite_eq_right hyt, zero_add]
    by_cases hyY : (y : ℤ) ∈ betaY L.μ.E
    · have hy' := (hY y).mp hyY
      by_cases hyv : (y : ℤ) ≤ L.μ.width
      · have h2 : ∑ g : OutsideG L.μ.E L.μ.width, (if y = g.val.toNat then
            finePoint L hk Gp (landingGC L g) else 0) = 0 :=
          Finset.sum_eq_zero fun g _ => by
            have hg := g.2
            simp only [availableCols, Finset.mem_filter, Finset.mem_Ioo] at hg
            rw [ite_eq_right]; omega
        have hmem : y ∈ lowGPositions L t.toNat :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hyt, hyY⟩
        rw [h2, add_zero, Finset.sum_eq_single y]
        · rw [ite_eq_left rfl]; rfl
        · intro k _ hk'; rw [ite_eq_right (Ne.symm hk')]
        · intro h; exact absurd hmem h
      · have h1 : ∑ k ∈ lowGPositions L t.toNat, (if y = k then
            finePoint L hk Gp (.inr (.inr (.inl (.inr k)))) else 0) = 0 :=
          Finset.sum_eq_zero fun k hk' => by
            have := (Finset.mem_filter.mp hk').1
            rw [Finset.mem_range] at this
            rw [ite_eq_right]; omega
        have hgmem : ((y : ℤ)) ∈ availableCols L.μ.E L.μ.width := by
          simp only [availableCols, Finset.mem_filter, Finset.mem_Ioo]
          exact ⟨⟨by omega, hy'.2.1⟩, hyY⟩
        rw [h1, zero_add, Finset.sum_eq_single (⟨(y : ℤ), hgmem⟩ : OutsideG L.μ.E L.μ.width)]
        · simp [finePoint, landingGC]
        · intro g _ hg
          rw [ite_eq_right]
          intro h
          apply hg
          apply Subtype.ext
          show g.val = (y : ℤ)
          have := g.2
          simp only [availableCols, Finset.mem_filter, Finset.mem_Ioo] at this
          omega
        · intro h; exact absurd (Finset.mem_univ _) h
    · rw [hGs y hyY]
      have h1 : ∑ k ∈ lowGPositions L t.toNat, (if y = k then
          finePoint L hk Gp (.inr (.inr (.inl (.inr k)))) else 0) = 0 :=
        Finset.sum_eq_zero fun k hk' => by
          have := (Finset.mem_filter.mp hk').2.2
          rw [ite_eq_right]; intro h; exact hyY (h ▸ this)
      have h2 : ∑ g : OutsideG L.μ.E L.μ.width, (if y = g.val.toNat then
          finePoint L hk Gp (landingGC L g) else 0) = 0 :=
        Finset.sum_eq_zero fun g _ => by
          have hg := g.2
          simp only [availableCols, Finset.mem_filter] at hg
          rw [ite_eq_right]; intro h
          apply hyY
          have : (y : ℤ) = g.val := by
            have := Int.toNat_of_nonneg (show 0 ≤ g.val by
              have := (Finset.mem_Ioo.mp hg.1).1; omega)
            omega
          rw [this]; exact hg.2
      rw [h1, h2]; simp

theorem mixed_coeff_P_finePoint (y : ℕ) :
    (chartBaseP L (finePoint L hk Gp) s.toNat).coeff y =
      if (y : ℤ) < span L.μ.E ∧ (y : ℤ) ∉ betaX L.μ.E then finePco L hk Gp y else 0 := by
  classical
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨hr1, hsp⟩ := period_span hl
  have hvr := hl.2.2.1.2
  have hYt := (mixed_slots hl hc hph).2.1
  have hmix : L.μ.case.IsMixed := Or.inr hc
  unfold chartBaseP
  rw [ite_eq_left hmix, add_zero, coeff_add, finsetSum_coeff, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hy : (y : ℤ) < span L.μ.E ∧ (y : ℤ) ∉ betaX L.μ.E
  · rw [ite_eq_left hy]
    by_cases hyv : (y : ℤ) ≤ L.μ.width
    · have h2 : ∑ p : OutsideP L.μ.E L.μ.width, (if y = p.val.toNat then
          finePoint L hk Gp (landingPC L p) else 0) = 0 :=
        Finset.sum_eq_zero fun p _ => by
          have hp := p.2
          simp only [availableRows, Finset.mem_filter, Finset.mem_Ioo] at hp
          rw [ite_eq_right]; omega
      have hmem : y ∈ lowPPositions L :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hy.2⟩
      rw [h2, add_zero, Finset.sum_eq_single y]
      · rw [ite_eq_left rfl]; rfl
      · intro k _ hk'; rw [ite_eq_right (Ne.symm hk')]
      · intro h; exact absurd hmem h
    · have h1 : ∑ k ∈ lowPPositions L, (if y = k then
          finePoint L hk Gp (.inr (.inr (.inl (.inl k)))) else 0) = 0 :=
        Finset.sum_eq_zero fun k hk' => by
          have := (Finset.mem_filter.mp hk').1
          rw [Finset.mem_range] at this
          rw [ite_eq_right]; omega
      have hpmem : ((y : ℤ)) ∈ availableRows L.μ.E L.μ.width := by
        simp only [availableRows, Finset.mem_filter, Finset.mem_Ioo]
        exact ⟨⟨by omega, hy.1⟩, hy.2⟩
      rw [h1, zero_add, Finset.sum_eq_single (⟨(y : ℤ), hpmem⟩ : OutsideP L.μ.E L.μ.width)]
      · simp [finePoint, landingPC]
      · intro p _ hp
        rw [ite_eq_right]
        intro h
        apply hp
        apply Subtype.ext
        show p.val = (y : ℤ)
        have := p.2
        simp only [availableRows, Finset.mem_filter, Finset.mem_Ioo] at this
        omega
      · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hy]
    have h1 : ∑ k ∈ lowPPositions L, (if y = k then
        finePoint L hk Gp (.inr (.inr (.inl (.inl k)))) else 0) = 0 :=
      Finset.sum_eq_zero fun k hk' => by
        have hk'' := Finset.mem_filter.mp hk'
        rw [Finset.mem_range] at hk''
        rw [ite_eq_right]; intro h
        apply hy
        subst h
        refine ⟨?_, hk''.2⟩
        have := hsp; omega
    have h2 : ∑ p : OutsideP L.μ.E L.μ.width, (if y = p.val.toNat then
        finePoint L hk Gp (landingPC L p) else 0) = 0 :=
      Finset.sum_eq_zero fun p _ => by
        have hp := p.2
        simp only [availableRows, Finset.mem_filter, Finset.mem_Ioo] at hp
        rw [ite_eq_right]; intro h
        apply hy
        have : (y : ℤ) = p.val := by
          have := Int.toNat_of_nonneg (show 0 ≤ p.val by omega)
          omega
        rw [this]; exact ⟨hp.1.2, hp.2⟩
    rw [h1, h2]; simp
end Components

theorem mixed_alphabet_finePoint (hk Gp : ℤ → K) (hneg : ∀ m < 0, hk m = 0)
    (hGt : Gp t = 1) (hGs : ∀ y, y ∉ betaY L.μ.E → Gp y = 0)
    (hY0 : ∀ y ∈ betaY L.μ.E, 0 ≤ y) (h0 : Gp 0 ≠ 0)
    (hrows : ∀ x ∈ betaX L.μ.E, x < span L.μ.E → ∑ y ∈ betaY L.μ.E, Gp y * hk (x - y) = 0)
    (n : ℤ) (hn0 : 0 ≤ n) (hn : n < span L.μ.E) :
    pointAlphabet (finePoint L hk Gp) s.toNat t.toNat n = hk n := by
  classical
  set P' := chartBaseP L (finePoint L hk Gp) s.toNat with hP'
  set G' := chartBaseG L (finePoint L hk Gp) s.toNat t.toNat with hG'
  have hcG : ∀ a : ℕ, G'.coeff a = Gp a := mixed_coeff_G_finePoint hc hph hk Gp hGt hGs
  have hG0 : PowerSeries.constantCoeff (G' : PowerSeries K) ≠ 0 := by
    rw [Polynomial.constantCoeff_coe, hcG 0]; simpa using h0
  set Hs : PowerSeries K := PowerSeries.mk fun m => hk m with hHs
  set N := (span L.μ.E : ℕ) with hN
  have hcoef : ∀ x : ℕ, x < N → PowerSeries.coeff x (P' : PowerSeries K) =
      PowerSeries.coeff x ((G' : PowerSeries K) * Hs) := by
    intro x hx
    rw [Polynomial.coeff_coe, PowerSeries.coeff_mul]
    simp only [Polynomial.coeff_coe, hHs, PowerSeries.coeff_mk, hcG]
    rw [← finePco_eq_antidiagonal hk Gp hneg hGs hY0 x,
      hP', mixed_coeff_P_finePoint hc hph hk Gp x]
    by_cases hX : (x : ℤ) ∈ betaX L.μ.E
    · rw [ite_eq_right (fun h => h.2 hX)]
      exact (hrows _ hX (by exact_mod_cast hx)).symm
    · rw [ite_eq_left ⟨by exact_mod_cast hx, hX⟩]
  have hdvd : (PowerSeries.X ^ N : PowerSeries K) ∣ (P' : PowerSeries K) - (G' : PowerSeries K) * Hs := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro d hd
    rw [map_sub, hcoef d hd, sub_self]
  obtain ⟨T, hT⟩ := hdvd
  have hinv : (G' : PowerSeries K) * (G' : PowerSeries K)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ hG0
  have hmain : (P' : PowerSeries K) * (G' : PowerSeries K)⁻¹ =
      Hs + PowerSeries.X ^ N * (T * (G' : PowerSeries K)⁻¹) := by
    have : (P' : PowerSeries K) = (G' : PowerSeries K) * Hs + PowerSeries.X ^ N * T := by
      linear_combination hT
    rw [this]
    linear_combination Hs * hinv
  unfold pointAlphabet
  rw [ite_eq_right (by omega)]
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn0
  simp only [Int.toNat_natCast]
  rw [hmain, map_add, PowerSeries.coeff_X_pow_mul', ite_eq_right (by
    have : (m : ℤ) < (span L.μ.E : ℤ) := hn
    simp only [hN]; omega), add_zero, hHs, PowerSeries.coeff_mk]

theorem mixed_finePoint_with_coframes :
    ∃ c : LandingCoords L → FractionRing Lambda,
      c = finePoint L hΛ (fun y => gfullK hΛ (cellProfile L.μ.E).2 y /
        gfullK hΛ (cellProfile L.μ.E).2 t) ∧
      (∀ g : OutsideG L.μ.E L.μ.width, c (landingGC L g) =
        gfullK hΛ (cellProfile L.μ.E).2 g.val / gfullK hΛ (cellProfile L.μ.E).2 t) ∧
      gfullK hΛ (cellProfile L.μ.E).2 t ≠ 0 ∧
      (∀ m : ℕ, c (.inr (.inr (.inr m))) = 0) ∧
      (chartBaseG L c s.toNat t.toNat).coeff 0 ≠ 0 ∧
      ∀ n : ℤ, 0 ≤ n → n < span L.μ.E → pointAlphabet c s.toNat t.toNat n = hΛ n := by
  classical
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨hr1, hsp⟩ := period_span hl
  have hvr := hl.2.2.1.2
  have hYt := (mixed_slots hl hc hph).2.1
  set P := (cellProfile L.μ.E).2 with hP
  have hdet : (jtK hΛ (properRows P) (properCols P)).det ≠ 0 := by
    rw [jtK_hΛ_eq_jtF]
    exact det_jtF_ne_zero (properRows_strictAnti _) (properCols_strictAnti _)
      (fun i => P.zeta_le_xi_succ i)
  have hYmem : ∀ y, y ∈ betaY L.μ.E ↔ ∃ i, P.zeta i = y := fun y => Endpoints.mem_betaY_iff
  have hXmem : ∀ x, x ∈ betaX L.μ.E ↔ ∃ i, P.xi i = x := fun x => Endpoints.mem_betaX_iff
  have htY : t ∈ betaY L.μ.E := (mem_betaY_iff_Yw hJ t).mpr ⟨ht0, by omega, hYt⟩
  have hgt : gfullK hΛ P t ≠ 0 := by
    by_cases ht : t = 0
    · rw [ht, gfullK_zero]; exact one_ne_zero
    · obtain ⟨i, hi⟩ := (hYmem t).mp htY
      have hne : i ≠ Fin.last _ := fun h => ht (by rw [← hi, h, Profile.zeta_last])
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hne
      rw [← hi, gfullK_castSucc, cofaceGK_hΛ_eq]
      exact cofaceG_ne_zero P j
  set Gp : ℤ → FractionRing Lambda := fun y => gfullK hΛ P y / gfullK hΛ P t with hGp
  have hGt : Gp t = 1 := div_self hgt
  have hGs : ∀ y, y ∉ betaY L.μ.E → Gp y = 0 := fun y hy => by
    simp only [hGp]
    rw [gfullK_eq_zero hΛ P y (fun i hi => hy ((hYmem y).mpr ⟨i, hi⟩)), zero_div]
  have hY0 : ∀ y ∈ betaY L.μ.E, 0 ≤ y := fun y hy => ((mem_betaY_iff_Yw hJ y).mp hy).1
  have h0 : Gp 0 ≠ 0 := by
    simp only [hGp, gfullK_zero]; exact div_ne_zero one_ne_zero hgt
  have hrows : ∀ x ∈ betaX L.μ.E, x < span L.μ.E →
      ∑ y ∈ betaY L.μ.E, Gp y * hΛ (x - y) = 0 := by
    intro x hx hxs
    obtain ⟨i, rfl⟩ := (hXmem x).mp hx
    have hi : i ≠ 0 := by
      rintro rfl
      rw [span_eq_xi_zero hJ] at hxs
      exact lt_irrefl _ hxs
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hi
    have hY : betaY L.μ.E = Finset.univ.image P.zeta := by
      ext y; rw [hYmem]; simp
    rw [hY]
    have := gfullK_row hΛ P hdet k
    simp only [hGp]
    calc ∑ y ∈ Finset.univ.image P.zeta, gfullK hΛ P y / gfullK hΛ P t * hΛ (P.xi k.succ - y)
        = (∑ y ∈ Finset.univ.image P.zeta, gfullK hΛ P y * hΛ (P.xi k.succ - y)) /
            gfullK hΛ P t := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun y _ => by ring
      _ = 0 := by rw [this, zero_div]
  have hneg : ∀ m < 0, hΛ m = 0 := fun m hm => by simp [hΛ, hh_of_neg hm]
  refine ⟨finePoint L hΛ Gp, rfl, fun g => rfl, hgt, fun m => rfl, ?_, ?_⟩
  · rw [mixed_coeff_G_finePoint hc hph hΛ Gp hGt hGs]; simpa using h0
  · intro n hn0 hn
    exact mixed_alphabet_finePoint hc hph hΛ Gp hneg hGt hGs hY0 (by simpa using h0) hrows n hn0 hn

theorem mixed_gfull_eq_gt : gfullK hΛ (cellProfile L.μ.E).2 t = mixedGt L.μ.E t := by
  classical
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨hr1, hsp⟩ := period_span hl
  have hvr := hl.2.2.1.2
  have hYt := (mixed_slots hl hc hph).2.1
  set P := (cellProfile L.μ.E).2
  rw [mixedGt_eq_P]
  by_cases ht : t = 0
  · rw [ht, gfullK_zero]
    unfold mixedGtP
    rw [dite_eq_right]
    rintro ⟨j, hj⟩
    exact zeta_castSucc_ne_zero P j hj
  · have htY : t ∈ betaY L.μ.E := (mem_betaY_iff_Yw hJ t).mpr ⟨ht0, by omega, hYt⟩
    obtain ⟨i, hi⟩ := Endpoints.mem_betaY_iff.mp htY
    have hne : i ≠ Fin.last _ := fun h => ht (by rw [← hi, h, Profile.zeta_last])
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hne
    rw [← hi, gfullK_castSucc]
    have := mixedGtP_castSucc P j
    simp only [properCols] at this
    rw [this, cofaceGK_hΛ_eq]
end Fine

namespace BandPort
open LamPort SkewCoframeRigidity SkewCoframeRigidity.Coframe SkewCoframeRigidity.FixedCap
section Landing
variable {L : LandingData} (hc : L.μ.case = .d) {s t : ℤ} (hph : L.μ.HasPhases s t)
  {k : ℕ} (ρ κ : Fin k → ℤ) (hρi : Function.Injective ρ) (hκi : Function.Injective κ)
  (hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, ρ i = y) (hκ : ∀ y, y ∈ nativeCols L.μ t ↔ ∃ j, κ j = y)
  (h : ℤ → FractionRing Lambda) (hh : ∀ n : ℤ, n < (span L.μ.E : ℤ) → h n = hΛ n) {σ : Fin k}
  (hσ : κ σ = s)
include hc hph hρi hκi hρ hκ hh hσ

theorem listing_bounds : (∀ i, 1 ≤ ρ i ∧ ρ i < L.μ.period) ∧ (∀ j, 0 ≤ κ j ∧ κ j < L.μ.period) := by
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have := Finset.mem_filter.mp ((hρ (ρ i)).mpr ⟨i, rfl⟩)
    exact ⟨((mem_betaX_iff_Xw hJ _).mp this.1).1, this.2⟩
  · have := Finset.mem_filter.mp (Finset.mem_of_mem_erase ((hκ (κ j)).mpr ⟨j, rfl⟩))
    exact ⟨((mem_betaY_iff_Yw hJ _).mp this.1).1, this.2⟩

theorem jtG_h_eq : jtG h ρ κ = jtG hΛ ρ κ := by
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hr1, hspan⟩ := period_span hl
  obtain ⟨hb1, hb2⟩ := listing_bounds hc hph ρ κ hρi hκi hρ hκ h hh hσ
  ext i j
  simp only [jtG, of_apply]
  exact hh _ (by have := (hb1 i).2; have := (hb2 j).1; omega)

theorem jtG_h_det_ne_zero : (jtG h ρ κ).det ≠ 0 := by
  rw [jtG_h_eq hc hph ρ κ hρi hκi hρ hκ h hh hσ]
  exact LamPort.native_det_coh_ne_zero L.legal hc hph ρ κ hρi hκi hρ hκ

theorem jtG_h_inv_private_zero {β : Fin k} (hβ : (L.μ.width : ℤ) < ρ β) :
    (jtG h ρ κ)⁻¹ σ β = 0 := by
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  have hcard : Fintype.card {β // (L.μ.width : ℤ) < ρ β} =
      Fintype.card {j // (L.μ.width : ℤ) < κ j} := by
    rw [card_subtype_of_list hρi hρ, card_subtype_of_list hκi hκ]
    have e1 : (nativeRows L.μ).filter (fun y => (L.μ.width : ℤ) < y) = privX L.μ := by
      ext y
      simp only [nativeRows, privX, Finset.mem_filter]
      tauto
    have e2 : (nativeCols L.μ t).filter (fun y => (L.μ.width : ℤ) < y) = privY L.μ := by
      ext y
      simp only [nativeCols, privY, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨-, h1, h2⟩, h3⟩; exact ⟨h1, h3, h2⟩
      · rintro ⟨h1, h3, h2⟩; exact ⟨⟨by omega, h1, h2⟩, h3⟩
    rw [e1, e2]
    exact priv_card_eq hc hph
  refine inv_entry_eq_zero_of_block _ (jtG_h_det_ne_zero hc hph ρ κ hρi hκi hρ hκ h hh hσ)
    (fun β => (L.μ.width : ℤ) < ρ β) (fun j => (L.μ.width : ℤ) < κ j) hcard
    (fun β j hβ hj => ?_) (by rw [hσ]; omega) hβ
  have hneg : ∀ n : ℤ, n < 0 → h n = 0 := fun n hn => by
    obtain ⟨hr1, hspan⟩ := period_span hl
    rw [hh n (by omega)]; exact hΛ_of_neg hn
  simp only [jtG, of_apply]
  exact hneg _ (by omega)

theorem leftRow_high (b : Fin k) :
    ellResp h L.μ.period.toNat ρ κ σ ((L.μ.period : ℤ) + ρ b) = (jtG h ρ κ)⁻¹ σ b := by
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hr1, hspan⟩ := period_span hl
  obtain ⟨hb1, hb2⟩ := listing_bounds hc hph ρ κ hρi hκi hρ hκ h hh hσ
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have := ellResp_row_high h L.μ.period.toNat ρ κ σ hρi (fun i => by have := (hb1 i).1; omega)
    (fun i => by rw [hrz]; exact (hb1 i).2) b
  rw [hrz] at this
  rw [this, mixedEll_coeff_zero _ _ _ _ _ _ (jtG_h_det_ne_zero hc hph ρ κ hρi hκi hρ hκ h hh hσ)]

theorem leftRow_eq_zero_of_not_mem {x : ℤ} (hx : x ∉ betaX L.μ.E) :
    ellResp h L.μ.period.toNat ρ κ σ x = 0 := by
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hr1, hspan⟩ := period_span hl
  obtain ⟨hb1, hb2⟩ := listing_bounds hc hph ρ κ hρi hκi hρ hκ h hh hσ
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  by_cases h1 : ∃ i, ρ i = x
  · obtain ⟨i, rfl⟩ := h1
    exact absurd (Finset.mem_filter.mp ((hρ _).mpr ⟨i, rfl⟩)).1 hx
  by_cases h2 : ∃ i, ρ i = x - L.μ.period
  · obtain ⟨i, hi⟩ := h2
    have hx' : x = L.μ.period + ρ i := by omega
    subst hx'
    have := leftRow_high hc hph ρ κ hρi hκi hρ hκ h hh hσ i
    rw [this]
    by_cases hv : ρ i ≤ L.μ.width
    · exfalso
      refine hx ((betaX_high_iff L.legal hc hph (a := ρ i) (hb1 i).1 hv).mpr ?_)
      exact (Finset.mem_filter.mp ((hρ _).mpr ⟨i, rfl⟩)).1
    · exact jtG_h_inv_private_zero hc hph ρ κ hρi hκi hρ hκ h hh hσ (by omega)
  · push Not at h1 h2
    exact ellResp_eq_zero h L.μ.period.toNat ρ κ σ (fun i => h1 i) (fun i => by
      rw [hrz]; exact h2 i)

theorem sum_betaX_leftRow (f : ℤ → FractionRing Lambda) :
    ∑ x ∈ betaX L.μ.E, ellResp h L.μ.period.toNat ρ κ σ x * f x =
      ∑ b, (PowerSeries.coeff 1 (mixedEll h L.μ.period.toNat ρ κ σ b) * f (ρ b) +
        PowerSeries.coeff 0 (mixedEll h L.μ.period.toNat ρ κ σ b) * f (L.μ.period + ρ b)) := by
  classical
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hr1, hspan⟩ := period_span hl
  obtain ⟨hb1, hb2⟩ := listing_bounds hc hph ρ κ hρi hκi hρ hκ h hh hσ
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  set T : Finset ℤ := Finset.univ.image ρ ∪ Finset.univ.image (fun b => L.μ.period + ρ b)
    with hT
  have hsub : betaX L.μ.E ⊆ T := by
    intro x hx
    rw [hT, Finset.mem_union]
    by_cases hxr : x < L.μ.period
    · left
      obtain ⟨i, hi⟩ := (hρ x).mp (Finset.mem_filter.mpr ⟨hx, hxr⟩)
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
    · right
      obtain ⟨hx1, hx2⟩ := betaX_high L.legal hc hph hx (by omega)
      obtain ⟨i, hi⟩ := (hρ (x - L.μ.period)).mp
        (Finset.mem_filter.mpr ⟨hx1, by
          have := (mem_betaX_iff_Xw hl.1.1 _).mp hx; omega⟩)
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by omega⟩
  rw [Finset.sum_subset hsub (fun x _ hx => by
    rw [leftRow_eq_zero_of_not_mem hc hph ρ κ hρi hκi hρ hκ h hh hσ hx, zero_mul])]
  rw [hT, Finset.sum_union, Finset.sum_image (fun a _ b _ hab => hρi hab),
    Finset.sum_image (fun a _ b _ hab => hρi (by simpa using hab)), ← Finset.sum_add_distrib]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [ellResp_row h L.μ.period.toNat ρ κ σ hρi b, leftRow_high hc hph ρ κ hρi hκi hρ hκ h hh hσ b,
      mixedEll_coeff_zero _ _ _ _ _ _ (jtG_h_det_ne_zero hc hph ρ κ hρi hκi hρ hκ h hh hσ)]
  · rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hx'
    have := (hb1 i).2; have := (hb1 j).1; omega

theorem leftRow_kernel {y : ℤ} (hy : y ∈ betaY L.μ.E) (hyt : y ≠ t) :
    ∑ x ∈ betaX L.μ.E, ellResp h L.μ.period.toNat ρ κ σ x * h (x - y) = 0 := by
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hr1, hspan⟩ := period_span hl
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨hb1, hb2⟩ := listing_bounds hc hph ρ κ hρi hκi hρ hκ h hh hσ
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hdet := jtG_h_det_ne_zero hc hph ρ κ hρi hκi hρ hκ h hh hσ
  have hneg : ∀ n : ℤ, n < 0 → h n = 0 := fun n hn => (hh n (by omega)).trans (hΛ_of_neg hn)
  rw [sum_betaX_leftRow hc hph ρ κ hρi hκi hρ hκ h hh hσ (fun x => h (x - y))]
  by_cases hyr : y < L.μ.period
  · have hyC : y ∈ nativeCols L.μ t :=
      Finset.mem_erase.mpr ⟨hyt, Finset.mem_filter.mpr ⟨hy, hyr⟩⟩
    obtain ⟨c, hc'⟩ := (hκ y).mp hyC
    have := ell_one_rel h L.μ.period.toNat ρ κ σ hdet c
    rw [← this]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hrz, hc']
  · obtain ⟨hy1, hy2, hy3, hy4⟩ := betaY_high L.legal hc hph hy (by omega)
    have hyC : y - L.μ.period ∈ nativeCols L.μ t :=
      Finset.mem_erase.mpr ⟨hy3, Finset.mem_filter.mpr ⟨hy1, by omega⟩⟩
    obtain ⟨c, hc'⟩ := (hκ _).mp hyC
    have hz0 := ell_zero_rel h L.μ.period.toNat ρ κ σ hdet c
    have hσc : σ ≠ c := fun hsc => hy2 (by rw [← hc', ← hsc, hσ])
    rw [ite_eq_right hσc] at hz0
    rw [← hz0]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hneg' : h (ρ b - y) = 0 := hneg _ (by have := (hb1 b).2; omega)
    have hidx : L.μ.period + ρ b - y = ρ b - κ c := by omega
    rw [hneg', mul_zero, zero_add, hidx]


theorem leftRow_top {β : Fin k} (hβ : ρ β = L.μ.width) :
    ellResp h L.μ.period.toNat ρ κ σ (span L.μ.E : ℤ) = (jtG hΛ ρ κ)⁻¹ σ β ∧
      ellResp h L.μ.period.toNat ρ κ σ (span L.μ.E : ℤ) ≠ 0 := by
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hr1, hspan⟩ := period_span hl
  have e : (span L.μ.E : ℤ) = L.μ.period + ρ β := by omega
  rw [e, leftRow_high hc hph ρ κ hρi hκi hρ hκ h hh hσ,
    jtG_h_eq hc hph ρ κ hρi hκi hρ hκ h hh hσ]
  exact ⟨rfl, LamPort.native_eta_ne_zero L.legal hc hph ρ κ hρi hκi hρ hκ hσ hβ⟩
end Landing

theorem mixedPointValue_eq_row {L : LandingData} (hc : L.μ.case = .d) {s t : ℤ}
    (hph : L.μ.HasPhases s t) (c : LandingCoords L → FractionRing Lambda)
    (hal : ∀ z : ℤ, z < span L.μ.E → pointAlphabet c s.toNat t.toNat z = hΛ z)
    {σ : Fin (landingRows L).card}
    (hσ : listOf (landingColsMix L s.toNat t.toNat) (landingRows L).card σ = s)
    (g : OutsideG L.μ.E L.μ.width) (hd : 0 < (g.val : ℤ) - L.δ) :
    mixedPointValue c s.toNat t.toNat σ g =
      -∑ x ∈ betaX L.μ.E, ellResp (pointAlphabet c s.toNat t.toNat) L.μ.period.toNat
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s.toNat t.toNat) (landingRows L).card) σ x *
          hΛ (x - ((g.val : ℤ) - L.δ)) := by
  obtain ⟨hρi, hκi, hρ, hκ⟩ := landing_listing_facts hc hph
  set h := pointAlphabet c s.toNat t.toNat with hhdef
  have hh : ∀ n : ℤ, n < (span L.μ.E : ℤ) → h n = hΛ n := hal
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hr1, hspan⟩ := period_span hl
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  unfold mixedPointValue mixedFG
  rw [← hhdef, map_neg, mixedTheta_coeff_one]
  rw [sum_betaX_leftRow hc hph _ _ hρi hκi hρ hκ h hh hσ (fun x => hΛ (x - ((g.val : ℤ) - L.δ)))]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  obtain ⟨hb1, hb2⟩ := listing_bounds hc hph _ _ hρi hκi hρ hκ h hh hσ
  set ρ' := listOf (landingRows L) (landingRows L).card with hρ'
  simp only [outsidePosG]
  rw [hh _ (by have := (hb1 b).2; omega), hrz]
  by_cases hv : ρ' b ≤ (L.μ.width : ℤ)
  · rw [hh _ (by omega)]
  · have hz : PowerSeries.coeff 0 (mixedEll h L.μ.period.toNat
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s.toNat t.toNat) (landingRows L).card) σ b) = 0 := by
      rw [mixedEll_coeff_zero _ _ _ _ _ _ (jtG_h_det_ne_zero hc hph _ _ hρi hκi hρ hκ h hh hσ)]
      exact jtG_h_inv_private_zero hc hph _ _ hρi hκi hρ hκ h hh hσ (by omega)
    rw [hz, zero_mul, zero_mul]
end BandPort

private theorem mixed_top_normalizer {L : LandingData} (hc : L.μ.case = .d)
    {s t : ℕ} (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s)
    (β : Fin (landingRows L).card) (hβ : listOf (landingRows L) (landingRows L).card β = L.μ.width) :
    (jtG hΛ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsMix L s t) (landingRows L).card))⁻¹ σ β = mixedEta L.μ s t := by
  let B₀ := listOf (landingRows L) (landingRows L).card
  let C₀ := listOf (landingColsMix L s t) (landingRows L).card
  have hl := L.legal
  obtain ⟨hr1, hsp⟩ := period_span hl
  have hvr : (L.μ.width : ℤ) < L.μ.period := hl.2.2.1.2
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨hρi, hκi, hρ, hκ⟩ := LamPort.landing_listing_facts hc hph
  simp only [Int.toNat_natCast] at hρi hκi hρ hκ
  have hBr : Finset.univ.image B₀ = ordBp L.μ ∪ ordBm L.μ := by
    ext y
    rw [← nativeRows_eq_ord hl, hρ y]
    simp [B₀]
  have hCr : Finset.univ.image C₀ = ordCp L.μ (t : ℤ) ∪ ordCm L.μ := by
    ext y
    rw [← nativeCols_eq_ord hl (t : ℤ) (by omega), hκ y]
    simp [C₀]
  obtain ⟨-, -, -, -, hlo, hσlow⟩ := mixed_private_hyps hc hph σ hσ
  have hXv : Xw L.μ.E (L.μ.width : ℤ) = 1 := by
    rw [← mixed_Xw_high hl hc hph (x := (L.μ.width : ℤ)) (by omega) le_rfl,
      show (L.μ.period + L.μ.width : ℤ) = (span L.μ.E : ℤ) by omega,
      Xw_span (P := L.μ.E) (by omega)]
  have hvB : (L.μ.width : ℤ) ∈ ordBp L.μ := mem_ordBp.mpr ⟨⟨by omega, le_rfl⟩, hXv⟩
  have hd := LamPort.native_det_coh_ne_zero hl hc hph B₀ C₀ hρi hκi hρ hκ
  have hn := mixedEllZero_eq_mixedEta hΛ (fun m hm => hΛ_of_neg hm) (fun _ _ => rfl) hvr B₀ C₀ σ
    hρi hκi hBr hCr hσ hlo hσlow hd hvB
  have hh : B₀ β = L.μ.width := hβ
  rw [← hh, mixedEllAt_listed _ _ _ _ _ hρi, mixedEll_coeff_zero _ _ _ _ _ _ hd] at hn
  exact hn

/-- At zero returned coefficient the wave-free one-period row is the complete left coframe.
The alphabet at the top letter is allowed to differ from the generic alphabet. -/
theorem mixed_first_point_zero_return {L : LandingData} (hc : L.μ.case = .d) {s t : ℕ}
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (c : LandingCoords L → FractionRing Lambda)
    (hr0 : c (.inr (.inr (.inr 1))) = 0) (hG0 : (chartBaseG L c s t).coeff 0 ≠ 0)
    (hag : ∀ z : ℤ, 0 ≤ z → z < span L.μ.E → pointAlphabet c s t z = hΛ z)
    (σ : Fin (landingRows L).card) (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s)
    (a : OutsideG L.μ.E L.μ.width) (hd0 : 0 < a.val - L.δ) (hdN : a.val - L.δ < span L.μ.E) :
    mixedPointValue c s t σ a = -(mixedEta L.μ s t * mixedQ L.μ.E (span L.μ.E - (a.val - L.δ))) := by
  classical
  let h := pointAlphabet c s t
  let B := listOf (landingRows L) (landingRows L).card
  let C₀ := listOf (landingColsMix L s t) (landingRows L).card
  let lam := ellResp h L.μ.period.toNat B C₀ σ
  let Xs := betaX L.μ.E
  let Ys := betaY L.μ.E
  have hneg : ∀ m < 0, h m = 0 := fun m hm => by simp [h, pointAlphabet, hm]
  have hh : ∀ m : ℤ, m < span L.μ.E → h m = hΛ m := by
    intro m hm
    by_cases hn : 0 ≤ m
    · exact hag m hn hm
    · rw [hneg m (lt_of_not_ge hn), hΛ_of_neg (lt_of_not_ge hn)]
  obtain ⟨hr1, hsp⟩ := period_span L.legal
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases L.legal hc hph
  have htY : (t : ℤ) ∈ Ys := (mem_betaY_iff_Yw L.legal.1.1 t).mpr
    ⟨ht0, by omega, (mixed_slots L.legal hc hph).2.1⟩
  obtain ⟨hBi, hCi, hB, hC⟩ := LamPort.landing_listing_facts hc hph
  simp only [Int.toNat_natCast] at hBi hCi hB hC
  have hker (y : ℤ) (hy : y ∈ Ys) (hy' : y ≠ t) : ∑ x ∈ Xs, lam x * h (x-y) = 0 :=
    BandPort.leftRow_kernel hc hph B C₀ hBi hCi hB hC h hh hσ hy hy'
  have hletter (n : ℕ) (_ : (n : ℤ) ≤ span L.μ.E) : PowerSeries.coeff n
      ((chartBaseP L c s : PowerSeries (FractionRing Lambda)) *
       (chartBaseG L c s t : PowerSeries (FractionRing Lambda))⁻¹) = h n := by
    simp [h, pointAlphabet]
  have hsys := point_system_mixed hc hph c h hneg (by simpa using hG0) (by simpa using hletter)
  let G := fun y : ℤ => (chartBaseG L c s t).coeff y.toNat
  have htker : ∑ x ∈ Xs, lam x * h (x-t) = 0 := by
    have hx0 (x : ℤ) (hx : x ∈ Xs) : h (x-t) = -∑ y ∈ Ys.erase t, G y * h (x-y) := by
      have e := hsys x hx
      simp only [Int.toNat_natCast, hr0, zero_mul, sub_zero] at e
      change _ + _ = 0 at e
      linear_combination e
    calc ∑ x ∈ Xs, lam x * h (x-t) = - ∑ y ∈ Ys.erase t, G y * ∑ x ∈ Xs, lam x * h (x-y) := by
           rw [← Finset.sum_neg_distrib]
           simp_rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
           rw [Finset.sum_comm]
           refine Finset.sum_congr rfl fun x hx => ?_
           rw [hx0 x hx, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
           exact Finset.sum_congr rfl fun y _ => by ring
         _ = 0 := by
           rw [Finset.sum_eq_zero, neg_zero]
           intro y hy
           rw [hker y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy), mul_zero]
  have hall (y : ℤ) (hy : y ∈ Ys) : ∑ x ∈ Xs, lam x * h (x-y) = 0 := by
    by_cases hyt : y = t
    · simpa [hyt] using htker
    · exact hker y hy hyt
  obtain ⟨β, hβ, _⟩ := LamPort.native_top_row L.legal hc hph B C₀ hBi hCi hB hC
  obtain ⟨het, hne⟩ := BandPort.leftRow_top hc hph B C₀ hBi hCi hB hC h hh hσ hβ
  have he : lam (span L.μ.E) = mixedEta L.μ s t := het.trans (mixed_top_normalizer hc hph σ hσ β hβ)
  have hy0 : (0 : ℤ) ∈ Ys := Endpoints.mem_betaY_iff.mpr ⟨Fin.last _, SkewGluing.Profile.zeta_last _⟩
  have hdec := LamPort.cofaceDecompΛ L.μ.E L.legal.1.1 lam 0
    (fun x hx => by by_contra hn; exact hx (BandPort.leftRow_eq_zero_of_not_mem hc hph B C₀ hBi hCi hB hC h hh hσ hn))
    hne hy0 (fun y hy hy' => by
      have hyPos := (mem_betaY_iff_Yw L.legal.1.1 y).mp hy
      have hconvert : ∑ x ∈ Xs, lam x * hΛ (x-y) = ∑ x ∈ Xs, lam x * h (x-y) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [hh _ (by have := (mem_betaX_iff_Xw L.legal.1.1 x).mp hx; omega)]
      exact hconvert.trans (hall y hy)) (a.val-L.δ) hd0 hdN
  have hz : LamPort.cofaceZΛ (cellProfile L.μ.E).2 0 (a.val-L.δ) = 0 := by
    unfold LamPort.cofaceZΛ
    rw [dite_eq_right]
    rintro ⟨i, hi⟩
    exact (properCols_pos _ i).ne' hi
  rw [hz, mul_zero, add_zero, he] at hdec
  have hval := BandPort.mixedPointValue_eq_row hc hph c (by simpa using hh) (by simpa using hσ) a hd0
  simp only [Int.toNat_natCast] at hval
  exact hval.trans (congrArg Neg.neg hdec)

theorem mixed_gfull_eq_G (J : Diagram) (y : ℤ) (hy : y ≠ 0) :
    gfullK hΛ (cellProfile J).2 y = mixedG J y := by
  classical
  let P := (cellProfile J).2
  by_cases h : ∃ i, properCols P i = y
  · rw [mixedG, dite_eq_left h]
    change gfullK hΛ P y = cofaceG P h.choose
    calc gfullK hΛ P y = gfullK hΛ P (P.zeta h.choose.castSucc) :=
           congrArg (gfullK hΛ P) h.choose_spec.symm
         _ = _ := (gfullK_castSucc hΛ P _).trans (cofaceGK_hΛ_eq _ _)
  · rw [mixedG, dite_eq_right h]
    apply gfullK_eq_zero
    intro i hi
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j,rfl⟩ | rfl
    · exact h ⟨j,hi⟩
    · rw [SkewGluing.Profile.zeta_last] at hi
      exact hy hi.symm

section Affine

variable {L : LandingData} {s t : ℕ}
noncomputable local instance (priority := 2000) oreAffine {ι : Type*} :
    Algebra ℚ (CoordField ι) := OreLocalization.instAlgebra

set_option maxHeartbeats 3200000 in
/-- Integrate a neutral row at its one nonzero outside coordinate.  The positive weight
removes the last additive constant once the clock derivative has vanished. -/
theorem mixed_first_affine_of_clock {n : ℕ} {F H : Diagram} {χ ψ : Chart}
    (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L) (hc : L.μ.case = .d)
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s)
    (a b : OutsideG L.μ.E L.μ.width) (q : ℚ)
    (hline : a.val+b.val = L.μ.period+s+t+L.δ)
    (hslopes : ∀ i : OutIn L, partialField (inFine L i) (fineMixedF L t L.μ.period.toNat
      L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (.inr a)) =
      if i = .inr b then (q : CoordField (FineCoords L)) else 0)
    (hi : partialField (clockG L s) (fineMixedF L t L.μ.period.toNat L.δ
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (.inr a)) = 0) :
    fineMixedF L t L.μ.period.toNat L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (.inr a) =
      (q : CoordField (FineCoords L)) * coordElt (inFine L (.inr b)) := by
  classical
  let B := listOf (landingRows L) (landingRows L).card
  let C₀ := listOf (landingColsMix L s t) (landingRows L).card
  let f := fineMixedF L t L.μ.period.toNat L.δ B C₀ σ 1 (.inr a)
  have hF2 := fun o j => fineMixed_outside_zero_of_block hb hcur hc hph σ hσ (m := 2)
    le_rfl (by have := L.span_ge; unfold LandingData.M; omega) o j
  obtain ⟨hs, _, hl, hD, _, _⟩ := mixed_private_hyps hc hph σ hσ
  have hin := fun o (h : inKind L o = false) => hin_landing o h
  have hrel (c : FineCoords L) (hne : c ≠ outGC b) : partialField c f = 0 := by
    by_cases hcl : c = clockG L s
    · exact hcl ▸ hi
    by_cases hE : c ∈ eulerSet L
    · rcases Finset.mem_union.mp hE with h | h
      · obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp h
        obtain ⟨p, hp⟩ := partialField_lowP_fineMixedF hl hD hin (mixed_lowP_mate hc hph)
          hi' σ 1 (.inr a)
        exact hp.trans (hF2 _ _)
      · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp h
        simpa [inFine, f, B, C₀] using hslopes (.inl p)
    by_cases hG : c ∈ gSet L t
    · rcases Finset.mem_union.mp hG with h | h
      · obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp h
        have his : i ≠ s := fun h => hcl (by rw [h]; rfl)
        obtain ⟨g, hg⟩ := partialField_lowG_fineMixedF hl hD hin hi'
          (mixed_lowG_mate hc hph _ hi' his) σ 1 (.inr a)
        exact hg.trans (hF2 _ _)
      · obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp h
        have hg : g ≠ b := fun h => hne (by rw [h])
        simpa [inFine, f, B, C₀, hg] using hslopes (.inr g)
    exact partialField_fineMixedF_of_nonmoving hl hD hin c hE hG σ 1 (.inr a)
  have hw := fineWeight_fineMixedF t L.μ.period.toNat L.δ B C₀ hD σ s hσ 1 (.inr a)
  change fineWeight L t f = _ * f at hw
  have ha := (Finset.mem_Ioo.mp (Finset.mem_filter.mp a.2).1).1
  have hb' := (Finset.mem_Ioo.mp (Finset.mem_filter.mp b.2).1).1
  have hp := L.legal.period_pos
  obtain ⟨_, _, hsv, _⟩ := mixed_phases L.legal hc hph
  have ht := (mixed_phases L.legal hc hph).2.1
  have e : (s : ℤ) - ((inPos L (.inr a) : ℤ) - L.δ) + L.μ.period.toNat * 1 = b.val - t := by
    simp only [inPos, Sum.elim_inr, Int.toNat_of_nonneg (by omega : 0 ≤ a.val),
      Int.toNat_of_nonneg (by omega : 0 ≤ L.μ.period)]
    omega
  have eb : fineCoordWeight L t (outGC b) = b.val - t := by
    change (b.val.toNat : ℤ) - t = _
    rw [Int.toNat_of_nonneg (by omega)]
  rw [e, fineWeight_apply, Finset.sum_eq_single (outGC b)] at hw
  · have hq : partialField (outGC b) f = (q : CoordField (FineCoords L)) := by
      simpa [inFine, f, B, C₀] using hslopes (.inr b)
    rw [eb, hq] at hw
    have hn : ((b.val - t : ℤ) : CoordField (FineCoords L)) ≠ 0 := by
      exact_mod_cast (show b.val - t ≠ 0 by omega)
    change f = (q : CoordField (FineCoords L)) * coordElt (outGC b)
    exact (mul_left_cancel₀ hn hw).symm.trans (mul_comm _ _)
  · intro c _ hne; rw [hrel c hne, mul_zero, mul_zero]
  · exact fun h => (h (outGC_mem_weightSet b)).elim

private noncomputable def projectFine (L : LandingData) :
    LandingCoords L → MvPolynomial (FineCoords L) ℚ
  | .inl o => MvPolynomial.X (.inl o)
  | .inr (.inl w) => MvPolynomial.X (.inr (.inl w))
  | .inr (.inr (.inl u)) => MvPolynomial.X (.inr (.inr u))
  | .inr (.inr (.inr _)) => 0

set_option maxHeartbeats 3200000 in
/-- A polynomial identity at generic neutral coordinates specializes at every good
zero-return point.  Only the polynomial presentation is evaluated. -/
theorem mixed_point_affine_of_neutral (hc : L.μ.case = .d)
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s)
    (a b : OutsideG L.μ.E L.μ.width) (q : ℚ)
    (hf : fineMixedF L t L.μ.period.toNat L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (.inr a) =
      (q : CoordField (FineCoords L)) * coordElt (inFine L (.inr b)))
    (z : LandingCoords L → FractionRing Lambda) (hr : ∀ m, z (.inr (.inr (.inr m))) = 0)
    (hG : (chartBaseG L z s t).coeff 0 ≠ 0)
    (hD : (Matrix.of fun i j => pointAlphabet z s t
      (listOf (landingRows L) (landingRows L).card i -
       listOf (landingColsMix L s t) (landingRows L).card j)).det ≠ 0) :
    mixedPointValue z s t σ a = (q : FractionRing Lambda) * z (landingGC L b) := by
  classical
  let R := MvPolynomial (FineCoords L) ℚ
  let π := MvPolynomial.eval₂Hom (MvPolynomial.C : ℚ →+* R) (projectFine L)
  let ι := algebraMap R (CoordField (FineCoords L))
  let u := ι.comp π
  let z₀ : LandingCoords L → CoordField (FineCoords L) := fun k => ι (projectFine L k)
  have hu (i) : u (MvPolynomial.X i) = z₀ i := by simp [u, π, z₀]
  have hu' : (fun i => u (MvPolynomial.X i)) = z₀ := funext hu
  have hmix : L.μ.case.IsMixed := Or.inr hc
  have hPg : chartBaseP L z₀ s = fineNeutralP L := by
    simp only [chartBaseP, hmix, ite_true, add_zero]; rfl
  have hshift : returnedShift L.M L.μ.period.toNat s
      (fun m => z₀ (.inr (.inr (.inr m)))) = 0 := by
    unfold returnedShift
    exact Finset.sum_eq_zero fun m _ => by simp [z₀, projectFine, ι]
  have hGg : chartBaseG L z₀ s t = fineBaseG L t := by
    simp only [chartBaseG, hmix, ite_true, hshift, sub_zero]; rfl
  have hal : pointAlphabet z₀ s t = alphabet (fineH L t) := by
    funext n
    by_cases hn : n < 0 <;> simp [pointAlphabet, alphabet, hPg, hGg, fineH, hn, show (0 ≤ n) ↔ ¬ n < 0 by omega]
  have hG₀ : (chartBaseG L (fun i => u (MvPolynomial.X i)) s t).coeff 0 ≠ 0 := by
    rw [hu', hGg]; exact coeff_zero_fineBaseG_ne_zero L t
  obtain ⟨_, _, _, hDu, _, _⟩ := mixed_private_hyps hc hph σ hσ
  have hD₀ : (Matrix.of fun i j => pointAlphabet (fun k => u (MvPolynomial.X k)) s t
      (listOf (landingRows L) (landingRows L).card i -
       listOf (landingColsMix L s t) (landingRows L).card j)).det ≠ 0 := by
    rw [hu', hal]; exact det_const_ne_zero_of_isUnit _ _ _ _ hDu
  let ev := MvPolynomial.eval₂Hom (Rat.castHom (FractionRing Lambda)) z
  have hev : (fun i => ev (MvPolynomial.X i)) = z := by funext i; simp [ev]
  obtain ⟨p,N,hN,hrep,hgood⟩ := landingF₁_mixed_den hc s t σ a u hG₀ hD₀
  have he := landingF₁_mixed_eval hc s t σ a u hG₀ hD₀ p N hrep hN
  rw [hu'] at he
  have hread : mixedPointValue z₀ s t σ a = (q : CoordField (FineCoords L)) * z₀ (landingGC L b) := by
    rw [mixedPointValue, hal]
    change PowerSeries.coeff 1 (mixedFG (alphabet (fineH L t)) _ _ _ σ _ _) = _
    rw [fineMixedF_one_inr] at hf
    change -PowerSeries.coeff 1 (mixedTheta _ _ _ _ σ _) = _ at hf
    rw [show outsidePosG L.μ.E L.μ.width a = ((inPos L (.inr a) : ℕ) : ℤ) from
      (active_input_pos_eq a).symm]
    have hz : z₀ (landingGC L b) = coordElt (inFine L (.inr b)) := rfl
    rw [hz]
    simpa only [mixedFG, map_neg] using hf
  rw [hread] at he
  have hpoly : (MvPolynomial.C q * projectFine L (landingGC L b)) * π N = π p := by
    apply IsFractionRing.injective R (CoordField (FineCoords L))
    rw [map_mul, map_mul]
    have hq : algebraMap R (CoordField (FineCoords L)) (MvPolynomial.C q) =
        (q : CoordField (FineCoords L)) := by
      change ((algebraMap R (CoordField (FineCoords L))).comp
        (MvPolynomial.C : ℚ →+* R)) q = _
      exact eq_ratCast _ q
    rw [hq]
    exact he
  let ν := MvPolynomial.eval₂Hom (Rat.castHom (FractionRing Lambda)) (z ∘ fineEmb L)
  have hvars (k) : ν (projectFine L k) = z k := by
    rcases k with o | w | low | ret
    · simp [ν, projectFine, fineEmb]
    · simp [ν, projectFine, fineEmb]
    · simp [ν, projectFine, fineEmb]
    · simp [projectFine, hr]
  have hMaps : ν.comp π = ev := by
    apply MvPolynomial.ringHom_ext
    · intro r; exact congrArg (fun h : ℚ →+* FractionRing Lambda => h r)
        (RingHom.ext_rat ((ν.comp π).comp MvPolynomial.C) (ev.comp MvPolynomial.C))
    · intro k; simpa [π, ev, RingHom.comp_apply] using hvars k
  have hν (f) : ν (π f) = ev f := congrArg (fun h : CoordPoly L →+* FractionRing Lambda => h f) hMaps
  have hp := congrArg ν hpoly
  simp only [map_mul, hvars, hν] at hp
  have hez := landingF₁_mixed_eval hc s t σ a ev (by rwa [hev]) (by rwa [hev]) p N hrep hN
  rw [hev] at hez
  apply mul_right_cancel₀ (hgood ev (by rwa [hev]) (by rwa [hev]))
  rw [hez, ← hp]
  simp [ν]

end Affine

/-- A single point and the two values of the skew row suffice.  The upper bounds
on the shifted targets, not privacy of the original inputs, put the numerators above the mark. -/
theorem mixedCF0_of_zero_return_reads {L : LandingData} (hc : L.μ.case = .d) {s t : ℕ}
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
    (σ : Fin (landingRows L).card) (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s)
    (a b : OutsideG L.μ.E L.μ.width)
    (hline : a.val+b.val = L.μ.period+s+t+L.δ)
    (ha : 0 < a.val-L.δ) (har : a.val-L.δ < L.μ.period)
    (hb : 0 < b.val-L.δ) (hbr : b.val-L.δ < L.μ.period)
    (q : ℚ) (hq : q ≠ 0)
    (z : LandingCoords L → FractionRing Lambda) (hr0 : z (.inr (.inr (.inr 1))) = 0)
    (hG : (chartBaseG L z s t).coeff 0 ≠ 0)
    (hag : ∀ d : ℤ, 0 ≤ d → d < span L.μ.E → pointAlphabet z s t d = hΛ d)
    (hout : ∀ g : OutsideG L.μ.E L.μ.width, z (landingGC L g) =
      gfullK hΛ (cellProfile L.μ.E).2 g.val / gfullK hΛ (cellProfile L.μ.E).2 t)
    (hgt : gfullK hΛ (cellProfile L.μ.E).2 t ≠ 0)
    (hva : mixedPointValue z s t σ a = (q : FractionRing Lambda) * z (landingGC L b))
    (hvb : mixedPointValue z s t σ b = -(q : FractionRing Lambda) * z (landingGC L a)) :
    MixedCF0 L.μ s t a.val b.val := by
  obtain ⟨hr, hsp⟩ := period_span L.legal
  have hpa := (Finset.mem_filter.mp a.2)
  have hpb := (Finset.mem_filter.mp b.2)
  have ha' := Finset.mem_Ioo.mp hpa.1
  have hb' := Finset.mem_Ioo.mp hpb.1
  have hnorm := mixed_gfull_eq_gt hc hph
  have hva' := mixed_first_point_zero_return hc hph z hr0 hG hag σ hσ a ha (by omega)
  have hvb' := mixed_first_point_zero_return hc hph z hr0 hG hag σ hσ b hb (by omega)
  have ea : (span L.μ.E : ℤ) - (a.val-L.δ) = b.val + ((L.μ.width : ℤ) - s - t) := by omega
  have eb : (span L.μ.E : ℤ) - (b.val-L.δ) = a.val + ((L.μ.width : ℤ) - s - t) := by omega
  rw [hva', ea, hout, mixed_gfull_eq_G _ _ (by omega), hnorm] at hva
  rw [hvb', eb, hout, mixed_gfull_eq_G _ _ (by omega), hnorm] at hvb
  have hnon (g : OutsideG L.μ.E L.μ.width) : mixedG L.μ.E g.val ≠ 0 := by
    have hy := (Finset.mem_filter.mp g.2).2
    have hy0 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp g.2).1).1
    obtain ⟨j, hj⟩ := (properCols_ex_iff (cellProfile L.μ.E).2 g.val).mpr ⟨Endpoints.mem_betaY_iff.mp hy, by omega⟩
    unfold mixedG
    rw [dite_eq_left ⟨j,hj⟩]
    exact cofaceG_ne_zero _ _
  have hgtn : mixedGt L.μ.E t ≠ 0 := hnorm ▸ hgt
  have hq' : (q : FractionRing Lambda) ≠ 0 := by exact_mod_cast hq
  have hQa : mixedQ L.μ.E (b.val + ((L.μ.width : ℤ) - s - t)) ≠ 0 := by
    intro hz
    rw [hz, mul_zero, neg_zero] at hva
    exact mul_ne_zero hq' (div_ne_zero (hnon b) hgtn) hva.symm
  have hQb : mixedQ L.μ.E (a.val + ((L.μ.width : ℤ) - s - t)) ≠ 0 := by
    intro hz
    rw [hz, mul_zero, neg_zero] at hvb
    exact mul_ne_zero (neg_ne_zero.mpr hq') (div_ne_zero (hnon a) hgtn) hvb.symm
  refine ⟨-q, hpa.2, hpb.2, ha'.1, hb'.1, by omega, by omega,
    (mixedQ_ne_zero_iff L.legal.1.1 _ (by omega) (by omega)).mp hQa, by omega, by omega,
    (mixedQ_ne_zero_iff L.legal.1.1 _ (by omega) (by omega)).mp hQb, ?_, ?_⟩
  · push_cast; linear_combination -hva
  · push_cast; linear_combination -hvb

/-- The only intercept used in either physical coface calculation is the
clock derivative of a row with an actual nonzero outside partner. -/
def MixedClockAtActiveOff : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}, BranchCtx n F H χ ψ L →
    ¬MainFiber H χ → L.μ.case = .d → HalfTurnPair L → ∀ {s t : ℕ},
    L.μ.HasPhases (s : ℤ) (t : ℤ) → ∀ (σ : Fin (landingRows L).card),
    listOf (landingColsMix L s t) (landingRows L).card σ = s →
    ∀ (a b : OutsideG L.μ.E L.μ.width),
    firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr a) (.inr b) ≠ 0 →
    partialField (clockG L s) (fineMixedF L t L.μ.period.toNat L.δ
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (.inr a)) = 0

set_option maxHeartbeats 12800000 in
/-- A line through the active row supplies its only slope, hence its fine value
once the clock derivative is zero.  The printed slope is the actual derivative. -/
theorem mixed_active_fine_value {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L) (hc : L.μ.case = .d)
    {s t : ℕ} (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s)
    (a b : OutsideG L.μ.E L.μ.width) (hline : a.val+b.val = L.μ.period+s+t+L.δ)
    (hOn : MixedRowOnLine L s t σ (.inr a))
    (hne : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr a) (.inr b) ≠ 0)
    (hi : partialField (clockG L s) (fineMixedF L t L.μ.period.toNat L.δ
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (.inr a)) = 0) :
    ∃ q : ℚ, q ≠ 0 ∧
      partialField (inFine L (.inr b)) (fineMixedF L t L.μ.period.toNat L.δ
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (.inr a))
        = (q : CoordField (FineCoords L)) ∧
      fineMixedF L t L.μ.period.toNat L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (.inr a)
        = (q : CoordField (FineCoords L)) * coordElt (inFine L (.inr b)) := by
  classical
  have hin := fun o (ho : inKind L o = false) => hin_landing o ho
  obtain ⟨A, hA, _⟩ := mixed_row_data hb hcur hc hph σ hσ hin (.inr a) hOn
  let f := fineMixedF L t L.μ.period.toNat L.δ (listOf (landingRows L) (landingRows L).card)
    (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (.inr a)
  have hAf (i : OutIn L) : partialField (inFine L i) f = (A i : CoordField (FineCoords L)) := by
    apply (fineMap L).injective
    simpa using hA i
  have hnon := active_hent hc hph σ hσ a b hne
  have hq : A (.inr b) ≠ 0 := by
    intro h
    apply hnon
    simpa [h] using hAf (.inr b)
  have hu : ∀ i : OutIn L, i ≠ .inr b → A i = 0 := by
    refine mixed_row_unique hb hcur hc hph σ hσ hin a b (L.μ.period+s+t+L.δ) A hA
      (by omega) ?_
    intro g hg
    have hf : partialField (inFine L (.inr g)) f ≠ 0 := by
      rw [hAf]; exact_mod_cast hg
    have h := hOn (.inr g) hf
    have ha := (Finset.mem_Ioo.mp (Finset.mem_filter.mp a.2).1).1
    have hg' := (Finset.mem_Ioo.mp (Finset.mem_filter.mp g.2).1).1
    have hper := L.legal.period_pos
    simp only [inPos, Sum.elim_inr] at h
    omega
  refine ⟨A (.inr b), hq, hAf _, mixed_first_affine_of_clock hb hcur hc hph σ hσ a b _ hline ?_ hi⟩
  intro i
  rw [hAf]
  split_ifs with h
  · rw [h]
  · rw [hu i h, Rat.cast_zero]

set_option maxHeartbeats 12800000 in
theorem mixedCF0_of_active_clock {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    (hb : BranchCtx n F H χ ψ L) (hmf : ¬ MainFiber H χ) (hc : L.μ.case = .d)
    (hI : MixedClockAtActiveOff) (hRow : MixedRowsOnLineOff) (hHT : HalfTurnPair L)
    {s t : ℕ} (hph0 : L.μ.IsPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s)
    (a b : OutsideG L.μ.E L.μ.width) (hline : a.val+b.val = L.μ.period+s+t+L.δ)
    (har : a.val-L.δ < L.μ.period) (hbr : b.val-L.δ < L.μ.period)
    (hne : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr a) (.inr b) ≠ 0) :
    MixedCF0 L.μ s t a.val b.val := by
  have hph := hasPhases_of_isPhases hc hph0
  have hcur := currentEq_of_branch hb hmf
  have hsk := mixedSkewGG_of_current hb hcur hc hph0 σ (by simpa using hσ) b a
  simp only [Int.toNat_natCast] at hsk
  have hne' : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr b) (.inr a) ≠ 0 := by
    rw [hsk]; exact neg_ne_zero.mpr hne
  obtain ⟨q, hq, hA, hfa⟩ := mixed_active_fine_value hb hcur hc hph σ hσ a b hline
    (hRow n F H χ ψ L s t σ a b hb hmf hc hph hσ hne) hne (hI hb hmf hc hHT hph σ hσ a b hne)
  obtain ⟨q', _, hA', hfb⟩ := mixed_active_fine_value hb hcur hc hph σ hσ b a (by omega)
    (hRow n F H χ ψ L s t σ b a hb hmf hc hph hσ hne') hne' (hI hb hmf hc hHT hph σ hσ b a hne')
  have hskf := fine_skew_of_landing_skew hb hcur hc hph0 σ hσ b a
  rw [hA', hA] at hskf
  have hq' : q' = -q := by exact_mod_cast hskf
  obtain ⟨z, _, hout, hgt, hr, hG, hag⟩ := mixed_finePoint_with_coframes hc hph
  simp only [Int.toNat_natCast] at hG hag
  obtain ⟨hBi, hCi, hBs, hCs⟩ := LamPort.landing_listing_facts hc hph
  simp only [Int.toNat_natCast] at hBi hCi hBs hCs
  have hag' (m : ℤ) (hm : m < span L.μ.E) : pointAlphabet z s t m = hΛ m := by
    by_cases h0 : 0 ≤ m
    · exact hag m h0 hm
    · simp [pointAlphabet, show m < 0 by omega, hΛ_of_neg (show m < 0 by omega)]
  have hD := BandPort.jtG_h_det_ne_zero hc hph _ _ hBi hCi hBs hCs _ hag' hσ
  have ha := (Finset.mem_Ioo.mp (Finset.mem_filter.mp a.2).1).1
  have hb' := (Finset.mem_Ioo.mp (Finset.mem_filter.mp b.2).1).1
  have hδ : L.δ = (L.μ.width : ℤ)-L.w := rfl
  refine mixedCF0_of_zero_return_reads hc hph σ hσ a b hline (by omega) har (by omega)
    hbr q hq z (hr 1) hG hag hout hgt
    (mixed_point_affine_of_neutral hc hph σ hσ a b q hfa z hr hG hD) ?_
  simpa [hq'] using mixed_point_affine_of_neutral hc hph σ hσ b a q' hfb z hr hG hD

/-- The physical coface binder needs only the active first-intercept exclusion. -/
theorem mixedCF0InputOff_of_active_clock (hI : MixedClockAtActiveOff) : MixedCF0InputOff := by
  intro n F H χ ψ L hb hmf hc _ hact _
  obtain ⟨s,t,hph,hentry⟩ := hact
  have hm : L.μ.case.IsMixed := Or.inr hc
  rw [ite_eq_left hm] at hentry
  have hW := nonempty_of_mixed L.legal (Or.inr hc)
  have hp : L.μ.IsPhases s t := by
    rcases hph with ⟨h0,_,_⟩ | ⟨_,h⟩
    · exact absurd h0 (Finset.nonempty_iff_ne_empty.mp hW)
    · exact h
  have hs : 0 ≤ s := by have := hp.1; omega
  have ht := hp.2.2.1
  lift s to ℕ using hs
  lift t to ℕ using ht
  obtain ⟨σ,hσ,a,b,hne⟩ := hentry
  simp only [Int.toNat_natCast] at hσ hne
  have hact' : ActiveGGAt L s t a.val b.val :=
    ⟨σ, by simpa using hσ, a, b, rfl, rfl, by simpa using hne⟩
  obtain ⟨hline,hHT⟩ := activeOnLine_unwrapped_off n F H χ ψ s t a.val b.val hb hc hmf hp hact'
  have hf := active_hent hc hph σ hσ a b hne
  have hsk := fine_skew_of_landing_skew hb (currentEq_of_branch hb hmf) hc hp σ hσ b a
  have hf' : partialField (inFine L (.inr a)) (fineMixedF L t L.μ.period.toNat L.δ
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (.inr b)) ≠ 0 := by
    rw [hsk]; exact neg_ne_zero.mpr hf
  have ha : a.val - L.δ < L.μ.period := lt_of_not_ge fun h =>
    hf (mixed_wrapped_first_entry_zero hc hph σ hσ a (.inr b) h)
  have hb' : b.val - L.δ < L.μ.period := lt_of_not_ge fun h =>
    hf' (mixed_wrapped_first_entry_zero hc hph σ hσ b (.inr a) h)
  exact ⟨s,t,a.val,b.val,hp,hline,hact',
    mixedCF0_of_active_clock hb hmf hc hI mixedRowsOnLineOff hHT hp σ hσ a b hline ha hb' hne⟩

end SkewRibbonRecognition
