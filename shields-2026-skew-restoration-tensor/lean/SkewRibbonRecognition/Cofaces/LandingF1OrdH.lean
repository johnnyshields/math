-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/LandingF1OrdH.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/LandingF1OrdH.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/LandingF1OrdH.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ChartBaseOrdH
import SkewRibbonRecognition.Cofaces.OrdFlagsH
import SkewRibbonRecognition.Cofaces.OrdRowsH
import SkewRibbonRecognition.Cofaces.LandingSupport
import SkewRibbonRecognition.Cofaces.LandingCurrent

/-!
# The first response of an ordinary landing at a numerator input

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:first-response`, `ph:gradient`): the numerator entries
of the first response vector `landingF₁` at an ordinary landing, from the left record of the
wave-free chart.

At an available numerator `p` with `v < p - δ < r`, `landingF₁ (.inl p)` is `0` unless `p - δ` is a
native row of `J`, and then it is the coefficient `-cf_{p-δ} / cf_{r+s}` of the left coframe of
`J` over the chart alphabet (`landingF₁_inl_ordinaryH`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Matrix

section Lists

variable {L : LandingData} (hc : L.μ.case = .a) {s t : ℤ}
  (hph : L.μ.HasPhases s t)
include hc hph

theorem landingColsOrd_eq_f1H : landingColsOrd L t.toNat = nativeCols L.μ t := by
  classical
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWordsH hl hc hph
  obtain ⟨hr1, hspan⟩ := period_span hl
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have htz : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg ht0
  ext y
  simp only [landingColsOrd, nativeCols, SkewGluing.FoldSupplied.mixColSet, Finset.mem_image,
    Finset.mem_erase, Finset.mem_filter]
  constructor
  · rintro ⟨k, ⟨hkt, hk⟩, rfl⟩
    have hk' := (mem_nativeColSet_iff hJ (by omega : 0 < L.μ.period.toNat) (by omega)).1 hk
    refine ⟨by omega, ?_, by omega⟩
    exact hk'.2
  · rintro ⟨hyt, hy, hyr⟩
    have hy0 := ((mem_betaY_iff_Yw hJ y).1 hy).1
    refine ⟨y.toNat, ⟨by omega, ?_⟩, by omega⟩
    refine (mem_nativeColSet_iff hJ (by omega : 0 < L.μ.period.toNat) (by omega)).2 ⟨by omega, ?_⟩
    rw [Int.toNat_of_nonneg hy0]; exact hy

theorem landing_lists_cardH : (landingColsOrd L t.toNat).card = (landingRows L).card := by
  classical
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWordsH hl hc hph
  obtain ⟨hr1, hspan⟩ := period_span hl
  rw [landingColsOrd_eq_f1H hc hph, landingRows_eq L]
  have hcnt := ordinary_threshold_countsH hl hc hph 0 le_rfl (by omega)
  rw [if_pos rfl] at hcnt
  have hY : ((betaY L.μ.E).filter fun y => 0 ≤ y ∧ y < L.μ.period).card =
      ((betaY L.μ.E).filter (· < L.μ.period)).card := by
    congr 1; ext y
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ((mem_betaY_iff_Yw hJ y).1 h.1).1, h.2⟩⟩
  have hX : ((betaX L.μ.E).filter fun x => 0 ≤ x ∧ x < L.μ.period).card =
      ((betaX L.μ.E).filter (· < L.μ.period)).card := by
    congr 1; ext x
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, betaX_pos h.1 |>.le, h.2⟩⟩
  rw [hY, hX] at hcnt
  have htY : t ∈ (betaY L.μ.E).filter (· < L.μ.period) := by
    refine Finset.mem_filter.2 ⟨?_, by omega⟩
    exact (mem_betaY_iff_Yw hJ t).2 ⟨ht0, by omega, (ordWordsH hl hc hph).2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  unfold nativeCols nativeRows
  rw [Finset.card_erase_of_mem htY]
  have h1 : 0 < ((betaY L.μ.E).filter (· < L.μ.period)).card := Finset.card_pos.2 ⟨t, htY⟩
  omega

set_option maxHeartbeats 800000 in
/-- **`landingF₁` at a numerator input of an ordinary landing.**  If `p - δ` is a private row,
`v < p - δ < r`, the response at `p` is `-cf_{p-δ} / cf_{r+s}` when `p - δ` is a native row of `J`
and `0` otherwise. -/
theorem landingF₁_inl_ordinaryH (σ : Fin (landingRows L).card) (p : OutsideP L.μ.E L.μ.width)
    (hb1 : (L.μ.width : ℤ) < p.val - L.δ) (hb2 : p.val - L.δ < L.μ.period) :
    landingF₁ L s.toNat t.toNat σ (.inl p) =
      if p.val - L.δ ∈ betaX L.μ.E then
        -cfK (landingBaseAlphabet L s.toNat t.toNat) (cellProfile L.μ.E).2 (p.val - L.δ) /
          cfK (landingBaseAlphabet L s.toNat t.toNat) (cellProfile L.μ.E).2 (L.μ.period + s)
      else 0 := by
  classical
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWordsH hl hc hph
  have hcard := landing_lists_cardH hc hph
  set B₀ := listOf (landingRows L) (landingRows L).card with hB₀
  set C₀ := listOf (landingColsOrd L t.toNat) (landingRows L).card with hC₀
  have hBi : Function.Injective B₀ := listOf_injective _ rfl
  have hCi : Function.Injective C₀ := listOf_injective _ hcard
  have hB : ∀ x, x ∈ Finset.univ.image B₀ ↔ x ∈ betaX L.μ.E ∧ 0 < x ∧ x < L.μ.period := fun x => by
    rw [hB₀, mem_image_listOf _ rfl, landingRows_eq L]
    unfold nativeRows
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, betaX_pos h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have hC : ∀ y, y ∈ Finset.univ.image C₀ ↔
      y ∈ betaY L.μ.E ∧ 0 ≤ y ∧ y < L.μ.period ∧ y ≠ t := fun y => by
    rw [hC₀, mem_image_listOf _ hcard, landingColsOrd_eq_f1H hc hph]
    unfold nativeCols
    simp only [Finset.mem_erase, Finset.mem_filter]
    constructor
    · rintro ⟨hyt, hy, hyr⟩
      exact ⟨hy, ((mem_betaY_iff_Yw hJ y).1 hy).1, hyr, hyt⟩
    · rintro ⟨hy, -, hyr, hyt⟩
      exact ⟨hyt, hy, hyr⟩
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hsz : ((s.toNat : ℕ) : ℤ) = s := Int.toNat_of_nonneg (by omega)
  set b := p.val - L.δ with hbdef
  have hmix : ¬ L.μ.case.IsMixed := not_isMixed_of_a hc
  have hF : landingF₁ L s.toNat t.toNat σ (.inl p) =
      PowerSeries.coeff 1 (lambdaSeries (landingBaseAlphabet L s.toNat t.toNat)
        L.μ.period.toNat (s.toNat : ℤ) B₀ C₀ b) := by
    unfold landingF₁
    rw [if_neg hmix]
    rfl
  rw [hF]
  have hbr : lambdaSeries (landingBaseAlphabet L s.toNat t.toNat) L.μ.period.toNat (s.toNat : ℤ) B₀
      C₀ b = rowRecordAt (landingBaseAlphabet L s.toNat t.toNat) L.μ.period.toNat (s.toNat : ℤ)
        B₀ C₀ b := by
    unfold lambdaSeries lambdaBase
    rw [if_neg (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega)]
    simp only [Int.toNat_zero, pow_zero, one_mul]
    rw [Int.emod_eq_of_lt (by omega) (by omega), if_neg (by omega)]
  rw [hbr]
  unfold rowRecordAt
  by_cases hex : ∃ i, B₀ i = b
  · rw [dif_pos hex]
    have hbX : b ∈ betaX L.μ.E := by
      obtain ⟨i, hi⟩ := hex
      have := (hB (B₀ i)).1 (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      rw [hi] at this
      exact this.1
    rw [if_pos hbX]
    have := chartBase_leftRecord_privateH hc hph B₀ C₀ hBi hCi hB hC hex.choose
      (by rw [hex.choose_spec]; omega)
    rw [hex.choose_spec] at this
    rw [hsz]
    exact this
  · rw [dif_neg hex]
    have hbX : b ∉ betaX L.μ.E := fun h => hex (by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 ((hB b).2 ⟨h, by omega, hb2⟩)
      exact ⟨i, hi⟩)
    rw [if_neg hbX]
    simp

end Lists

end SkewRibbonRecognition
