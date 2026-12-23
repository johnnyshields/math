-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/EmptyToepSpec.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/EmptyToepSpec.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/EmptyToepSpec.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.LambdaPointOrdSpecH
import SkewRibbonRecognition.Cofaces.OrdFlagsH
import SkewRibbonRecognition.Cofaces.OrdRowsH

/-!
# The structured chart point, with the outside denominator coordinates exposed

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:source-chart`, `ph:zero-matrix`): the point of
`lambda_point_ordH` together with its explicit coordinates.  The low denominator coordinates are
the fixed-word solution `g`, the low numerator coordinates are the coefficients of
`(X^t + ∑ g_y X^y) · ∑ hk_n z^n`, and the returned coordinates other than `R_1` are zero.

* `lambda_point_ord_spec2H`: `lambda_point_ord_specH` with `c (landingGC o) = g o.val`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison
open scoped Matrix

section Ord

variable {K : Type*} [Field K] (hk : ℤ → K) (hneg : ∀ m < 0, hk m = 0)
  (hdetK : ∀ {k : ℕ} {ξ ζ : Fin k → ℤ}, StrictAnti ξ → StrictAnti ζ → (∀ i, ζ i ≤ ξ i) →
    (jtK hk ξ ζ).det ≠ 0)
variable {L : LandingData} (hc : L.μ.case = .a) {s t : ℤ}
  (hph : L.μ.HasPhases s t)
include hneg hdetK hc hph

/-- **The structured point of `lambda_point_ordH`.** -/
theorem lambda_point_ord_spec2H :
    ∃ (g : ℤ → K) (c : LandingCoords L → K),
      (∀ y, y ∉ fixedColsA L.μ t → g y = 0) ∧
      (∀ x ∈ fixedRowsA L.μ s, hk (x - t) + ∑ y ∈ fixedColsA L.μ t, g y * hk (x - y) = 0) ∧
      (chartG L c s.toNat t.toNat).coeff 0 ≠ 0 ∧ (∀ n : ℕ, n < 2 * L.μ.period.toNat →
        PowerSeries.coeff n ((chartP L c s.toNat : PowerSeries K) *
          (chartG L c s.toNat t.toNat : PowerSeries K)⁻¹) = hk n) ∧
      (∀ k : ℕ, c (.inr (.inr (.inl (.inr k)))) = g k) ∧
      (∀ k : ℕ, c (.inr (.inr (.inl (.inl k)))) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          ((if p.1 = t.toNat then 1 else 0) + g p.1) * hk (p.2 : ℤ)) ∧
      (∀ m : ℕ, m ≠ 1 → c (.inr (.inr (.inr m))) = 0) ∧
      (c (.inr (.inr (.inr 1))) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (s.toNat + L.μ.period.toNat),
          ((if p.1 = t.toNat then 1 else 0) + g p.1) * hk (p.2 : ℤ)) ∧
      (∀ o : OutsideG L.μ.E L.μ.width, c (landingGC L o) = g o.val) ∧
      (∀ o : OutsideG L.μ.E L.μ.width, c (.inr (.inl (⟨L.M - 1, by
        have := L.span_ge; unfold LandingData.M; omega⟩, .inr o))) =
          g ((L.μ.period.toNat : ℤ) + o.val)) := by
  classical
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -, -, -, -, -, -, hYt, -⟩ :=
    ordWordsH hl hc hph
  obtain ⟨hr1, hspan⟩ := period_span hl
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hsz : ((s.toNat : ℕ) : ℤ) = s := Int.toNat_of_nonneg (by omega)
  have htz : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg ht0
  have hX := mem_betaX_iff_Xw hJ
  have hY := mem_betaY_iff_Yw hJ
  have htY : t ∈ betaY L.μ.E := (hY t).mpr ⟨ht0, by omega, hYt⟩
  obtain ⟨g, hg0, hrow0, hgnz⟩ := fixed_solution_ordH hk hdetK L.μ hl hc hph htY
  have hCnn : ∀ y ∈ fixedColsA L.μ t, 0 ≤ y := fun y hy => by
    rcases Finset.mem_union.mp hy with h | h
    · have := (hY y).mp (Finset.mem_of_mem_erase h); omega
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h
      have := (Finset.mem_filter.mp hz).2; omega
  obtain ⟨Gt, hGtg⟩ : ∃ Gt : ℕ → K, ∀ e : ℕ, Gt e = g e := ⟨fun e => g e, fun _ => rfl⟩
  obtain ⟨Gp, hGpdef⟩ : ∃ Gp : PowerSeries K, Gp =
      PowerSeries.X ^ t.toNat + ∑ e ∈ (fixedColsA L.μ t).image Int.toNat,
        PowerSeries.C (Gt e) * PowerSeries.X ^ e := ⟨_, rfl⟩
  have himg : ∀ (F : ℕ → K),
      ∑ e ∈ (fixedColsA L.μ t).image Int.toNat, F e =
        ∑ y ∈ fixedColsA L.μ t, F y.toNat := fun F =>
    Finset.sum_image fun y hy y' hy' h => by
      have := hCnn y hy; have := hCnn y' hy'; omega
  -- the fixed rows of `G_p H`
  have hrow : ∀ x ∈ fixedRowsA L.μ s, PowerSeries.coeff x.toNat (Gp * lambdaK hk) = 0 := by
    intro x hx
    have hx0 : 0 ≤ x := by
      have hx' := Finset.mem_of_mem_erase hx
      rcases Finset.mem_union.mp hx' with h | h
      · have := (hX x).mp h; omega
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h; have := (Finset.mem_filter.mp hz).2; omega
    rw [hGpdef, add_mul, Finset.sum_mul, map_add, map_sum, coeff_X_pow_mul_lambdaK hk hneg, himg]
    have hc' : ∀ y ∈ fixedColsA L.μ t, PowerSeries.coeff x.toNat
        (PowerSeries.C (Gt y.toNat) * PowerSeries.X ^ y.toNat * lambdaK hk) = g y * hk (x - y) :=
      fun y hy => by
        have := hCnn y hy
        rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_X_pow_mul_lambdaK hk hneg]
        rw [hGtg, Int.toNat_of_nonneg this, Int.toNat_of_nonneg hx0]
    rw [Finset.sum_congr rfl hc', Int.toNat_of_nonneg hx0, htz]
    exact hrow0 x hx
  set Pt : ℕ → K := fun e => PowerSeries.coeff e (Gp * lambdaK hk) with hPtdef
  set Rt : ℕ → K := fun m => if m = 1 then Pt (s.toNat + L.μ.period.toNat) else 0 with hRtdef
  have mLG : ∀ e : ℕ, e ∈ lowGPositions L t.toNat ↔
      e < L.μ.width + 1 ∧ e ≠ t.toNat ∧ (e : ℤ) ∈ betaY L.μ.E :=
    fun e => by simp only [lowGPositions, Finset.mem_filter, Finset.mem_range]
  have mAC : ∀ y : ℤ, y ∈ availableCols L.μ.E L.μ.width ↔
      ((L.μ.width : ℤ) < y ∧ y < span L.μ.E) ∧ y ∈ betaY L.μ.E :=
    fun y => by simp only [availableCols, Finset.mem_filter, Finset.mem_Ioo]
  have mLP : ∀ e : ℕ, e ∈ lowPPositions L ↔ e < L.μ.width + 1 ∧ (e : ℤ) ∉ betaX L.μ.E :=
    fun e => by simp only [lowPPositions, Finset.mem_filter, Finset.mem_range]
  have mAR : ∀ y : ℤ, y ∈ availableRows L.μ.E L.μ.width ↔
      ((L.μ.width : ℤ) < y ∧ y < span L.μ.E) ∧ y ∉ betaX L.μ.E :=
    fun y => by simp only [availableRows, Finset.mem_filter, Finset.mem_Ioo]
  -- the coefficients of `G_p`
  have hGp : ∀ e : ℕ, PowerSeries.coeff e Gp = (if e = t.toNat then 1 else 0) + Gt e := by
    intro e
    rw [hGpdef, coeff_X_pow_add_sum, add_right_inj]
    by_cases he : (e : ℤ) ∈ fixedColsA L.μ t
    · rw [ite_eq_left (Finset.mem_image.mpr ⟨_, he, by simp⟩)]
    · rw [hGtg, hg0 e he, ite_self]
  -- the denominator below `2r`
  have hG : ∀ e : ℕ, e < 2 * L.μ.period.toNat →
      (chartG L (specC L Pt Gt Rt) s.toNat t.toNat).coeff e = PowerSeries.coeff e Gp := by
    intro e he
    rw [coeff_chartG_specC_ord hc Pt Gt Rt s.toNat t.toNat he, hGp, add_assoc, add_assoc]
    congr 1
    by_cases hf : (e : ℤ) ∈ fixedColsA L.μ t
    · unfold fixedColsA at hf
      rcases Finset.mem_union.mp hf with h | h
      · have hYm := Finset.mem_of_mem_erase h
        have hY' := (hY _).mp hYm
        have hne := Finset.ne_of_mem_erase h
        have c0 : e ≠ t.toNat := by omega
        by_cases hev : e < L.μ.width + 1
        · have c1 : e ∈ lowGPositions L t.toNat := (mLG e).mpr ⟨hev, c0, hYm⟩
          have c2 : ¬ (e : ℤ) ∈ availableCols L.μ.E L.μ.width := fun h' => by
            have := ((mAC _).mp h').1.1; omega
          have c3 : ¬ (L.μ.period.toNat ≤ e ∧ ((e - L.μ.period.toNat : ℕ) : ℤ) ∈
              availableCols L.μ.E L.μ.width) := fun h' => by omega
          rw [if_pos c1, if_neg c2, if_neg c3, hGtg]; ring
        · have c1 : ¬ e ∈ lowGPositions L t.toNat := fun h' => hev ((mLG e).mp h').1
          have c2 : (e : ℤ) ∈ availableCols L.μ.E L.μ.width :=
            (mAC _).mpr ⟨⟨by omega, hY'.2.1⟩, hYm⟩
          have c3 : ¬ (L.μ.period.toNat ≤ e ∧ ((e - L.μ.period.toNat : ℕ) : ℤ) ∈
              availableCols L.μ.E L.μ.width) := fun h' => by
            have := ((mAC _).mp h'.2).1.1
            have := h'.1
            push_cast [this] at *; omega
          rw [if_neg c1, if_pos c2, if_neg c3, hGtg]; ring
      · obtain ⟨y, hy, hye⟩ := Finset.mem_image.mp h
        obtain ⟨hyY, hyv, hyr⟩ := Finset.mem_filter.mp hy
        have c1 : ¬ e ∈ lowGPositions L t.toNat := fun h' => by
          have := ((mLG e).mp h').1; omega
        have c2 : ¬ (e : ℤ) ∈ availableCols L.μ.E L.μ.width := fun h' => by
          have := ((mAC _).mp h').1.2; omega
        have hey : ((e - L.μ.period.toNat : ℕ) : ℤ) = y := by
          have : L.μ.period.toNat ≤ e := by omega
          push_cast [this]; omega
        have c3 : L.μ.period.toNat ≤ e ∧ ((e - L.μ.period.toNat : ℕ) : ℤ) ∈
            availableCols L.μ.E L.μ.width :=
          ⟨by omega, (mAC _).mpr ⟨⟨by omega, by omega⟩, by rw [hey]; exact hyY⟩⟩
        rw [if_neg c1, if_neg c2, if_pos c3, hGtg]; ring
    · have hGe : Gt e = 0 := by rw [hGtg]; exact hg0 e hf
      have hA : ¬ e ∈ lowGPositions L t.toNat := fun h => by
        obtain ⟨h1, h2, h3⟩ := (mLG e).mp h
        exact hf (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨by omega, h3⟩))
      have hB : ¬ (e : ℤ) ∈ availableCols L.μ.E L.μ.width := fun h => by
        obtain ⟨⟨h1, h2⟩, h3⟩ := (mAC _).mp h
        exact hf (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨by omega, h3⟩))
      have hC' : ¬ (L.μ.period.toNat ≤ e ∧ ((e - L.μ.period.toNat : ℕ) : ℤ) ∈
          availableCols L.μ.E L.μ.width) := fun h => by
        obtain ⟨⟨h1, h2⟩, h3⟩ := (mAC _).mp h.2
        have hle := h.1
        exact hf (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr
          ⟨h3, h1, by push_cast [hle] at h2 ⊢; omega⟩, by push_cast [hle]; omega⟩))
      rw [hGe, if_neg hA, if_neg hB, if_neg hC']
      ring
  have hGc : (chartG L (specC L Pt Gt Rt) s.toNat t.toNat).coeff 0 ≠ 0 := by
    rw [hG 0 (by omega), hGp]
    by_cases ht : t = 0
    · have h0 : (0 : ℤ) ∉ fixedColsA L.μ t := by
        simp only [fixedColsA, Finset.mem_union, Finset.mem_erase, Finset.mem_image,
          privY, Finset.mem_filter, not_or]
        refine ⟨fun h => h.1 (by omega), ?_⟩
        rintro ⟨z, hz, hzn⟩; have := hz.2; omega
      rw [if_pos (by omega)]
      rw [hGtg, Nat.cast_zero, hg0 0 h0, add_zero]
      exact one_ne_zero
    · rw [if_neg (by omega), zero_add, hGtg]
      exact hgnz ht
  have hG0 : PowerSeries.constantCoeff
      (chartG L (specC L Pt Gt Rt) s.toNat t.toNat : PowerSeries K) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
    exact hGc
  -- the numerator below `2r`
  have hP : ∀ e : ℕ, e < 2 * L.μ.period.toNat →
      (chartP L (specC L Pt Gt Rt) s.toNat).coeff e = Pt e := by
    intro e he
    rw [coeff_chartP_specC_ord hc Pt Gt Rt s.toNat he]
    have hRt1 : Rt 1 = Pt (s.toNat + L.μ.period.toNat) := by simp [hRtdef]
    by_cases hf : (e : ℤ) ∈ fixedRowsA L.μ s
    · have hPt : Pt e = 0 := by
        have := hrow _ hf
        simp only [Int.toNat_natCast] at this
        exact this
      have hnr : e ≠ s.toNat + L.μ.period.toNat := fun h => by
        have : (e : ℤ) = L.μ.period + s := by rw [h]; push_cast; omega
        exact (Finset.notMem_erase _ _) (this ▸ hf)
      rw [hPt]; simp [hnr]
    · have hcase : (e : ℤ) = L.μ.period + s ∨ (e : ℤ) ∉ fixedRows L.μ := by
        by_cases h : (e : ℤ) = L.μ.period + s
        · exact Or.inl h
        · exact Or.inr fun h' => hf (Finset.mem_erase.mpr ⟨h, h'⟩)
      rcases hcase with hre | hfr
      · have hrsX : (e : ℤ) ∈ betaX L.μ.E := by
          obtain ⟨-, -, -, hWX, -⟩ := ordinary_flagsH hl hc hph
          rw [hre]; exact hWX s (mem_ordMarkRows.2 (Or.inl rfl))
        have hnr : e = s.toNat + L.μ.period.toNat := by omega
        have c1 : ¬ e ∈ lowPPositions L := fun h' => by
          have := ((mLP e).mp h').1; omega
        have c2 : ¬ (e : ℤ) ∈ availableRows L.μ.E L.μ.width := fun h' =>
          ((mAR _).mp h').2 hrsX
        have c3 : ¬ (L.μ.period.toNat ≤ e ∧ ((e - L.μ.period.toNat : ℕ) : ℤ) ∈
            availableRows L.μ.E L.μ.width) := fun h' => by
          have := ((mAR _).mp h'.2).1.1
          have := h'.1
          push_cast [this] at *; omega
        rw [if_neg c1, if_neg c2, if_neg c3, if_pos hnr, hRt1, hnr]; ring
      · have hX' : (e : ℤ) ∉ betaX L.μ.E := fun h => hfr (Finset.mem_union_left _ h)
        have hpr : ∀ y, y ∈ privX L.μ → (e : ℤ) ≠ L.μ.period + y := fun y hy h =>
          hfr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hy, h.symm⟩))
        have hnr : e ≠ s.toNat + L.μ.period.toNat := fun h => by
          have hrs : (e : ℤ) = L.μ.period + s := by rw [h]; push_cast; omega
          obtain ⟨-, -, -, hWX, -⟩ := ordinary_flagsH hl hc hph
          exact hX' (by rw [hrs]; exact hWX s (mem_ordMarkRows.2 (Or.inl rfl)))
        by_cases hev : e < L.μ.width + 1
        · rw [if_pos ((mLP e).mpr ⟨hev, hX'⟩),
            if_neg (fun h => by have := ((mAR _).mp h).1.1; omega), if_neg hnr,
            if_neg (fun h => by have := h.1; omega)]
          ring
        · by_cases heN : (e : ℤ) < span L.μ.E
          · rw [if_neg (fun h => hev ((mLP e).mp h).1),
              if_pos ((mAR _).mpr ⟨⟨by omega, heN⟩, hX'⟩), if_neg hnr,
              if_neg (fun h => by have := ((mAR _).mp h.2).1.1; omega)]
            ring
          · have heN' : (span L.μ.E : ℤ) < e := by
              rcases (show (e : ℤ) = span L.μ.E ∨ (span L.μ.E : ℤ) < e by omega) with h | h
              · exact absurd ((hX _).mpr ⟨by omega, by omega, by rw [h]; exact Xw_span (by omega)⟩)
                  hX'
              · exact h
            have hmem : ((e - L.μ.period.toNat : ℕ) : ℤ) ∉ betaX L.μ.E := fun h =>
              hpr _ (Finset.mem_filter.mpr ⟨h, by omega, by omega⟩) (by omega)
            rw [if_neg (fun h => hev ((mLP e).mp h).1),
              if_neg (fun h => by have := ((mAR _).mp h).1.2; omega), if_neg hnr,
              if_pos ⟨by omega, (mAR _).mpr ⟨⟨by omega, by omega⟩, hmem⟩⟩]
            ring
  -- the quotient
  have hconv : ∀ e : ℕ, e < 2 * L.μ.period.toNat →
      PowerSeries.coeff e ((chartP L (specC L Pt Gt Rt) s.toNat : PowerSeries _)) =
        PowerSeries.coeff e
          ((chartG L (specC L Pt Gt Rt) s.toNat t.toNat : PowerSeries _) * lambdaK hk) := by
    intro e he
    rw [Polynomial.coeff_coe, hP e he]
    simp only [hPtdef]
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [Polynomial.coeff_coe, hG p.1 (by omega)]
  refine ⟨g, specC L Pt Gt Rt, hg0, hrow0, hGc, fun n hn => ?_, fun k => ?_, fun k => ?_,
    fun m hm => ?_, ?_, fun o => ?_, fun o => ?_⟩
  · rw [coeff_div_of_trunc hG0 hconv hn, coeff_lambdaK]
  · simp only [specC, hGtg]
  · simp only [specC, hPtdef, PowerSeries.coeff_mul, coeff_lambdaK]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hGp, hGtg]
  · simp only [specC, hRtdef, if_neg hm]
  · simp only [specC, hRtdef, if_pos rfl, hPtdef, PowerSeries.coeff_mul, coeff_lambdaK]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hGp, hGtg]
  · have hoo : (0 : ℤ) ≤ o.val := by
      have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp o.2).1).1
      omega
    simp only [landingGC, specC, hGtg]
    congr 1
    omega
  · have hoo : (0 : ℤ) ≤ o.val := by
      have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp o.2).1).1
      omega
    have hM1 : 1 ≤ L.M := by have := L.span_ge; unfold LandingData.M at *; omega
    simp only [specC, hGtg]
    congr 1
    have : L.M - (L.M - 1) = 1 := by omega
    rw [this]
    omega

end Ord

end SkewRibbonRecognition
