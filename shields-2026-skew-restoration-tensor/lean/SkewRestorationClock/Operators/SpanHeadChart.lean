/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/SpanHeadChart.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.SpanHead
import SkewRestorationClock.Ribbon.HeadCuts
import SkewRestorationClock.Ribbon.BoardsEqual
import SkewRestorationClock.Operators.HeadsCuts

/-!
# `lem:span-head` for the boards of a chart

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`).

`span_head_boards` supplies, for Schur-equal profiles of a chart and its mate, the proper boards
as padded inverses of `M_𝓗` with the seat conditions and the common sum `𝒦⁺ + 𝒦⁻`;
`chart_head_cuts` (Words) supplies the cuts at the window ends.  `lem_span_head_chart` is
`lem_span_head` for these boards with those inputs discharged.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

theorem span_head_boards {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) :
    ∃ (CF IF CH IH : Finset (Fin (Prof.span PF + 1)))
      (hF : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF)
      (hH : IsPaddedInverse (mulMat (Prof.span PF) jtSeries)
        (hm ▸ Prof.properPaddedInverse PH) CH IH),
      (0 : Fin (Prof.span PF + 1)) ∉ CF ∧ (0 : Fin (Prof.span PF + 1)) ∉ CH ∧
      Fin.last (Prof.span PF) ∉ IF ∧ Fin.last (Prof.span PF) ∉ IH ∧
      kOp (Prof.properPaddedInverse PF)
          (unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries)
          (unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries) +
        kOp (antiT (Prof.properPaddedInverse PF))
          (unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries)
          (unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) =
      kOp (hm ▸ Prof.properPaddedInverse PH)
          (unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries)
          (unitU (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) +
        kOp (antiT (hm ▸ Prof.properPaddedInverse PH))
          (unitU (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries)
          (unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) := by
  have hsp : SkewGluing.span PF.cells = SkewGluing.span PH.cells :=
    span_eq_of_cellSchur_eq PF.isConnectedSkew_cells PH.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
  have hpos : 0 < SkewGluing.span PF.cells := by
    have := PF.isConnectedSkew_cells
    have h := span_eq_of_isConnectedSkew this
    have h2 := minContent_le (maxContent_mem this.2.1)
    omega
  set L : ℕ+ := ⟨SkewGluing.span PF.cells, hpos⟩ with hLdef
  obtain ⟨CF, IF, hF, h0F, hlF, hχF⟩ := board_of_profile PF L rfl (Prof.span PF) rfl
  obtain ⟨CH, IH, hH, h0H, hlH, hχH⟩ := board_of_profile PH L hsp (Prof.span PF) hm
  have hχ : coeff (Prof.span PF) (valueV (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) =
      coeff (Prof.span PF) (valueV (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) := by
    rw [hχF, hχH, hS]
  have hH0 : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  exact ⟨CF, IF, CH, IH, hF, hH, h0F, h0H, hlF, hlH,
    common_K_sum hF hH h0F h0H hlF hlH hH0 hχ (exists_letter_derivation (Prof.span PF))
      (exists_variation (Prof.span PF))⟩

/-- **`lem:span-head` for the boards of a chart** (one occurrence, reading `σ`): the cuts and the
common sum are discharged by `chart_head_cuts` and `span_head_boards`; the other inputs are those of
`lem_span_head`. -/
theorem lem_span_head_chart {F : Diagram} {χ : Chart} {p : ℕ} (hchart : IsProperLegalOfPitch χ p)
    (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ} (PF : Profile (r + 1))
    (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) {t : ℕ} (ht : t < span χ.D)
    (hm : Prof.span PH = Prof.span PF)
    {n : ℕ} (P : Profile n) (hspanP : Prof.span P = χ.ω.width) (ι : LambdaField →+* LaurentSeries KK) (c : KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom (Prof.topLetter P) c p)
    (hw : t * p + (Prof.span P + 1) ≤ Prof.span PF + 1)
    (hhead : blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (Prof.span P + 1) = Prof.fullPaddedInverse P)
    (hC : ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (Finset.univ.filter fun j => winEmb (t * p) (Prof.span P) hw j ∈ CH) =
      insert 0 (Finset.univ.image (Prof.properCol P)))
    (hI : ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (Finset.univ.filter fun j => winEmb (t * p) (Prof.span P) hw j ∈ IH) =
      insert (Fin.last (Prof.span P)) (Finset.univ.image (Prof.properRow P)))
    -- regularity of the exterior gauge of the mate at the pole
    (hU : ∀ k ≤ Prof.span P, Regular (ι (coeff k (unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries))))
    (hUi : ∀ k ≤ Prof.span P, Regular (ι (coeff k (unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries)⁻¹)))
    -- the expansion data of the principal block of the mate head
    (π q lam : Fin (Prof.span P + 1) → Fin (Prof.span P + 1) → PowerSeries KK)
    (υ ω : Fin (Prof.span P + 1) → PowerSeries KK) (γ : PowerSeries KK)
    (hP : ∀ i k, ι (mulMat (Prof.span P) (unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries)⁻¹ i k) =
      ofPowerSeries ℤ KK (π i k))
    (hQ : ∀ l j, ι (mulMat (Prof.span P) (unitU (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries)⁻¹ l j) =
      ofPowerSeries ℤ KK (q l j))
    (hLr : ∀ k l, ι (Prof.properPaddedInverse P k l) = ofPowerSeries ℤ KK (lam k l))
    (hu : ∀ k, ι (borderU (mulMat (Prof.span P) jtSeries) (Prof.properPaddedInverse P) 0 k) =
      ofPowerSeries ℤ KK (υ k))
    (hw' : ∀ l, ι (borderW (mulMat (Prof.span P) jtSeries) (Prof.properPaddedInverse P)
      (Fin.last (Prof.span P)) l) = ofPowerSeries ℤ KK (ω l))
    (hχ : ι (borderChi (mulMat (Prof.span P) jtSeries) (Prof.properPaddedInverse P) 0
      (Fin.last (Prof.span P))) = HahnSeries.single (1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK γ)
    (hγ : constantCoeff γ ≠ 0)
    -- the other reading of the mate is regular at the pole; the source sum has residue `e ⊗ e_w`
    (hY : ∀ i j, Regular (ι (kOp (blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (Prof.span P + 1))
      (unitU (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) (unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) i j)))
    (hZ : ∀ i j, ∃ φ : PowerSeries KK, ι ((kOp (blk (Prof.properPaddedInverse PF) (t * p) (t * p) (Prof.span P + 1))
        (unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) (unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries) +
      kOp (blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (Prof.span P + 1)) (unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries)
        (unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries)) i j) =
      ofPowerSeries ℤ KK φ + HahnSeries.single (-1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK
        (PowerSeries.C (if i = 0 ∧ j = Fin.last (Prof.span P) then (1 : KK) else 0)))
    -- the initial head and the agreement of its unit series with the gauge
    {L₀ : Matrix (Fin (Prof.span P + 1)) (Fin (Prof.span P + 1)) LambdaField}
    {C₀ I₀ : Finset (Fin (Prof.span P + 1))}
    (hL₀ : IsPaddedInverse (mulMat (Prof.span P) jtSeries) L₀ C₀ I₀)
    (hagree : ∀ s ≤ Prof.span P, coeff s (unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) =
      coeff s (unitU (Prof.span P) L₀ jtSeries)) :
    ∀ j : Fin n, Prof.properCol P j ∈ C₀ := by
  obtain ⟨CF, IF, CH, IH, hF, hH, h0F, h0H, hlF, hlH, hK⟩ := span_head_boards PF PH hS hm
  obtain ⟨_, ⟨cF, cF', cFa, cFa'⟩, ⟨cH, cH', cHa, cHa'⟩⟩ :=
    chart_head_cuts hchart hF' hD PF PH v hFeq hS ht
  have e : t * p + χ.ω.width + 1 = t * p + (Prof.span P + 1) := by omega
  rw [e] at cF' cFa' cH' cHa'
  exact lem_span_head P ι c hι hw hH hF h0H h0F hlH hlF hK cF cF' cFa cFa' cH cH' cHa cHa'
    hhead (hC CH IH hH) (hI CH IH hH) hU hUi π q lam υ ω γ hP hQ hLr hu hw' hχ hγ hY hZ hL₀ hagree


/-- **`lem:span-head` for the boards of a chart, with the initial head `blk L_H 0 0 (w + 1)`** (one
occurrence, reading `σ`): `hagree` is `unitU_blk_agree`, and the initial head's selection is
`isPaddedInverse_blk` at the window `0`. -/
theorem lem_span_head_chart_init {F : Diagram} {χ : Chart} {p : ℕ} (hchart : IsProperLegalOfPitch χ p)
    (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ} (PF : Profile (r + 1))
    (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) {t : ℕ} (ht : t < span χ.D)
    (hm : Prof.span PH = Prof.span PF)
    {n : ℕ} (P : Profile n) (hspanP : Prof.span P = χ.ω.width) (ι : LambdaField →+* LaurentSeries KK) (c : KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom (Prof.topLetter P) c p)
    (hw : t * p + (Prof.span P + 1) ≤ Prof.span PF + 1)
    (hhead : blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (Prof.span P + 1) = Prof.fullPaddedInverse P)
    (hC : ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (Finset.univ.filter fun j => winEmb (t * p) (Prof.span P) hw j ∈ CH) =
      insert 0 (Finset.univ.image (Prof.properCol P)))
    (hI : ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (Finset.univ.filter fun j => winEmb (t * p) (Prof.span P) hw j ∈ IH) =
      insert (Fin.last (Prof.span P)) (Finset.univ.image (Prof.properRow P)))
    -- regularity of the exterior gauge of the mate at the pole
    (hU : ∀ k ≤ Prof.span P, Regular (ι (coeff k (unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries))))
    (hUi : ∀ k ≤ Prof.span P, Regular (ι (coeff k (unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries)⁻¹)))
    -- the expansion data of the principal block of the mate head
    (π q lam : Fin (Prof.span P + 1) → Fin (Prof.span P + 1) → PowerSeries KK)
    (υ ω : Fin (Prof.span P + 1) → PowerSeries KK) (γ : PowerSeries KK)
    (hP : ∀ i k, ι (mulMat (Prof.span P) (unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries)⁻¹ i k) =
      ofPowerSeries ℤ KK (π i k))
    (hQ : ∀ l j, ι (mulMat (Prof.span P) (unitU (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries)⁻¹ l j) =
      ofPowerSeries ℤ KK (q l j))
    (hLr : ∀ k l, ι (Prof.properPaddedInverse P k l) = ofPowerSeries ℤ KK (lam k l))
    (hu : ∀ k, ι (borderU (mulMat (Prof.span P) jtSeries) (Prof.properPaddedInverse P) 0 k) =
      ofPowerSeries ℤ KK (υ k))
    (hw' : ∀ l, ι (borderW (mulMat (Prof.span P) jtSeries) (Prof.properPaddedInverse P)
      (Fin.last (Prof.span P)) l) = ofPowerSeries ℤ KK (ω l))
    (hχ : ι (borderChi (mulMat (Prof.span P) jtSeries) (Prof.properPaddedInverse P) 0
      (Fin.last (Prof.span P))) = HahnSeries.single (1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK γ)
    (hγ : constantCoeff γ ≠ 0)
    -- the other reading of the mate is regular at the pole; the source sum has residue `e ⊗ e_w`
    (hY : ∀ i j, Regular (ι (kOp (blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (Prof.span P + 1))
      (unitU (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) (unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) i j)))
    (hZ : ∀ i j, ∃ φ : PowerSeries KK, ι ((kOp (blk (Prof.properPaddedInverse PF) (t * p) (t * p) (Prof.span P + 1))
        (unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) (unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries) +
      kOp (blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (Prof.span P + 1)) (unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries)
        (unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries)) i j) =
      ofPowerSeries ℤ KK φ + HahnSeries.single (-1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK
        (PowerSeries.C (if i = 0 ∧ j = Fin.last (Prof.span P) then (1 : KK) else 0)))
    : ∃ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH ∧
      ∀ j : Fin n, ∃ h : Prof.span P + 1 ≤ Prof.span PF + 1,
        winEmb 0 (Prof.span P) (by omega) (Prof.properCol P j) ∈ CH := by
  obtain ⟨CF, IF, CH, IH, hF, hH, h0F, h0H, hlF, hlH, hK⟩ := span_head_boards PF PH hS hm
  obtain ⟨_, ⟨cF, cF', cFa, cFa'⟩, ⟨cH, cH', cHa, cHa'⟩⟩ :=
    chart_head_cuts hchart hF' hD PF PH v hFeq hS ht
  obtain ⟨_, -, ⟨c0, c0', -, -⟩⟩ :=
    chart_head_cuts hchart hF' hD PF PH v hFeq hS (show 0 < span χ.D by omega)
  have e : t * p + χ.ω.width + 1 = t * p + (Prof.span P + 1) := by omega
  have e0 : 0 * p + χ.ω.width + 1 = Prof.span P + 1 := by omega
  rw [e] at cF' cFa' cH' cHa'
  rw [e0] at c0'
  have hw0 : Prof.span P + 1 ≤ Prof.span PF + 1 := by omega
  have hcut0 : IsCut (hm ▸ Prof.properPaddedInverse PH) (0 + (Prof.span P + 1)) := by
    rw [zero_add]; exact c0'
  have hL₀ := isPaddedInverse_blk hH (a := 0) (w := Prof.span P) (by omega)
    (fun k l hk _ => absurd hk (Nat.not_lt_zero _)) hcut0
  have hagree := unitU_blk_agree (H := jtSeries) (hm ▸ Prof.properPaddedInverse PH)
    (w := Prof.span P) hw0 c0'
  refine ⟨CH, IH, hH, fun j => ⟨hw0, ?_⟩⟩
  have hmain := lem_span_head P ι c hι hw hH hF h0H h0F hlH hlF hK cF cF' cFa cFa' cH cH' cHa cHa'
    hhead (hC CH IH hH) (hI CH IH hH) hU hUi π q lam υ ω γ hP hQ hLr hu hw' hχ hγ hY hZ hL₀
    (fun s hs => hagree s hs) j
  simpa using hmain

end SkewRestorationClock.Operators
