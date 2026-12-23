/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/ChartLoss.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.ChartFamilies
import SkewRestorationClock.Operators.UniqueEndMateAll
import SkewRestorationClock.Operators.UniqueEndMateUnit
import SkewRestorationClock.Operators.UniqueEndSpanBoard

/-!
# The single loss for a chart

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`).

`unique_end_loss_chart` (`d > 0`) and `unique_end_loss_chart_unit` (`d = 0`): the single loss for the
plus reading of the mate of a proper legal chart with a ribbon outer, in which the board families of
`unique_end_loss_mate` (the cuts, the stationary source blocks, the inclusions of `lem:include`, the
variations) are derived from the chart (`chart_cut_families`, `chart_source_stat`,
`chart_source_incl`).  The inputs left are `hnosp` (no internal head of the mate spans), `hrow`,
`hsrc0`, `hsrcShape`, `hown`, `huniq`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

theorem unique_end_loss_chart {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ} (PF : Profile (r + 1))
    (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) (hw0 : 0 < χ.ω.width)
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0)
    {CF IF CH IH : Finset (Fin (Prof.span PF + 1))}
    (hF : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF)
    (hH : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH)
    (eF : CF ≃ IF) (eH : CH ≃ IH)
    (heF : ∀ c d : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
      ((eF c : Fin (Prof.span PF + 1)) : ℕ) < ((eF d : Fin (Prof.span PF + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eF c : Fin (Prof.span PF + 1)) : ℕ))
    (heH : ∀ c d : CH, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
      ((eH c : Fin (Prof.span PF + 1)) : ℕ) < ((eH d : Fin (Prof.span PF + 1)) : ℕ))
    (hwH : ∀ c : CH, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eH c : Fin (Prof.span PF + 1)) : ℕ))
    {σ c : ℕ} (hσ : σ + c = χ.ω.width)
    {b : ℕ+} {s a₀ R₀ : Lambda} (hs : LinForm b s a₀ R₀) (hirr : Irreducible s)
    (ι : LambdaField →+* LaurentSeries KK)
    (hι : ∀ q : Lambda, ι (algebraMap Lambda LambdaField q) = expandHom b (expPoint a₀ R₀) q)
    (hCS : ColorSpan s σ)
    (hsrcShape : ∀ {qf qf' : ℕ} {x x' : ℕ → ℕ}, Enum (startsColor eF s) qf x →
      Enum (startsColor (turnPair eF) s) qf' x' → x 0 = 0 → x' 0 = 0 →
      ∃ m₀ : ℕ, m₀ + 1 ≤ qf ∧ x (m₀ + 1) = c ∧
        (∀ j, 1 ≤ j → j ≤ m₀ → x' j + x (m₀ + 1 - j) = c) ∧
        (∀ j, m₀ < j → j ≤ qf' → c < x' j) ∧
        ((startsColor eF s).filter fun t => t < χ.ω.width + 1).card = m₀ + 1 ∧
        ((startsColor (turnPair eF) s).filter fun t => t < χ.ω.width + 1).card = m₀)
    (hown : c ∈ startsColor eH s) (huniq : c ∉ startsColor (turnPair eH) s)
    (hσb : σ = (b : ℕ)) (hbw : (b : ℕ) ≤ χ.ω.width) (hbm : p + (b : ℕ) ≤ Prof.span PF)
    (hrow : ∀ t, (∃ j, 1 ≤ j ∧ j < span χ.D ∧ t = j * p) → ∀ y : Fin (χ.ω.width + 1),
      (b : ℕ) < (y : ℕ) →
      blk (hm ▸ Prof.properPaddedInverse PH) t t (χ.ω.width + 1) 0 y = 0 ∧
        blk (antiT (hm ▸ Prof.properPaddedInverse PH)) t t (χ.ω.width + 1) 0 y = 0 ∧
        blk (Prof.properPaddedInverse PF) t t (χ.ω.width + 1) 0 y = 0 ∧
        blk (antiT (Prof.properPaddedInverse PF)) t t (χ.ω.width + 1) 0 y = 0)
    (hsrc0 : ∀ j, 1 ≤ j → j < span χ.D →
      startInd (startsColor eF s) p j 0 + startInd (startsColor (turnPair eF) s) p j 0 = 1) :
    ∀ i < span χ.D, ∀ l ∈ Finset.range (χ.ω.width + 1), ¬ (i = span χ.D - 1 ∧ l = c) →
      startInd (startsColor eH s) p (i + 1) l = startInd (startsColor eH s) p i l := by
  classical
  obtain ⟨hmM, hp1, hM, h0Fset, hχc⟩ := chart_loss_data hχ hF' PF PH v hFeq hS hm
  obtain ⟨CF0, IF0, CH0, IH0, hF0, hH0, h0F0, h0H0, hlF0, hlH0, -⟩ := span_head_boards PF PH hS hm
  obtain ⟨rfl, rfl⟩ := padded_sel_unique hF hF0
  obtain ⟨rfl, rfl⟩ := padded_sel_unique hH hH0
  obtain ⟨hm', cutsF, cutsG, cutsH, cutsK⟩ := chart_cut_families hχ hF' hD PF PH v hFeq hS
  have hstat := chart_source_stat hχ hF' hD PF PH v hFeq hS hm hw0 hnosp
  have hincl := chart_source_incl hχ hF' PF v hFeq _ _ hF
  have hvar : ∀ k, 1 ≤ k → k ≤ Prof.span PF →
      ∃ D : DerL, IsVariation D (Prof.span PF) jtSeries ((X : LambdaField⟦X⟧) ^ k) :=
    exists_variation (Prof.span PF)
  have hz : ∀ (L : Matrix (Fin (Prof.span PF + 1)) (Fin (Prof.span PF + 1)) LambdaField),
      (∀ t, (∃ j, j ≤ span χ.D ∧ t = j * p) → IsCut L t ∧ IsCut L (t + (χ.ω.width + 1))) →
      IsCut L (χ.ω.width + 1) := fun L h => by simpa using (h 0 ⟨0, by omega, by simp⟩).2
  exact unique_end_loss_mate hF hH h0F0 h0H0 hlF0 hlH0 hχc eF eH heF hwF heH hwH hσ hmM hM
    (hz _ cutsF) (hz _ cutsG) (hz _ cutsH) (hz _ cutsK)
    ((cutsH (span χ.D * p) ⟨span χ.D, le_rfl, rfl⟩).1) hs hirr ι hι hCS hsrcShape hown huniq hσb hbw
    hp1 hbm hvar cutsH cutsK cutsF cutsG hstat hincl hrow hsrc0

theorem unique_end_loss_chart_unit {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p)
    (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ} (PF : Profile (r + 1))
    (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) (hw0 : 0 < χ.ω.width)
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0)
    {CF IF CH IH : Finset (Fin (Prof.span PF + 1))}
    (hF : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF)
    (hH : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH)
    (eF : CF ≃ IF) (eH : CH ≃ IH)
    (heF : ∀ c d : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
      ((eF c : Fin (Prof.span PF + 1)) : ℕ) < ((eF d : Fin (Prof.span PF + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eF c : Fin (Prof.span PF + 1)) : ℕ))
    (heH : ∀ c d : CH, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
      ((eH c : Fin (Prof.span PF + 1)) : ℕ) < ((eH d : Fin (Prof.span PF + 1)) : ℕ))
    (hwH : ∀ c : CH, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eH c : Fin (Prof.span PF + 1)) : ℕ))
    (hsrcShape : ∀ {qf qf' : ℕ} {x x' : ℕ → ℕ}, Enum (startsColor eF 1) qf x →
      Enum (startsColor (turnPair eF) 1) qf' x' → x 0 = 0 → x' 0 = 0 →
      ∃ m₀ : ℕ, m₀ + 1 ≤ qf ∧ x (m₀ + 1) = χ.ω.width ∧
        (∀ j, 1 ≤ j → j ≤ m₀ → x' j + x (m₀ + 1 - j) = χ.ω.width) ∧
        (∀ j, m₀ < j → j ≤ qf' → χ.ω.width < x' j) ∧
        ((startsColor eF 1).filter fun t => t < χ.ω.width + 1).card = m₀ + 1 ∧
        ((startsColor (turnPair eF) 1).filter fun t => t < χ.ω.width + 1).card = m₀)
    (hown : χ.ω.width ∈ startsColor eH 1) (huniq : χ.ω.width ∉ startsColor (turnPair eH) 1)
    (hpm : p ≤ Prof.span PF)
    (hrow : ∀ t, (∃ j, 1 ≤ j ∧ j < span χ.D ∧ t = j * p) → ∀ y : Fin (χ.ω.width + 1),
      0 < (y : ℕ) →
      blk (hm ▸ Prof.properPaddedInverse PH) t t (χ.ω.width + 1) 0 y = 0 ∧
        blk (antiT (hm ▸ Prof.properPaddedInverse PH)) t t (χ.ω.width + 1) 0 y = 0 ∧
        blk (Prof.properPaddedInverse PF) t t (χ.ω.width + 1) 0 y = 0 ∧
        blk (antiT (Prof.properPaddedInverse PF)) t t (χ.ω.width + 1) 0 y = 0)
    (hsrc0 : ∀ j, 1 ≤ j → j < span χ.D →
      startInd (startsColor eF 1) p j 0 + startInd (startsColor (turnPair eF) 1) p j 0 = 1) :
    ∀ i < span χ.D, ∀ l ∈ Finset.range (χ.ω.width + 1),
      ¬ (i = span χ.D - 1 ∧ l = χ.ω.width) →
      startInd (startsColor eH 1) p (i + 1) l = startInd (startsColor eH 1) p i l := by
  classical
  obtain ⟨hmM, hp1, hM, h0Fset, hχc⟩ := chart_loss_data hχ hF' PF PH v hFeq hS hm
  obtain ⟨CF0, IF0, CH0, IH0, hF0, hH0, h0F0, h0H0, hlF0, hlH0, -⟩ := span_head_boards PF PH hS hm
  obtain ⟨rfl, rfl⟩ := padded_sel_unique hF hF0
  obtain ⟨rfl, rfl⟩ := padded_sel_unique hH hH0
  obtain ⟨hm', cutsF, cutsG, cutsH, cutsK⟩ := chart_cut_families hχ hF' hD PF PH v hFeq hS
  have hstat := chart_source_stat hχ hF' hD PF PH v hFeq hS hm hw0 hnosp
  have hincl := chart_source_incl hχ hF' PF v hFeq _ _ hF
  have hvar : ∀ k, 1 ≤ k → k ≤ Prof.span PF →
      ∃ D : DerL, IsVariation D (Prof.span PF) jtSeries ((X : LambdaField⟦X⟧) ^ k) :=
    exists_variation (Prof.span PF)
  have hz : ∀ (L : Matrix (Fin (Prof.span PF + 1)) (Fin (Prof.span PF + 1)) LambdaField),
      (∀ t, (∃ j, j ≤ span χ.D ∧ t = j * p) → IsCut L t ∧ IsCut L (t + (χ.ω.width + 1))) →
      IsCut L (χ.ω.width + 1) := fun L h => by simpa using (h 0 ⟨0, by omega, by simp⟩).2
  exact unique_end_loss_mate_unit hF hH h0F0 h0H0 hlF0 hlH0 hχc eF eH heF hwF heH hwH hmM hM
    (hz _ cutsF) (hz _ cutsG) (hz _ cutsH) (hz _ cutsK)
    ((cutsH (span χ.D * p) ⟨span χ.D, le_rfl, rfl⟩).1) hsrcShape hown huniq hp1 hpm hvar cutsH
    cutsK cutsF cutsG hstat hincl hrow hsrc0

theorem unique_end_loss_chart_span {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ} (PF : Profile (r + 1))
    (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) (hw0 : 0 < χ.ω.width)
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0)
    {CF IF CH IH : Finset (Fin (Prof.span PF + 1))}
    (hF : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF)
    (hH : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH)
    (eF : CF ≃ IF) (eH : CH ≃ IH)
    (heF : ∀ c d : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
      ((eF c : Fin (Prof.span PF + 1)) : ℕ) < ((eF d : Fin (Prof.span PF + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eF c : Fin (Prof.span PF + 1)) : ℕ))
    (heH : ∀ c d : CH, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
      ((eH c : Fin (Prof.span PF + 1)) : ℕ) < ((eH d : Fin (Prof.span PF + 1)) : ℕ))
    (hwH : ∀ c : CH, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eH c : Fin (Prof.span PF + 1)) : ℕ))
    {σ c : ℕ} (hσ : σ + c = χ.ω.width)
    {b : ℕ+} {s a₀ R₀ : Lambda} (hs : LinForm b s a₀ R₀) (hirr : Irreducible s)
    (ι : LambdaField →+* LaurentSeries KK)
    (hι : ∀ q : Lambda, ι (algebraMap Lambda LambdaField q) = expandHom b (expPoint a₀ R₀) q)
    (hCS : ColorSpan s σ)
    (hsrcShape : ∀ {qf qf' : ℕ} {x x' : ℕ → ℕ}, Enum (startsColor eF s) qf x →
      Enum (startsColor (turnPair eF) s) qf' x' → x 0 = 0 → x' 0 = 0 →
      ∃ m₀ : ℕ, m₀ + 1 ≤ qf ∧ x (m₀ + 1) = c ∧
        (∀ j, 1 ≤ j → j ≤ m₀ → x' j + x (m₀ + 1 - j) = c) ∧
        (∀ j, m₀ < j → j ≤ qf' → c < x' j) ∧
        ((startsColor eF s).filter fun t => t < χ.ω.width + 1).card = m₀ + 1 ∧
        ((startsColor (turnPair eF) s).filter fun t => t < χ.ω.width + 1).card = m₀)
    (hown : c ∈ startsColor eH s) (huniq : c ∉ startsColor (turnPair eH) s)
    (hσb : σ = (b : ℕ)) (hbw : (b : ℕ) ≤ χ.ω.width) (hbm : p + (b : ℕ) ≤ Prof.span PF)
    (hrowS : ∀ t, (∃ j, 1 ≤ j ∧ j < span χ.D ∧ t = j * p) → ∀ y : Fin (χ.ω.width + 1),
      (b : ℕ) < (y : ℕ) →
      blk (Prof.properPaddedInverse PF) t t (χ.ω.width + 1) 0 y = 0 ∧
        blk (antiT (Prof.properPaddedInverse PF)) t t (χ.ω.width + 1) 0 y = 0)
    (hsrc0 : ∀ j, 1 ≤ j → j < span χ.D →
      startInd (startsColor eF s) p j 0 + startInd (startsColor (turnPair eF) s) p j 0 = 1) :
    ∀ i < span χ.D, ∀ l ∈ Finset.range (χ.ω.width + 1), ¬ (i = span χ.D - 1 ∧ l = c) →
      startInd (startsColor eH s) p (i + 1) l = startInd (startsColor eH s) p i l := by
  classical
  obtain ⟨hmM, hp1, hM, h0Fset, hχc⟩ := chart_loss_data hχ hF' PF PH v hFeq hS hm
  obtain ⟨CF0, IF0, CH0, IH0, hF0, hH0, h0F0, h0H0, hlF0, hlH0, -⟩ := span_head_boards PF PH hS hm
  obtain ⟨rfl, rfl⟩ := padded_sel_unique hF hF0
  obtain ⟨rfl, rfl⟩ := padded_sel_unique hH hH0
  obtain ⟨hm', cutsF, cutsG, cutsH, cutsK⟩ := chart_cut_families hχ hF' hD PF PH v hFeq hS
  have hstat := chart_source_stat hχ hF' hD PF PH v hFeq hS hm hw0 hnosp
  have hincl := chart_source_incl hχ hF' PF v hFeq _ _ hF
  have hvar : ∀ k, 1 ≤ k → k ≤ Prof.span PF →
      ∃ D : DerL, IsVariation D (Prof.span PF) jtSeries ((X : LambdaField⟦X⟧) ^ k) :=
    exists_variation (Prof.span PF)
  have hz : ∀ (L : Matrix (Fin (Prof.span PF + 1)) (Fin (Prof.span PF + 1)) LambdaField),
      (∀ t, (∃ j, j ≤ span χ.D ∧ t = j * p) → IsCut L t ∧ IsCut L (t + (χ.ω.width + 1))) →
      IsCut L (χ.ω.width + 1) := fun L h => by simpa using (h 0 ⟨0, by omega, by simp⟩).2
  have hrow : ∀ t, (∃ j, 1 ≤ j ∧ j < span χ.D ∧ t = j * p) → ∀ y : Fin (χ.ω.width + 1),
      (b : ℕ) < (y : ℕ) →
      blk (hm ▸ Prof.properPaddedInverse PH) t t (χ.ω.width + 1) 0 y = 0 ∧
        blk (antiT (hm ▸ Prof.properPaddedInverse PH)) t t (χ.ω.width + 1) 0 y = 0 ∧
        blk (Prof.properPaddedInverse PF) t t (χ.ω.width + 1) 0 y = 0 ∧
        blk (antiT (Prof.properPaddedInverse PF)) t t (χ.ω.width + 1) 0 y = 0 := by
    intro t ht y hy
    obtain ⟨j, h1, h2, rfl⟩ := ht
    have hj : ∃ j', j' ≤ span χ.D ∧ j * p = j' * p := ⟨j, h2.le, rfl⟩
    have hwj : j * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by
      have := Nat.mul_le_mul_right p h2.le
      omega
    have hpos : 1 ≤ j * p := Nat.mul_pos (by omega) (by omega)
    have mr := mate_row0_vanish (d := (b : ℕ)) heH hwH hH h0H0 hlH0 heF hwF hF h0F0 hlF0 hχc hwj hpos
      (cutsH _ hj).1 (cutsH _ hj).2 (cutsK _ hj).1 (cutsK _ hj).2 (cutsF _ hj).1 (cutsF _ hj).2
      (cutsG _ hj).1 (cutsG _ hj).2 (hz _ cutsH) (hz _ cutsK) (hz _ cutsF) (hz _ cutsG) hvar
      (fun y hy => (hrowS _ ⟨j, h1, h2, rfl⟩ y hy).1)
      (fun y hy => (hrowS _ ⟨j, h1, h2, rfl⟩ y hy).2)
    exact ⟨mr.1 y hy, mr.2 y hy, (hrowS _ ⟨j, h1, h2, rfl⟩ y hy).1,
      (hrowS _ ⟨j, h1, h2, rfl⟩ y hy).2⟩
  exact unique_end_loss_mate hF hH h0F0 h0H0 hlF0 hlH0 hχc eF eH heF hwF heH hwH hσ hmM hM
    (hz _ cutsF) (hz _ cutsG) (hz _ cutsH) (hz _ cutsK)
    ((cutsH (span χ.D * p) ⟨span χ.D, le_rfl, rfl⟩).1) hs hirr ι hι hCS hsrcShape hown huniq hσb hbw
    hp1 hbm hvar cutsH cutsK cutsF cutsG hstat hincl hrow hsrc0

theorem unique_end_loss_chart_unit_span {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p)
    (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ} (PF : Profile (r + 1))
    (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) (hw0 : 0 < χ.ω.width)
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0)
    {CF IF CH IH : Finset (Fin (Prof.span PF + 1))}
    (hF : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF)
    (hH : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH)
    (eF : CF ≃ IF) (eH : CH ≃ IH)
    (heF : ∀ c d : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
      ((eF c : Fin (Prof.span PF + 1)) : ℕ) < ((eF d : Fin (Prof.span PF + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eF c : Fin (Prof.span PF + 1)) : ℕ))
    (heH : ∀ c d : CH, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
      ((eH c : Fin (Prof.span PF + 1)) : ℕ) < ((eH d : Fin (Prof.span PF + 1)) : ℕ))
    (hwH : ∀ c : CH, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eH c : Fin (Prof.span PF + 1)) : ℕ))
    (hsrcShape : ∀ {qf qf' : ℕ} {x x' : ℕ → ℕ}, Enum (startsColor eF 1) qf x →
      Enum (startsColor (turnPair eF) 1) qf' x' → x 0 = 0 → x' 0 = 0 →
      ∃ m₀ : ℕ, m₀ + 1 ≤ qf ∧ x (m₀ + 1) = χ.ω.width ∧
        (∀ j, 1 ≤ j → j ≤ m₀ → x' j + x (m₀ + 1 - j) = χ.ω.width) ∧
        (∀ j, m₀ < j → j ≤ qf' → χ.ω.width < x' j) ∧
        ((startsColor eF 1).filter fun t => t < χ.ω.width + 1).card = m₀ + 1 ∧
        ((startsColor (turnPair eF) 1).filter fun t => t < χ.ω.width + 1).card = m₀)
    (hown : χ.ω.width ∈ startsColor eH 1) (huniq : χ.ω.width ∉ startsColor (turnPair eH) 1)
    (hpm : p ≤ Prof.span PF)
    (hrowS : ∀ t, (∃ j, 1 ≤ j ∧ j < span χ.D ∧ t = j * p) → ∀ y : Fin (χ.ω.width + 1),
      0 < (y : ℕ) →
      blk (Prof.properPaddedInverse PF) t t (χ.ω.width + 1) 0 y = 0 ∧
        blk (antiT (Prof.properPaddedInverse PF)) t t (χ.ω.width + 1) 0 y = 0)
    (hsrc0 : ∀ j, 1 ≤ j → j < span χ.D →
      startInd (startsColor eF 1) p j 0 + startInd (startsColor (turnPair eF) 1) p j 0 = 1) :
    ∀ i < span χ.D, ∀ l ∈ Finset.range (χ.ω.width + 1),
      ¬ (i = span χ.D - 1 ∧ l = χ.ω.width) →
      startInd (startsColor eH 1) p (i + 1) l = startInd (startsColor eH 1) p i l := by
  classical
  obtain ⟨hmM, hp1, hM, h0Fset, hχc⟩ := chart_loss_data hχ hF' PF PH v hFeq hS hm
  obtain ⟨CF0, IF0, CH0, IH0, hF0, hH0, h0F0, h0H0, hlF0, hlH0, -⟩ := span_head_boards PF PH hS hm
  obtain ⟨rfl, rfl⟩ := padded_sel_unique hF hF0
  obtain ⟨rfl, rfl⟩ := padded_sel_unique hH hH0
  obtain ⟨hm', cutsF, cutsG, cutsH, cutsK⟩ := chart_cut_families hχ hF' hD PF PH v hFeq hS
  have hstat := chart_source_stat hχ hF' hD PF PH v hFeq hS hm hw0 hnosp
  have hincl := chart_source_incl hχ hF' PF v hFeq _ _ hF
  have hvar : ∀ k, 1 ≤ k → k ≤ Prof.span PF →
      ∃ D : DerL, IsVariation D (Prof.span PF) jtSeries ((X : LambdaField⟦X⟧) ^ k) :=
    exists_variation (Prof.span PF)
  have hz : ∀ (L : Matrix (Fin (Prof.span PF + 1)) (Fin (Prof.span PF + 1)) LambdaField),
      (∀ t, (∃ j, j ≤ span χ.D ∧ t = j * p) → IsCut L t ∧ IsCut L (t + (χ.ω.width + 1))) →
      IsCut L (χ.ω.width + 1) := fun L h => by simpa using (h 0 ⟨0, by omega, by simp⟩).2
  have hrow : ∀ t, (∃ j, 1 ≤ j ∧ j < span χ.D ∧ t = j * p) → ∀ y : Fin (χ.ω.width + 1),
      0 < (y : ℕ) →
      blk (hm ▸ Prof.properPaddedInverse PH) t t (χ.ω.width + 1) 0 y = 0 ∧
        blk (antiT (hm ▸ Prof.properPaddedInverse PH)) t t (χ.ω.width + 1) 0 y = 0 ∧
        blk (Prof.properPaddedInverse PF) t t (χ.ω.width + 1) 0 y = 0 ∧
        blk (antiT (Prof.properPaddedInverse PF)) t t (χ.ω.width + 1) 0 y = 0 := by
    intro t ht y hy
    obtain ⟨j, h1, h2, rfl⟩ := ht
    have hj : ∃ j', j' ≤ span χ.D ∧ j * p = j' * p := ⟨j, h2.le, rfl⟩
    have hwj : j * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by
      have := Nat.mul_le_mul_right p h2.le
      omega
    have hpos : 1 ≤ j * p := Nat.mul_pos (by omega) (by omega)
    have mr := mate_row0_vanish (d := 0) heH hwH hH h0H0 hlH0 heF hwF hF h0F0 hlF0 hχc hwj hpos
      (cutsH _ hj).1 (cutsH _ hj).2 (cutsK _ hj).1 (cutsK _ hj).2 (cutsF _ hj).1 (cutsF _ hj).2
      (cutsG _ hj).1 (cutsG _ hj).2 (hz _ cutsH) (hz _ cutsK) (hz _ cutsF) (hz _ cutsG) hvar
      (fun y hy => (hrowS _ ⟨j, h1, h2, rfl⟩ y hy).1)
      (fun y hy => (hrowS _ ⟨j, h1, h2, rfl⟩ y hy).2)
    exact ⟨mr.1 y hy, mr.2 y hy, (hrowS _ ⟨j, h1, h2, rfl⟩ y hy).1,
      (hrowS _ ⟨j, h1, h2, rfl⟩ y hy).2⟩
  exact unique_end_loss_mate_unit hF hH h0F0 h0H0 hlF0 hlH0 hχc eF eH heF hwF heH hwH hmM hM
    (hz _ cutsF) (hz _ cutsG) (hz _ cutsH) (hz _ cutsK)
    ((cutsH (span χ.D * p) ⟨span χ.D, le_rfl, rfl⟩).1) hsrcShape hown huniq hp1 hpm hvar cutsH
    cutsK cutsF cutsG hstat hincl hrow hsrc0

end SkewRestorationClock.Operators
