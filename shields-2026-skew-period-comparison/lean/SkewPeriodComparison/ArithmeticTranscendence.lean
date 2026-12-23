/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
import SkewPeriodComparison.ProbeResidueReduction
import SkewCornerDescent.Matrix.NormalResidue
import SkewCornerDescent.Matrix.ComponentRegularity

/-!
# Arithmetic transcendence at a connected prime

Formalizes `lem:arithmetic-transcendence` of `shields-2026-skew-period-comparison.tex`.
The residue is the actual affine chart of the connected prime. The two
actual domino comparisons rule out rational values, and a rational point
on the prime rules out algebraic values that are not rational.
-/

namespace SkewPeriodComparison.ArithmeticTranscendence

open MvPolynomial SkewGluing SkewMarkedFactor SkewRibbonPeriod
open SkewCornerDescent.Matrix ProbeResidueReduction

/-- The arithmetic obstruction depends on the actual cap spans, not on a
second mark or an intermediate period. The residue need only have the
kernel of the given connected prime. -/
theorem domino_residue_transcendental {K : Type*} [Field K] [CharZero K]
    {ω : MarkedInner} (hω : ω.IsLegal) {Y : Diagram} (hY : IsConnectedSkew Y)
    (hLow : max (polynomialSpan (normalizerRow ω)) (polynomialSpan (normalizerColumn ω)) < span Y)
    (hHigh : span Y < span ω.E) (ev : Lambda →ₐ[ℚ] K)
    (hker : ∀ F : Lambda, ev F = 0 ↔ cellSchur Y ∣ F) :
    Transcendental ℚ (ev (compositionMap ω (X 2)) / ev (cellSchur ω.E) ^ 2) := by
  have hf : ev (cellSchur ω.E) ≠ 0 := by
    intro hz
    have hdvd := (hker _).mp hz
    rw [cellSchur_eq_corner hY, cellSchur_eq_corner hω.1.1] at hdvd
    apply SkewCornerDescent.Matrix.not_dvd_distinct_component hY hω.1.1 _ hdvd
    intro heq
    have hspan := congrArg polynomialSpan heq
    rw [CornerGluing.polynomialSpan_cellSchur hY,
      CornerGluing.polynomialSpan_cellSchur hω.1.1] at hspan
    exact hHigh.ne hspan
  have hA := (le_max_left _ _).trans_lt hLow
  have hB := (le_max_right _ _).trans_lt hLow
  intro h
  have hF : ev (cellSchur ω.E ^ 2) ≠ 0 := by
    rw [map_pow]
    exact pow_ne_zero 2 hf
  have hAlg : IsAlgebraic ℚ (ev (compositionMap ω (X 2)) / ev (cellSchur ω.E ^ 2)) := by
    rwa [map_pow]
  have hr := connected_residue_algebraic_constant hY ev hker hF hAlg
  rw [map_pow] at hr
  exact domino_residue_nonrational hω hY hA hB hHigh ev hker hr

/-- `lem:arithmetic-transcendence` in the actual affine normal chart of any
connected prime in the stated open span interval. -/
theorem arithmetic_transcendence {ω : MarkedInner} (hω : ω.IsLegal)
    {Y : Diagram} (hY : IsConnectedSkew Y) (c : SelectedCoordinate Y hY)
    (hLow : max (polynomialSpan (normalizerRow ω)) (polynomialSpan (normalizerColumn ω)) < span Y)
    (hHigh : span Y < span ω.E) :
    Transcendental ℚ (c.residueMap (compositionMap ω (X 2)) / c.residueMap (cellSchur ω.E) ^ 2) := by
  apply domino_residue_transcendental hω hY hLow hHigh c.residueMap.toRatAlgHom
  intro F
  change c.residueMap F = 0 ↔ cellSchur Y ∣ F
  rw [cellSchur_eq_corner hY, c.residueMap_eq_zero_iff]

/-- A connected prime supplies its normal chart; no residue-coordinate witness
is needed as an input. -/
theorem exists_arithmetic_transcendence_chart {ω : MarkedInner} (hω : ω.IsLegal)
    {Y : Diagram} (hY : IsConnectedSkew Y)
    (hLow : max (polynomialSpan (normalizerRow ω)) (polynomialSpan (normalizerColumn ω)) < span Y)
    (hHigh : span Y < span ω.E) :
    ∃ c : SelectedCoordinate Y hY,
      Transcendental ℚ (c.residueMap (compositionMap ω (X 2)) / c.residueMap (cellSchur ω.E) ^ 2) := by
  obtain ⟨c⟩ := exists_selectedCoordinate hY
  exact ⟨c, arithmetic_transcendence hω hY c hLow hHigh⟩

/-- In particular the argument includes a connected prime exactly one index
above the mark width whenever it is strictly below the inner span. -/
theorem arithmetic_transcendence_width_succ {ω : MarkedInner} (hω : ω.IsLegal)
    {Y : Diagram} (hY : IsConnectedSkew Y) (c : SelectedCoordinate Y hY)
    (hYw : span Y = ω.width + 1) (hHigh : span Y < span ω.E) :
    Transcendental ℚ (c.residueMap (compositionMap ω (X 2)) / c.residueMap (cellSchur ω.E) ^ 2) := by
  obtain ⟨hA, hB⟩ := (toCornerMark_isLegal hω).normal_mark_spans
  rw [← normalizerRow_eq hω, toCornerMark_width] at hA
  rw [← normalizerColumn_eq hω, toCornerMark_width] at hB
  apply arithmetic_transcendence hω hY c _ hHigh
  apply max_lt
  · omega
  · omega

end SkewPeriodComparison.ArithmeticTranscendence
