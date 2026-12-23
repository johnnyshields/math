-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/ClippedWaveWiring.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/ClippedWaveWiring.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/ClippedWaveWiring.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.ClippedWaveLanding
import SkewRibbonRecognition.Comparison.LandingEmptyShape
import SkewRibbonRecognition.Comparison.LandingFirstRespOrdinary
import SkewRibbonRecognition.Comparison.LandingEmptyCutoff
import SkewRibbonRecognition.Comparison.LandingStageC5Half
import SkewRibbonRecognition.Comparison.LandingStageC4Final
import SkewRibbonRecognition.Comparison.LandingStageC6Assembly
import SkewRibbonRecognition.Comparison.LandingStageC7Cutoff
import SkewRibbonRecognition.Comparison.LandingStageCWeights
import SkewRibbonRecognition.Comparison.LandingWave2Cutoff

/-!
# The cutoff equations and gradient equations without the denominator wave current

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `app:first-responses`, `ph:gradient`,
equation `ph:ordinary-gradient`.

`WaveTransportsRot` is `WaveTransports` without the effective currents of the denominator wave
charts: the half-turn partners and ring transports only.  `WaveTransportsRot.toWaveTransports` and
`WaveTransportsRot.toEmpty` supply the currents from `denWaveCurrent_of_baseline` and
`denWaveCurrent_of_empty` at the landing and at its half-turn, so the downstream theorems restated
here (suffix `_rot`) carry no `DenWaveCurrent` hypothesis.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints

variable {L : LandingData} {s t : ℕ}

/-- The half-turn partners and ring transports under which every cutoff equation of both kinds is
available, the effective current of each denominator wave chart being derived. -/
structure WaveTransportsRot (L : LandingData) (s t r v : ℕ) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ)
    (Q β : ℕ) : Prop where
  num : ∀ (p : OutsideP L.μ.E L.μ.width) (a : ℕ), 1 ≤ a → a ≤ L.M →
    ∃ p' : OutsideP L.rotate.μ.E L.rotate.μ.width,
      Nonempty (WaveRotTransport L s t r B₀ C₀ β p p' a)
  den : ∀ (g : OutsideG L.μ.E L.μ.width) (a : ℕ), 1 ≤ a → a ≤ L.M →
    ∃ g' : OutsideG L.rotate.μ.E L.rotate.μ.width,
      Nonempty (WaveRotTransportG L s t r B₀ C₀ β g g' a)

/-- The currents of the denominator wave charts are derived from the baseline data. -/
theorem WaveTransportsRot.toWaveTransports {r v : ℕ} {k' : ℕ} {B₀ C₀ : Fin k' → ℕ}
    {Q β τ : ℕ} (T : WaveTransportsRot L s t r v B₀ C₀ Q β)
    (D : RotSameData L s t r v B₀ C₀ Q β τ) : WaveTransports L s t r v B₀ C₀ Q β where
  num := T.num
  den g a ha haM := by
    obtain ⟨g', hW⟩ := T.den g a ha haM
    have hMr : L.rotate.M = L.M := span_rotate
    have haM' : a ≤ L.rotate.M := by rw [hMr]; exact haM
    exact ⟨g', hW, denWaveCurrent_of_baseline L D.H g a haM,
      denWaveCurrent_of_baseline L.rotate D.Hrot g' a haM'⟩

/-- The same, at an empty finer, where the sign of `δ` is not used. -/
theorem WaveTransportsRot.toEmpty {r v : ℕ} {k' : ℕ} {B₀ C₀ : Fin k' → ℕ}
    {Q β τ : ℕ} (T : WaveTransportsRot L s t r v B₀ C₀ Q β)
    (D : EmptyRotSameData L s t r v B₀ C₀ Q β τ) : WaveTransports L s t r v B₀ C₀ Q β where
  num := T.num
  den g a ha haM := by
    obtain ⟨g', hW⟩ := T.den g a ha haM
    have hMr : L.rotate.M = L.M := span_rotate
    have haM' : a ≤ L.rotate.M := by rw [hMr]; exact haM
    exact ⟨g', hW, denWaveCurrent_of_empty L D.H g a haM,
      denWaveCurrent_of_empty L.rotate D.Hrot g' a haM'⟩

open SkewGluing Endpoints in
/-- `empty_landingGradientEq_of_baselineJ` with the denominator wave currents derived. -/
theorem empty_landingGradientEq_of_baselineJ_rot {s t r v : ℕ} (hw : 0 ≤ L.μ.width)
    (σ : Fin (landingRows L).card)
    (d : WholeData L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) L.M)
    (B₀ C₀ : Fin (landingRows L).card → ℕ)
    (hB : ∀ b, (B₀ b : ℤ) = listOf (landingRows L) (landingRows L).card b)
    (hC : ∀ c, (C₀ c : ℤ) = listOf (landingColsOrd L t) (landingRows L).card c)
    (hr : r = L.μ.period.toNat) {Q β τ : ℕ} (D : EmptyRotSameData L s t r v B₀ C₀ Q β τ)
    (hτ : τ ≤ 1) (T : WaveTransportsRot L s t r v B₀ C₀ Q β)
    (hH : ∑ n ∈ Finset.Icc 2 L.M, cutoffWeight L s 2 n *
        PowerSeries.coeff (n - 1) (clockSeries L s)⁻¹ ≠ 0)
    (hJ : jacobiForm (landingArray L s)
      (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M 2 ≠ 0) :
    LandingGradientEq L s t σ :=
  empty_landingGradientEq_of_baselineJ hw σ d B₀ C₀ hB hC hr D hτ (T.toEmpty D) hH hJ

open SkewGluing Endpoints in
/-- `empty_landingGradientEq_of_firstSplice` with the denominator wave currents derived. -/
theorem empty_landingGradientEq_of_firstSplice_rot {s t r v : ℕ} (hw : 0 ≤ L.μ.width)
    (σ : Fin (landingRows L).card)
    (d : WholeData L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) L.M)
    (B₀ C₀ : Fin (landingRows L).card → ℕ)
    (hB : ∀ b, (B₀ b : ℤ) = listOf (landingRows L) (landingRows L).card b)
    (hC : ∀ c, (C₀ c : ℤ) = listOf (landingColsOrd L t) (landingRows L).card c)
    (hr : r = L.μ.period.toNat) {Q β τ : ℕ} (D : EmptyRotSameData L s t r v B₀ C₀ Q β τ)
    (hτ : τ ≤ 1) (T : WaveTransportsRot L s t r v B₀ C₀ Q β)
    (μ : ℕ) (hμ : LandingFirstSplice L μ) :
    LandingGradientEq L s t σ :=
  empty_landingGradientEq_of_firstSplice hw σ d B₀ C₀ hB hC hr D hτ (T.toEmpty D) μ hμ

open SkewGluing Endpoints in
/-- `ordinaryShape_of_landing_signfree` with the denominator wave currents derived. -/
theorem ordinaryShape_of_landing_signfree_rot {s t r v Q β τ : ℕ}
    (D : EmptyRotSameData L s t r v (natRows L) (natCols L t) Q β τ) (hτ : τ ≤ 1)
    (T : WaveTransportsRot L s t r v (natRows L) (natCols L t) Q β)
    (μ : ℕ) (hsplice : LandingFirstSplice L μ) (hcur : LandingWaveCurrents L s t μ)
    (σ : Fin (landingRows L).card) : OrdinaryShape L s t σ :=
  ordinaryShape_of_landing_signfree D hτ (T.toEmpty D) μ hsplice hcur σ

open SkewGluing Endpoints in
/-- `emptyShape_of_landing` with the denominator wave currents derived. -/
theorem emptyShape_of_landing_rot {r v Q β τ : ℕ}
    (D : EmptyRotSameData L 0 0 r v (natRows L) (natCols L 0) Q β τ) (hτ : τ ≤ 1)
    (T : WaveTransportsRot L 0 0 r v (natRows L) (natCols L 0) Q β)
    (μ : ℕ) (hsplice : LandingFirstSplice L μ) (hcur : LandingWaveCurrents L 0 0 μ)
    (σ : Fin (landingRows L).card) : OrdinaryShape L 0 0 σ :=
  emptyShape_of_landing D hτ (T.toEmpty D) μ hsplice hcur σ

open SkewGluing Endpoints in
/-- `ordinaryShape_of_landing` with the denominator wave currents derived. -/
theorem ordinaryShape_of_landing_rot {r v Q β τ : ℕ}
    (D : RotSameData L s t r v (natRows L) (natCols L t) Q β τ) (hτ : τ ≤ 1)
    (T : WaveTransportsRot L s t r v (natRows L) (natCols L t) Q β)
    (μ : ℕ) (hsplice : LandingFirstSplice L μ) (hcur : LandingWaveCurrents L s t μ)
    (σ : Fin (landingRows L).card) : OrdinaryShape L s t σ :=
  ordinaryShape_of_landing D hτ (T.toWaveTransports D) μ hsplice hcur σ

open PowerSeries SkewGluing Endpoints in
/-- `empty_cutoffEquations_of_baselineJ` with the denominator wave currents derived. -/
theorem empty_cutoffEquations_of_baselineJ_rot (L : LandingData) {s t r v : ℕ} {k' : ℕ}
    {B₀ C₀ : Fin k' → ℕ} {Q β τ : ℕ} (D : EmptyRotSameData L s t r v B₀ C₀ Q β τ) (hτ : τ ≤ 1)
    (T : WaveTransportsRot L s t r v B₀ C₀ Q β) (a : ℕ) (ha : 1 ≤ a) (haM : a ≤ L.M)
    (o : OutIn L) : CutoffEq L s t r B₀ C₀ β τ a o :=
  empty_cutoffEquations_of_baselineJ L D hτ (T.toEmpty D) a ha haM o

open SkewGluing Endpoints Finset Matrix Polynomial SkewCofactorIndependence in
/-- `landingGradientEq_of_halfTurn` with the denominator wave currents derived. -/
theorem landingGradientEq_of_halfTurn_rot {L : LandingData} {s t r v : ℕ} (hw : 0 ≤ L.μ.width)
    (σ : Fin (landingRows L).card)
    (d : WholeData L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) L.M)
    (B₀ C₀ : Fin (landingRows L).card → ℕ)
    (hB : ∀ b, (B₀ b : ℤ) = listOf (landingRows L) (landingRows L).card b)
    (hC : ∀ c, (C₀ c : ℤ) = listOf (landingColsOrd L t) (landingRows L).card c)
    (hr : r = L.μ.period.toNat) {Q β τ : ℕ} (D : RotSameData L s t r v B₀ C₀ Q β τ)
    (hτ : τ ≤ 1) (T : WaveTransportsRot L s t r v B₀ C₀ Q β) (h : HalfTurnPair L) :
    LandingGradientEq L s t σ :=
  landingGradientEq_of_halfTurn hw σ d B₀ C₀ hB hC hr D hτ (T.toWaveTransports D) h

open SkewGluing Endpoints Finset Matrix Polynomial in
/-- `landingGradientEq_of_firstSplice` with the denominator wave currents derived. -/
theorem landingGradientEq_of_firstSplice_rot {s t r v : ℕ} (hw : 0 ≤ L.μ.width)
    (σ : Fin (landingRows L).card)
    (d : WholeData L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) L.M)
    (B₀ C₀ : Fin (landingRows L).card → ℕ)
    (hB : ∀ b, (B₀ b : ℤ) = listOf (landingRows L) (landingRows L).card b)
    (hC : ∀ c, (C₀ c : ℤ) = listOf (landingColsOrd L t) (landingRows L).card c)
    (hr : r = L.μ.period.toNat) {Q β τ : ℕ} (D : RotSameData L s t r v B₀ C₀ Q β τ)
    (hτ : τ ≤ 1) (T : WaveTransportsRot L s t r v B₀ C₀ Q β)
    (μ : ℕ) (hμ : LandingFirstSplice L μ) :
    LandingGradientEq L s t σ :=
  landingGradientEq_of_firstSplice hw σ d B₀ C₀ hB hC hr D hτ (T.toWaveTransports D) μ hμ

open SkewGluing Endpoints Finset Matrix Polynomial SkewCofactorIndependence in
/-- `landingGradientEq_general` with the denominator wave currents derived. -/
theorem landingGradientEq_general_rot (hP : LandingNonHalfSplice) {L : LandingData} {s t r v : ℕ}
    (hw : 0 ≤ L.μ.width) (σ : Fin (landingRows L).card)
    (d : WholeData L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) L.M)
    (B₀ C₀ : Fin (landingRows L).card → ℕ)
    (hB : ∀ b, (B₀ b : ℤ) = listOf (landingRows L) (landingRows L).card b)
    (hC : ∀ c, (C₀ c : ℤ) = listOf (landingColsOrd L t) (landingRows L).card c)
    (hr : r = L.μ.period.toNat) {Q β τ : ℕ} (D : RotSameData L s t r v B₀ C₀ Q β τ)
    (hτ : τ ≤ 1) (T : WaveTransportsRot L s t r v B₀ C₀ Q β) :
    LandingGradientEq L s t σ :=
  landingGradientEq_general hP hw σ d B₀ C₀ hB hC hr D hτ (T.toWaveTransports D)

open SkewGluing Endpoints Finset Matrix Polynomial SkewCofactorIndependence PowerSeries in
/-- `landingGradientEq_of_someCutoff` with the denominator wave currents derived. -/
theorem landingGradientEq_of_someCutoff_rot {L : LandingData} {s t r v : ℕ}
    (hw : 0 ≤ L.μ.width) (σ : Fin (landingRows L).card)
    (d : WholeData L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) L.M)
    (B₀ C₀ : Fin (landingRows L).card → ℕ)
    (hB : ∀ b, (B₀ b : ℤ) = listOf (landingRows L) (landingRows L).card b)
    (hC : ∀ c, (C₀ c : ℤ) = listOf (landingColsOrd L t) (landingRows L).card c)
    (hr : r = L.μ.period.toNat) {Q β τ : ℕ} (D : RotSameData L s t r v B₀ C₀ Q β τ)
    (hτ : τ ≤ 1) (T : WaveTransportsRot L s t r v B₀ C₀ Q β)
    (hcut : LandingSomeCutoff L s) : LandingGradientEq L s t σ :=
  landingGradientEq_of_someCutoff hw σ d B₀ C₀ hB hC hr D hτ (T.toWaveTransports D) hcut

open SkewGluing Endpoints Finset Matrix Polynomial SkewCofactorIndependence PowerSeries in
/-- `landingGradientEq_general'` with the denominator wave currents derived. -/
theorem landingGradientEq_general'_rot (hP : LandingNonHalfCutoff)
    {L : LandingData} {s t r v : ℕ}
    (hw : 0 ≤ L.μ.width) (σ : Fin (landingRows L).card)
    (d : WholeData L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) L.M)
    (B₀ C₀ : Fin (landingRows L).card → ℕ)
    (hB : ∀ b, (B₀ b : ℤ) = listOf (landingRows L) (landingRows L).card b)
    (hC : ∀ c, (C₀ c : ℤ) = listOf (landingColsOrd L t) (landingRows L).card c)
    (hr : r = L.μ.period.toNat) {Q β τ : ℕ} (D : RotSameData L s t r v B₀ C₀ Q β τ)
    (hτ : τ ≤ 1) (T : WaveTransportsRot L s t r v B₀ C₀ Q β) :
    LandingGradientEq L s t σ :=
  landingGradientEq_general' hP hw σ d B₀ C₀ hB hC hr D hτ (T.toWaveTransports D)

open PowerSeries SkewGluing Finset in
/-- `landingGradientEq_of_baselineJ` with the denominator wave currents derived. -/
theorem landingGradientEq_of_baselineJ_rot {s t r v : ℕ} (hw : 0 ≤ L.μ.width)
    (σ : Fin (landingRows L).card)
    (d : WholeData L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) L.M)
    (B₀ C₀ : Fin (landingRows L).card → ℕ)
    (hB : ∀ b, (B₀ b : ℤ) = listOf (landingRows L) (landingRows L).card b)
    (hC : ∀ c, (C₀ c : ℤ) = listOf (landingColsOrd L t) (landingRows L).card c)
    (hr : r = L.μ.period.toNat) {Q β τ : ℕ} (D : RotSameData L s t r v B₀ C₀ Q β τ)
    (hτ : τ ≤ 1) (T : WaveTransportsRot L s t r v B₀ C₀ Q β)
    (hH : ∑ n ∈ Finset.Icc 2 L.M, cutoffWeight L s 2 n *
        PowerSeries.coeff (n - 1) (clockSeries L s)⁻¹ ≠ 0)
    (hJ : jacobiForm (landingArray L s)
      (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M 2 ≠ 0) :
    LandingGradientEq L s t σ :=
  landingGradientEq_of_baselineJ hw σ d B₀ C₀ hB hC hr D hτ (T.toWaveTransports D) hH hJ

open PowerSeries SkewGluing in
/-- `cutoffEquations_of_baselineJ` with the denominator wave currents derived. -/
theorem cutoffEquations_of_baselineJ_rot (L : LandingData) {s t r v : ℕ} {k' : ℕ}
    {B₀ C₀ : Fin k' → ℕ} {Q β τ : ℕ} (D : RotSameData L s t r v B₀ C₀ Q β τ) (hτ : τ ≤ 1)
    (T : WaveTransportsRot L s t r v B₀ C₀ Q β) (a : ℕ) (ha : 1 ≤ a) (haM : a ≤ L.M)
    (o : OutIn L) : CutoffEq L s t r B₀ C₀ β τ a o :=
  cutoffEquations_of_baselineJ L D hτ (T.toWaveTransports D) a ha haM o

end SkewRibbonRecognition.Comparison
