-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LineDeckHalfCut.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LineDeckHalfCut.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LineDeckHalfCut.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LineDeckHalfBase
import SkewRibbonRecognition.Comparison.ClippedWaveLanding
import SkewRibbonRecognition.Comparison.LandingEmptyCutoff

/-!
# The cutoff equations of a half-turn pair on the same finer chart

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`, equation
`ph:ordinary-gradient`: for `V' = V*` the adjugate array of the half-turn pair is minus the
reindexed array of the pair, so the sum of the two coarse orientations is the difference of one
orientation and its reindexing; no rotated finer is used.

* `cutoff_halfTurn`: the grouped cutoff equation from one orientation of the wave equation.
* `landing_cutoff_numerator_halfTurn`, `landing_cutoff_denominator_halfTurn`: the cutoff equation
  at an outside input of either kind, for `BaselineHyp`.
* `empty_cutoff_numerator_halfTurn`, `empty_cutoff_denominator_halfTurn`: the same over
  `EmptyBaselineHyp`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints

section Neg

variable {K : Type*} [CommRing K]

theorem respPart_neg (a : ℕ → ℕ → K) (F : ℤ → K) (M a₀ : ℕ) :
    respPart (fun j k => -a j k) F M a₀ = -respPart a F M a₀ := by
  unfold respPart
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem orientationSum_neg (a : ℕ → ℕ → K) (R T : ℕ → K) (M τ : ℕ) (rot : Bool) :
    orientationSum (fun j k => -a j k) R T M τ rot = -orientationSum a R T M τ rot := by
  unfold orientationSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [neg_mul]

end Neg

variable {L : LandingData}

/-- The array of a half-turn pair is antisymmetric under the reindexing. -/
theorem landingArray_halfTurn_neg (h : HalfTurnPair L) (s j k : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ L.M)
    (h3 : k < L.M) :
    landingArray L s (L.M - k) (L.M - j) = -landingArray L s j k := by
  have hxi := span_profile_xi L
  have e1 : absAdj (cellProfile L.V').2 ((L.M - k : ℕ) : ℤ) ((L.M - j : ℕ) : ℤ)
      = absAdj (cellProfile L.V).2 (j : ℤ) k := by
    rw [← absAdj_rotate_V h, absAdj_rotate, hxi]
    congr 1 <;> omega
  have e2 : absAdj (cellProfile L.V).2 ((L.M - k : ℕ) : ℤ) ((L.M - j : ℕ) : ℤ)
      = absAdj (cellProfile L.V').2 (j : ℤ) k := by
    rw [← absAdj_rotate_V h, absAdj_rotate, hxi]
    congr 1 <;> omega
  unfold landingArray
  rw [e1, e2, ← map_neg, neg_sub]

/-- **The cutoff equation of a half-turn pair from one coarse orientation.** -/
theorem cutoff_halfTurn (h : HalfTurnPair L) (s : ℕ) (F : ℤ → CoordField (LandingCoords L))
    (T : ℕ → CoordField (LandingCoords L)) (τ a : ℕ) (hτ : τ ≤ 1)
    (E1 : respPart (landingArray L s) F L.M a +
      orientationSum (landingArray L s) (landingR L) T L.M τ false = 0) :
    ∑ j ∈ Finset.Icc 1 L.M, ∑ k ∈ Finset.range L.M,
        landingArray L s j k * (((if k < a then 1 else 0) - (if L.M < j + a then 1 else 0)) *
          F ((j : ℤ) + a - k))
      + ∑ n ∈ Finset.range (L.M + 1), T n *
        jacobiForm (landingArray L s)
          (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M (L.M - n + 1 + τ) = 0 := by
  have hs : (cellProfile L.V).2.schur = (cellProfile L.V').2.schur := by
    have := L.schur_eq
    rwa [cellSchur_of_isConnectedSkew L.connV, cellSchur_of_isConnectedSkew L.connV'] at this
  obtain ⟨hcol, hrow⟩ := dup_relations_of_coequal (evalOne (landingEv L s)) (cellProfile L.V).2
    (cellProfile L.V').2 hs L.M (span_profile_xi L) (span_profile_xi' L) (landingR L)
    (fun ℓ hℓ => evalOne_coherentLetter_landing L s ℓ hℓ)
  refine cutoff_of_orientations (landingArray L s) (fun j k => -landingArray L s j k) F
    (landingR L) T L.M τ a hτ (fun j k h1 h2 h3 => ?_) hcol hrow E1 ?_
  · exact (landingArray_halfTurn_neg h s j k h1 h2 h3).symm
  · rw [respPart_neg, orientationSum_neg, ← neg_add, E1, neg_zero]

/-- **The cutoff equation of a half-turn pair, in the form of `CutoffEq`**, from one coarse
orientation of the wave equation at an outside input `o` of either kind. -/
theorem cutoffEq_of_halfTurn (h : HalfTurnPair L) {s t r : ℕ} {k' : ℕ}
    {B₀ C₀ : Fin k' → ℕ} {β τ : ℕ} (hτ : τ ≤ 1) (a : ℕ) (haM : a ≤ L.M) (o : OutIn L)
    (E1 : respPart (landingArray L s) (outResp L s t r B₀ C₀ o) L.M a +
      orientationSum (landingArray L s) (landingR L)
        (fun n => if L.M - a ≤ n then partialField (inCoord L o)
          (landingRecord L s t r B₀ C₀ β (n - (L.M - a))) else 0) L.M τ false = 0) :
    CutoffEq L s t r B₀ C₀ β τ a o := by
  have hc := cutoff_halfTurn h s (outResp L s t r B₀ C₀ o) _ τ a hτ E1
  have hsh := jacobi_shift_eq
    (fun b => jacobiForm (landingArray L s)
      (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M b)
    (fun m => partialField (inCoord L o) (landingRecord L s t r B₀ C₀ β m)) L.M a τ haM
  rw [hsh] at hc
  exact hc

/-- **The numerator cutoff equation of a half-turn pair.** -/
theorem landing_cutoff_numerator_halfTurn {s t r v : ℕ} {k' : ℕ} {B₀ C₀ : Fin k' → ℕ}
    {Q β τ : ℕ} (H : BaselineHyp L s t r v B₀ C₀ Q β τ) (h : HalfTurnPair L) (hτ : τ ≤ 1)
    (p : OutsideP L.μ.E L.μ.width) (a : ℕ) (ha : 1 ≤ a) (haM : a ≤ L.M) :
    CutoffEq L s t r B₀ C₀ β τ a (.inl p) :=
  cutoffEq_of_halfTurn h hτ a haM (.inl p) (landing_wave_numerator_range L H p a ha haM)

/-- **The denominator cutoff equation of a half-turn pair.** -/
theorem landing_cutoff_denominator_halfTurn {s t r v : ℕ} {k' : ℕ} {B₀ C₀ : Fin k' → ℕ}
    {Q β τ : ℕ} (H : BaselineHyp L s t r v B₀ C₀ Q β τ) (h : HalfTurnPair L) (hτ : τ ≤ 1)
    (g : OutsideG L.μ.E L.μ.width) (a : ℕ) (haM : a ≤ L.M) :
    CutoffEq L s t r B₀ C₀ β τ a (.inr g) :=
  cutoffEq_of_halfTurn h hτ a haM (.inr g)
    (landing_wave_denominator_range L H g a haM (denWaveCurrent_of_baseline L H g a haM))

/-- **The numerator cutoff equation of a half-turn pair, without `0 < δ`.** -/
theorem empty_cutoff_numerator_halfTurn {s t r v : ℕ} {k' : ℕ} {B₀ C₀ : Fin k' → ℕ}
    {Q β τ : ℕ} (H : EmptyBaselineHyp L s t r v B₀ C₀ Q β τ) (h : HalfTurnPair L) (hτ : τ ≤ 1)
    (p : OutsideP L.μ.E L.μ.width) (a : ℕ) (ha : 1 ≤ a) (haM : a ≤ L.M) :
    CutoffEq L s t r B₀ C₀ β τ a (.inl p) :=
  cutoffEq_of_halfTurn h hτ a haM (.inl p) (empty_wave_numerator_range L H p a ha haM)

/-- **The denominator cutoff equation of a half-turn pair, without `0 < δ`.** -/
theorem empty_cutoff_denominator_halfTurn {s t r v : ℕ} {k' : ℕ} {B₀ C₀ : Fin k' → ℕ}
    {Q β τ : ℕ} (H : EmptyBaselineHyp L s t r v B₀ C₀ Q β τ) (h : HalfTurnPair L) (hτ : τ ≤ 1)
    (g : OutsideG L.μ.E L.μ.width) (a : ℕ) (haM : a ≤ L.M) :
    CutoffEq L s t r B₀ C₀ β τ a (.inr g) :=
  cutoffEq_of_halfTurn h hτ a haM (.inr g)
    (empty_wave_denominator_range L H g a haM (denWaveCurrent_of_empty L H g a haM))

end SkewRibbonRecognition.Comparison
