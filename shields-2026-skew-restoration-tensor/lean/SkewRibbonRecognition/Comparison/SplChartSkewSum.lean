-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplChartSkewSum.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplChartSkewSum.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplChartSkewSum.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplSkewValue
import SkewRibbonRecognition.Comparison.SplWholeRespOne

/-!
# The skew sum of the first whole responses

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:endpoint-splice`: multiplying the first
whole responses by the outside coordinates and summing, skewness cancels the matrix, and the
sum is the protected denominator term (`chart_skew_sum`), the image under `fineMap` of
`fine_skew_sum_value`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

variable {L : LandingData} {s t M : ℕ} {δ : ℤ} {k : ℕ} {B₀ C₀ : Fin k → ℤ}

/-- **The skew sum of the first whole responses.** -/
theorem chart_skew_sum (hK : FineKilling L s t δ B₀ C₀) (d : WholeData L s t δ B₀ C₀ M)
    (hl : WholeLists L s B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ) (hm : FineMates L s t)
    (hs : s ∈ lowPPositions L)
    (hF2 : ∀ o j, partialField (inFine L j) (fineF L t L.μ.period.toNat s δ B₀ C₀ 2 o) = 0)
    (hA1 : ∀ o j j', partialField (inFine L j')
      (fineA t L.μ.period.toNat s δ B₀ C₀ o j) = 0)
    (hb : ∀ o j, partialField (inFine L j) (fineB t L.μ.period.toNat s δ B₀ C₀ o) = 0)
    (htv : t ≤ L.μ.width) (hBX : ∀ b, B₀ b ∈ betaX L.μ.E)
    (hCY : ∀ y : ℤ, y ∈ betaY L.μ.E → 0 ≤ y → y < L.μ.period.toNat → y ≠ t → ∃ c, C₀ c = y)
    (hpP : ∀ p : OutsideP L.μ.E L.μ.width,
      (s : ℤ) + L.μ.period.toNat + δ - (p.val.toNat : ℤ) ≠ 0)
    (hT : ∀ o : OutIn L, TwistConst L s (fineF L t L.μ.period.toNat s δ B₀ C₀ 0 o)) :
    ∑ o : OutIn L, fineMap L (coordElt (inFine L o)) * wholeResp L s t δ B₀ C₀ 1 o
      = fineMap L (∑ g : OutsideG L.μ.E L.μ.width,
          if (L.μ.period.toNat : ℤ) + t - (g.val.toNat : ℤ) + δ = 0 then
            coordElt (outGC g : FineCoords L) * coordElt (clockCoord L s) else 0) := by
  have E := fine_skew_sum_value hK hl hD hin hm hs hF2 hA1 hb htv hBX hCY hpP
  have E' := congrArg (fineMap L) E
  rw [map_sum] at E'
  simp only [map_mul] at E'
  rw [← E']
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [wholeResp_one_eq_fineMap d o (hT o)]

end SkewRibbonRecognition.Comparison
