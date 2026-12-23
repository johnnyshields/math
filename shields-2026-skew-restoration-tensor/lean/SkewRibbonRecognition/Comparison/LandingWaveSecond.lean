-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingWaveSecond.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingWaveSecond.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingWaveSecond.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingWaveFirst

/-!
# The second response of the landing chart with its waves

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy` (the `u²` step, "the
chain rule on the first matrix"): at an outside input `o` whose neutral order `F_0` vanishes, the
`u²` coefficient of the response of the chart with waves is

`ι F_{2,o} + ∑_j ι A_{o j} w_{M-1,j} + ι (∂_{R₀} F_{1,o}) R_1`,

with `ι = fineMap`, `A = ∂F_1` the fine first matrix, and `w_{M-1,j}` the depth-`M - 1` wave
coordinate at the input `j`.

* `wave_second_response`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open MvPolynomial Polynomial SkewGluing

variable {L : LandingData} {k : ℕ} {s t : ℕ} {δ : ℤ} {B₀ C₀ : Fin k → ℤ} {M : ℕ}

/-- **The second response of the chart with waves, in the fine first matrix.** -/
theorem wave_second_response (d : WholeData L s t δ B₀ C₀ M) (o : OutIn L)
    (h0 : fineF L t L.μ.period.toNat s δ B₀ C₀ 0 o = 0) :
    coeffZ 2 (kindF (inKind L o) (landingAlphabet L s t) L.μ.period.toNat s δ B₀ C₀ (inPos L o))
      = fineMap L (fineF L t L.μ.period.toNat s δ B₀ C₀ 2 o) +
        ∑ j : OutIn L, fineMap L (fineA t L.μ.period.toNat s δ B₀ C₀ o j) *
            PowerSeries.coeff 1 (waveTail L j) +
        fineMap L (partialField (clockCoord L s)
            (fineF L t L.μ.period.toNat s δ B₀ C₀ 1 o)) *
          PowerSeries.coeff 1 (returnedTail L) := by
  have h := waveF_eq_twist (L := L) s t d.hmix d.hs d.hr δ B₀ C₀ d.lists d.hD
    (inKind L o) (inPos L o) (d.hin o) 2
  have h' : coeffZ 2 (kindF (inKind L o) (landingAlphabet L s t) L.μ.period.toNat s δ B₀ C₀
      (inPos L o)) = _ := h
  rw [h']
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have e0 : coeffZ ((0 : ℕ) : ℤ) (kindF (inKind L o) (alphabet (fineH L t)) L.μ.period.toNat s δ
      B₀ C₀ (inPos L o)) = 0 := h0
  have e1 : coeffZ ((1 : ℕ) : ℤ) (kindF (inKind L o) (alphabet (fineH L t)) L.μ.period.toNat s δ
      B₀ C₀ (inPos L o)) = fineF L t L.μ.period.toNat s δ B₀ C₀ 1 o := rfl
  have e2 : coeffZ ((2 : ℕ) : ℤ) (kindF (inKind L o) (alphabet (fineH L t)) L.μ.period.toNat s δ
      B₀ C₀ (inPos L o)) = fineF L t L.μ.period.toNat s δ B₀ C₀ 2 o := rfl
  rw [e0, e1, e2, map_zero, map_zero]
  rw [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_waveTwistMap]
  rw [show 2 - 1 = 1 from rfl, coeff_one_waveTwistMap]
  unfold fineA
  ring

end SkewRibbonRecognition.Comparison
