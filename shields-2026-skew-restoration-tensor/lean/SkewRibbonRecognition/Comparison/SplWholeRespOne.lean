-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplWholeRespOne.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplWholeRespOne.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplWholeRespOne.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdPinWire2

/-!
# The first whole response is the image of the first fine response

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:endpoint-splice`: when the order-zero
fine response `F_0` substitutes to a constant series (`TwistConst`), the first order of the whole
response is the image of the first order of the fine response (`wholeResp_one_eq_fineMap`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

variable {L : LandingData} {s t k M : ℕ} {δ : ℤ} {B₀ C₀ : Fin k → ℤ}

/-- **The first whole response is `fineMap` of the first fine response.** -/
theorem wholeResp_one_eq_fineMap (d : WholeData L s t δ B₀ C₀ M) (o : OutIn L)
    (h0 : TwistConst L s (fineF L t L.μ.period.toNat s δ B₀ C₀ 0 o)) :
    wholeResp L s t δ B₀ C₀ 1 o
      = fineMap L (fineF L t L.μ.period.toNat s δ B₀ C₀ 1 o) := by
  unfold wholeResp
  rw [wholeF_eq_twist s t d.hmix d.hs d.hr δ B₀ C₀ d.lists d.hD _ _ (d.hin o) 1,
    Finset.sum_range_succ, Finset.sum_range_one]
  obtain ⟨a, ha⟩ := h0
  have e0 : coeffZ ((0 : ℕ) : ℤ) (kindF (inKind L o) (alphabet (fineH L t))
      L.μ.period.toNat (s : ℤ) δ B₀ C₀ ((inPos L o : ℕ) : ℤ))
      = fineF L t L.μ.period.toNat s δ B₀ C₀ 0 o := rfl
  have e1 : coeffZ ((1 : ℕ) : ℤ) (kindF (inKind L o) (alphabet (fineH L t))
      L.μ.period.toNat (s : ℤ) δ B₀ C₀ ((inPos L o : ℕ) : ℤ))
      = fineF L t L.μ.period.toNat s δ B₀ C₀ 1 o := rfl
  rw [e0, e1, ha, PowerSeries.coeff_C]
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_wholeTwistMap]

end SkewRibbonRecognition.Comparison
