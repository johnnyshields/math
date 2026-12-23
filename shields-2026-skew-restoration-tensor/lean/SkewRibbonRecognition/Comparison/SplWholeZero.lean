-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplWholeZero.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplWholeZero.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplWholeZero.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplFineF0Decomp

/-!
# The whole response at order zero

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`: the order-zero whole response
is the fine response `F_0` under `fineMap` (`wholeResp_zero_eq`), so the integration
`F_0 = Aℓ - e_0 + R_0 d_0` holds in the chart field (`wholeResp_zero_inr_decomp`,
`wholeResp_zero_inl_decomp`), with `R_0 = clockElt`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial PowerSeries

attribute [local instance] Classical.propDecidable

variable {L : LandingData} {k : ℕ} {s t : ℕ} {δ : ℤ} {B₀ C₀ : Fin k → ℤ} {M : ℕ}

/-- **The order-zero whole response is the image of the fine `F_0`.** -/
theorem wholeResp_zero_eq (hmix : ¬ L.μ.case.IsMixed) (hs : s ∈ lowPPositions L)
    (hr : L.μ.period.toNat ≠ 0) (hl : WholeLists L s B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ) (o : OutIn L) :
    wholeResp L s t δ B₀ C₀ 0 o = fineMap L (fineF L t L.μ.period.toNat s δ B₀ C₀ 0 o) := by
  unfold wholeResp
  rw [wholeF_eq_twist s t hmix hs hr δ B₀ C₀ hl hD _ _ (hin o) 0, Finset.sum_range_one,
    Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_wholeTwistMap]
  rfl

/-- **Denominator rows of `F_0 = Aℓ - e_0 + R_0 d_0` in the chart field.** -/
theorem wholeResp_zero_inr_decomp (d : WholeData L s t δ B₀ C₀ M)
    (hm : FineMates L s t)
    (hF2 : ∀ o j, partialField (inFine L j) (fineF L t L.μ.period.toNat s δ B₀ C₀ 2 o) = 0)
    (hA1 : ∀ o j j', partialField (inFine L j')
      (fineA t L.μ.period.toNat s δ B₀ C₀ o j) = 0)
    (mP : ℕ → OutsideP L.μ.E L.μ.width) (mG : ℕ → OutsideG L.μ.E L.μ.width)
    (hmP : ∀ k₀ ∈ (lowPPositions L).erase s, (mP k₀).val.toNat = L.μ.period.toNat + k₀)
    (hmG : ∀ k₀ ∈ lowGPositions L t, (mG k₀).val.toNat = L.μ.period.toNat + k₀)
    (g : OutsideG L.μ.E L.μ.width) :
    ∃ q : ℚ, wholeResp L s t δ B₀ C₀ 0 (.inr g)
        = fineMap L (lowLin L s t δ B₀ C₀ mP mG (.inr g)) +
          (q : CoordField (LandingCoords L)) * clockElt L s ∧
      ((inPos L (.inr g) : ℤ) ≠ δ + t → q = 0) := by
  obtain ⟨q, hq, hq0⟩ := fineF_zero_inr_decomp d.lists d.hD d.hin hm d.hs hF2 hA1 d.h0 mP mG
    hmP hmG g
  refine ⟨q, ?_, hq0⟩
  rw [wholeResp_zero_eq d.hmix d.hs d.hr d.lists d.hD d.hin, hq, map_add, map_mul, map_ratCast]
  rfl

/-- **Numerator rows of `F_0 = Aℓ - e_0 + R_0 d_0` in the chart field.** -/
theorem wholeResp_zero_inl_decomp (d : WholeData L s t δ B₀ C₀ M)
    (hm : FineMates L s t)
    (hF2 : ∀ o j, partialField (inFine L j) (fineF L t L.μ.period.toNat s δ B₀ C₀ 2 o) = 0)
    (hA1 : ∀ o j j', partialField (inFine L j')
      (fineA t L.μ.period.toNat s δ B₀ C₀ o j) = 0)
    (mP : ℕ → OutsideP L.μ.E L.μ.width) (mG : ℕ → OutsideG L.μ.E L.μ.width)
    (hmP : ∀ k₀ ∈ (lowPPositions L).erase s, (mP k₀).val.toNat = L.μ.period.toNat + k₀)
    (hmG : ∀ k₀ ∈ lowGPositions L t, (mG k₀).val.toNat = L.μ.period.toNat + k₀)
    (p : OutsideP L.μ.E L.μ.width) :
    ∃ q : ℚ, wholeResp L s t δ B₀ C₀ 0 (.inl p)
        = fineMap L (lowLin L s t δ B₀ C₀ mP mG (.inl p)) + (q : CoordField (LandingCoords L)) ∧
      ((inPos L (.inl p) : ℤ) ≠ δ + s → q = 0) := by
  obtain ⟨q, hq, hq0⟩ := fineF_zero_inl_decomp d.lists d.hD d.hin hm d.hs hF2 hA1 d.h0 mP mG
    hmP hmG p
  refine ⟨q, ?_, hq0⟩
  rw [wholeResp_zero_eq d.hmix d.hs d.hr d.lists d.hD d.hin, hq, map_add, map_ratCast]

end SkewRibbonRecognition.Comparison
