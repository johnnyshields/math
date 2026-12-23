-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplFineLowWD.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplFineLowWD.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplFineLowWD.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplFineLowA
import SkewRibbonRecognition.Comparison.LandingWholeFirst

/-!
# The low partials of the first matrix, from the whole data

`WholeData.hmid` at `m = 2` is the outside constancy of `F_2`; it discharges the hypothesis of
`partialField_fineA_lowP` and `partialField_fineA_lowG`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

variable {L : LandingData} {k : ℕ} {s t : ℕ} {δ : ℤ} {B₀ C₀ : Fin k → ℤ} {M : ℕ}

/-- `F_2` is constant in the inside coordinates. -/
theorem WholeData.hF2 (d : WholeData L s t δ B₀ C₀ M) (hM : 2 ≤ M) (o j : OutIn L) :
    partialField (inFine L j) (fineF L t L.μ.period.toNat s δ B₀ C₀ 2 o) = 0 :=
  d.hmid 2 le_rfl hM o j

theorem WholeData.partialField_fineA_lowP (d : WholeData L s t δ B₀ C₀ M) (hM : 2 ≤ M)
    {k₀ : ℕ} (hk : k₀ ∈ lowPPositions L) (p : OutsideP L.μ.E L.μ.width)
    (hp : p.val.toNat = L.μ.period.toNat + k₀) (o j : OutIn L) :
    partialField (lowPC k₀ : FineCoords L)
      (fineA t L.μ.period.toNat s δ B₀ C₀ o j) = 0 :=
  _root_.SkewRibbonRecognition.Comparison.partialField_fineA_lowP d.lists d.hD d.hin hk p hp (d.hF2 hM) o j

theorem WholeData.partialField_fineA_lowG (d : WholeData L s t δ B₀ C₀ M) (hM : 2 ≤ M)
    {k₀ : ℕ} (hk : k₀ ∈ lowGPositions L t) (g : OutsideG L.μ.E L.μ.width)
    (hg : g.val.toNat = L.μ.period.toNat + k₀) (o j : OutIn L) :
    partialField (lowGC k₀ : FineCoords L)
      (fineA t L.μ.period.toNat s δ B₀ C₀ o j) = 0 :=
  _root_.SkewRibbonRecognition.Comparison.partialField_fineA_lowG d.lists d.hD d.hin hk g hg (d.hF2 hM) o j

end SkewRibbonRecognition.Comparison
