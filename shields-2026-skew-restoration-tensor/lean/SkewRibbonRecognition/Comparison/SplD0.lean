-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplD0.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplD0.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplD0.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplRowValueMin

/-!
# The vector `d_0` vanishes at an endpoint landing

`d_0 o = fineMap(∂_o G'_{δ})` is nonzero only if an outside denominator coordinate sits at the
position `δ = v - w`.  Outside denominator positions exceed `v`, and `δ ≤ v` when `w ≥ 0`, so
`d_0 = 0` (`landing_d0_zero`): the denominator pin `q = +1` is not consumed.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgSD0 {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

variable {L : LandingData}

/-- **No outside denominator coordinate at the position `δ`.** -/
theorem landing_d0_zero (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty)
    (hph : L.μ.IsPhases (L.μ.width : ℤ) 0) (o : OutIn L) :
    partialField (inFine L o) (fineGz L 0 (L.δ + (0 : ℕ))) = 0 := by
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWords L.legal hW hc hph
  rcases o with p | g
  · exact partialField_fineGz_nonG _ (eulerSet_disjoint_gSet 0 (outPC_mem_eulerSet p)) _
  · have h := partialField_fineGz_outG (L := L) (t := 0) g (L.δ + (0 : ℕ))
    show partialField (outGC g : FineCoords L) _ = 0
    rw [h, if_neg]
    have hg := g.2
    simp only [availableCols, Finset.mem_filter, Finset.mem_Ioo] at hg
    have hpos : 0 < g.val := by
      have := hg.1.1
      have : (0 : ℤ) ≤ L.μ.width := by positivity
      omega
    have e : ((g.val.toNat : ℕ) : ℤ) = g.val := Int.toNat_of_nonneg hpos.le
    have hδ : L.δ ≤ L.μ.width := by unfold LandingData.δ; omega
    intro hz
    push_cast at hz
    omega

end SkewRibbonRecognition
