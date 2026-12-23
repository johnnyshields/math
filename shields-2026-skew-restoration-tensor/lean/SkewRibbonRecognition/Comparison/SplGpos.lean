-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplGpos.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplGpos.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplGpos.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplAdjacentLanding
import SkewRibbonRecognition.Comparison.SplFineRowBridge

/-!
# No outside denominator coordinate above the span

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`: the outside denominator
coordinates of a landing sit at positions `g` with `v < g < span J = r + v`, while the positions
`n r + δ` with `n ≥ 2` are at least `2 r + δ > r + v`.  Hence `∂_{outside} G'_{n r + δ} = 0`
(`landing_hGpos`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgSGp {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

variable {L : LandingData}

/-- **The position condition `hGpos`.** -/
theorem landing_hGpos (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty)
    (hph : L.μ.IsPhases (L.μ.width : ℤ) 0) (hwv : L.w < L.μ.width) :
    ∀ n : ℕ, 2 ≤ n → n ≤ L.M - 1 → ∀ o : OutIn L,
      partialField (inFine L o) (fineGz L 0 ((n : ℤ) * L.μ.period.toNat + L.δ + (0 : ℕ))) = 0 := by
  intro n hn2 hnM o
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWords L.legal hW hc hph
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hδ : 0 < L.δ := by unfold LandingData.δ; omega
  rcases o with p | g
  · exact partialField_fineGz_nonG _ (eulerSet_disjoint_gSet 0 (outPC_mem_eulerSet p)) _
  · have h := partialField_fineGz_outG (L := L) (t := 0) g
      ((n : ℤ) * L.μ.period.toNat + L.δ + (0 : ℕ))
    show partialField (outGC g : FineCoords L) _ = 0
    rw [h, if_neg]
    have hg := g.2
    simp only [availableCols, Finset.mem_filter, Finset.mem_Ioo] at hg
    have hspan : (SkewGluing.span L.μ.E : ℤ) = L.μ.period + L.μ.width := hsp
    have hpos : 0 < g.val := by
      have := hg.1.1
      have : (0 : ℤ) ≤ L.μ.width := by positivity
      omega
    have e : ((g.val.toNat : ℕ) : ℤ) = g.val := Int.toNat_of_nonneg hpos.le
    rw [← hrz] at hspan
    intro hz
    have : (n : ℤ) * L.μ.period.toNat ≥ 2 * L.μ.period.toNat := by nlinarith
    push_cast at hz
    omega

end SkewRibbonRecognition
