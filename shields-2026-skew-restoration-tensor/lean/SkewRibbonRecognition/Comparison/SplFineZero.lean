-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplFineZero.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplFineZero.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplFineZero.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.OrdinarySecondFine
import SkewRibbonRecognition.Comparison.LandingWholeFirst

/-!
# The low-coordinate variation of the order-zero fine response

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`: "`F_0 = Aℓ - e_0 + R_0 d_0`".
The first step of that integration is that a low coordinate at the missing position `k ≠ s` (resp.
the present column `k`) moves `F_0` exactly as its outside mate at `r + k` moves `F_1`, that is,
by the first matrix: `∂_{low k} F_{0,o} = A_{o, mate k}` (`partialField_lowP_fineF_zero`,
`partialField_lowG_fineF_zero`).  The values `ℓ_{P_{r+k}} = P'_k`, `ℓ_{G_{r+k}} = G'_k` of the
paper are then the low coordinates themselves.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial PowerSeries

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgSFZ {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

variable {L : LandingData} {k : ℕ} {s t : ℕ} {δ : ℤ} {B₀ C₀ : Fin k → ℤ}

/-- **A low numerator coordinate moves `F_0` by the first matrix at its outside mate.** -/
theorem partialField_lowP_fineF_zero (hl : WholeLists L s B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ) {k₀ : ℕ} (hk : k₀ ∈ lowPPositions L)
    (p : OutsideP L.μ.E L.μ.width) (hp : p.val.toNat = L.μ.period.toNat + k₀) (o : OutIn L) :
    partialField (lowPC k₀ : FineCoords L)
        (fineF L t L.μ.period.toNat s δ B₀ C₀ 0 o)
      = fineA t L.μ.period.toNat s δ B₀ C₀ o (.inl p) := by
  have hP0 := serDer_partialField_fineH_P (t := t) (lowPC k₀ : FineCoords L) k₀
    (partial_P_lowP hk) (fun n => partial_G_of_not_mem t _
      (eulerSet_disjoint_gSet t (lowPC_mem_eulerSet hk)) n)
  have hP1 := serDer_partialField_fineH_P (t := t) (outPC p : FineCoords L) p.val.toNat
    (partial_P_outP p) (fun n => partial_G_of_not_mem t _
      (eulerSet_disjoint_gSet t (outPC_mem_eulerSet p)) n)
  rw [hp] at hP1
  have hal := partialField_fineF_alias (s := s) (δ := δ) hl hD hin (lowPC k₀ : FineCoords L)
    (outPC p) k₀ _ hP0 hP1 0 o
  unfold fineA
  rw [zero_add] at hal
  rw [← hal]
  rfl

/-- **A low denominator coordinate moves `F_0` by the first matrix at its outside mate.** -/
theorem partialField_lowG_fineF_zero (hl : WholeLists L s B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ) {k₀ : ℕ}
    (hk : k₀ ∈ lowGPositions L t)
    (g : OutsideG L.μ.E L.μ.width) (hg : g.val.toNat = L.μ.period.toNat + k₀) (o : OutIn L) :
    partialField (lowGC k₀ : FineCoords L)
        (fineF L t L.μ.period.toNat s δ B₀ C₀ 0 o)
      = fineA t L.μ.period.toNat s δ B₀ C₀ o (.inr g) := by
  have hP0 := serDer_partialField_fineH_G (t := t) (lowGC k₀ : FineCoords L) k₀
    (fun n => partial_P_of_not_mem _ (lowGC_not_mem_eulerSet k₀) n) (partial_G_lowG hk)
  have hP1 := serDer_partialField_fineH_G (t := t) (outGC g : FineCoords L) g.val.toNat
    (fun n => partial_P_of_not_mem _ (outGC_not_mem_eulerSet g) n) (partial_G_outG g)
  rw [hg] at hP1
  have hal := partialField_fineF_alias (s := s) (δ := δ) hl hD hin (lowGC k₀ : FineCoords L)
    (outGC g) k₀ _ hP0 hP1 0 o
  unfold fineA
  rw [zero_add] at hal
  rw [← hal]
  rfl

end SkewRibbonRecognition.Comparison
