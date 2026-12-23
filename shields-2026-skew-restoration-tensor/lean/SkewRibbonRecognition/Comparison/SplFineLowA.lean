-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplFineLowA.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplFineLowA.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplFineLowA.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplFineZero

/-!
# The first matrix is constant in the low coordinates

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`: in the integration of `F_0`
the first matrix `A` is a constant, with no dependence on the low coordinates.  For a low
coordinate with an outside mate, `∂_low A_{o j} = ∂_j ∂_low F_{1,o} = ∂_j ∂_mate F_{2,o}`, which
vanishes because `F_2` is outside constant (`partialField_fineA_lowP`, `partialField_fineA_lowG`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial PowerSeries

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgSFL {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

variable {L : LandingData} {k : ℕ} {s t : ℕ} {δ : ℤ} {B₀ C₀ : Fin k → ℤ}

/-- **A low numerator coordinate does not move the first matrix.** -/
theorem partialField_fineA_lowP (hl : WholeLists L s B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ) {k₀ : ℕ} (hk : k₀ ∈ lowPPositions L)
    (p : OutsideP L.μ.E L.μ.width) (hp : p.val.toNat = L.μ.period.toNat + k₀)
    (hF2 : ∀ o j, partialField (inFine L j) (fineF L t L.μ.period.toNat s δ B₀ C₀ 2 o) = 0)
    (o j : OutIn L) :
    partialField (lowPC k₀ : FineCoords L) (fineA t L.μ.period.toNat s δ B₀ C₀ o j) = 0 := by
  have hP0 := serDer_partialField_fineH_P (t := t) (lowPC k₀ : FineCoords L) k₀
    (partial_P_lowP hk) (fun n => partial_G_of_not_mem t _
      (eulerSet_disjoint_gSet t (lowPC_mem_eulerSet hk)) n)
  have hP1 := serDer_partialField_fineH_P (t := t) (outPC p : FineCoords L) p.val.toNat
    (partial_P_outP p) (fun n => partial_G_of_not_mem t _
      (eulerSet_disjoint_gSet t (outPC_mem_eulerSet p)) n)
  rw [hp] at hP1
  have hal := partialField_fineF_alias (s := s) (δ := δ) hl hD hin (lowPC k₀ : FineCoords L)
    (outPC p) k₀ _ hP0 hP1 1 o
  have hal' : partialField (lowPC k₀ : FineCoords L)
      (fineF L t L.μ.period.toNat s δ B₀ C₀ 1 o) =
      partialField (outPC p : FineCoords L) (fineF L t L.μ.period.toNat s δ B₀ C₀ 2 o) := by
    have := hal
    norm_num at this
    exact this.symm
  unfold fineA
  rw [partialField_comm, hal', partialField_comm, hF2 o j]
  simp

/-- **A low denominator coordinate does not move the first matrix.** -/
theorem partialField_fineA_lowG (hl : WholeLists L s B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ) {k₀ : ℕ}
    (hk : k₀ ∈ lowGPositions L t)
    (g : OutsideG L.μ.E L.μ.width) (hg : g.val.toNat = L.μ.period.toNat + k₀)
    (hF2 : ∀ o j, partialField (inFine L j) (fineF L t L.μ.period.toNat s δ B₀ C₀ 2 o) = 0)
    (o j : OutIn L) :
    partialField (lowGC k₀ : FineCoords L) (fineA t L.μ.period.toNat s δ B₀ C₀ o j) = 0 := by
  have hP0 := serDer_partialField_fineH_G (t := t) (lowGC k₀ : FineCoords L) k₀
    (fun n => partial_P_of_not_mem _ (lowGC_not_mem_eulerSet k₀) n) (partial_G_lowG hk)
  have hP1 := serDer_partialField_fineH_G (t := t) (outGC g : FineCoords L) g.val.toNat
    (fun n => partial_P_of_not_mem _ (outGC_not_mem_eulerSet g) n) (partial_G_outG g)
  rw [hg] at hP1
  have hal := partialField_fineF_alias (s := s) (δ := δ) hl hD hin (lowGC k₀ : FineCoords L)
    (outGC g) k₀ _ hP0 hP1 1 o
  have hal' : partialField (lowGC k₀ : FineCoords L)
      (fineF L t L.μ.period.toNat s δ B₀ C₀ 1 o) =
      partialField (outGC g : FineCoords L) (fineF L t L.μ.period.toNat s δ B₀ C₀ 2 o) := by
    have := hal
    norm_num at this
    exact this.symm
  unfold fineA
  rw [partialField_comm, hal', partialField_comm, hF2 o j]
  simp

end SkewRibbonRecognition.Comparison
