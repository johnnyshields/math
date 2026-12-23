-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplFineF0Decomp.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplFineF0Decomp.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplFineF0Decomp.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplFineF0Lin

/-!
# The integration of `F_0`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`:
`F_0 = Aℓ - e_0 + R_0 d_0`, row by row.  At a denominator row the remainder `F_{0,g} - (Aℓ)_g` is
a rational multiple `q R_0` of the clock, and `q = 0` unless the input position is `δ + t`
(`fineF_zero_inr_decomp`).  At a numerator row it is a rational constant, zero unless the input
position is `δ + s` (`fineF_zero_inl_decomp`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial PowerSeries

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgSF0D {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

variable {L : LandingData} {k : ℕ} {s t : ℕ} {δ : ℤ} {B₀ C₀ : Fin k → ℤ}

/-- **Denominator rows of `F_0 = Aℓ - e_0 + R_0 d_0`.** -/
theorem fineF_zero_inr_decomp (hl : WholeLists L s B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ) (hm : FineMates L s t)
    (hs : s ∈ lowPPositions L)
    (hF2 : ∀ o j, partialField (inFine L j) (fineF L t L.μ.period.toNat s δ B₀ C₀ 2 o) = 0)
    (hA1 : ∀ o j j', partialField (inFine L j')
      (fineA t L.μ.period.toNat s δ B₀ C₀ o j) = 0)
    (h0 : ∀ o j, partialField (inFine L j) (fineF L t L.μ.period.toNat s δ B₀ C₀ 0 o) = 0)
    (mP : ℕ → OutsideP L.μ.E L.μ.width) (mG : ℕ → OutsideG L.μ.E L.μ.width)
    (hmP : ∀ k₀ ∈ (lowPPositions L).erase s, (mP k₀).val.toNat = L.μ.period.toNat + k₀)
    (hmG : ∀ k₀ ∈ lowGPositions L t, (mG k₀).val.toNat = L.μ.period.toNat + k₀)
    (g : OutsideG L.μ.E L.μ.width) :
    ∃ q : ℚ, fineF L t L.μ.period.toNat s δ B₀ C₀ 0 (.inr g)
        = lowLin L s t δ B₀ C₀ mP mG (.inr g) + (q : CoordField (FineCoords L)) *
            coordElt (clockCoord L s) ∧
      ((inPos L (.inr g) : ℤ) ≠ δ + t → q = 0) := by
  set o : OutIn L := .inr g with ho
  have hP : (lowPPositions L).erase s ⊆ lowPPositions L := Finset.erase_subset _ _
  set f := fineF L t L.μ.period.toNat s δ B₀ C₀ 0 o - lowLin L s t δ B₀ C₀ mP mG o with hf
  have hpar : ∀ c, c ≠ clockCoord L s → partialField c f = 0 := fun c hc =>
    partialField_fineF_zero_sub_lowLin hl hD hin hm hs hF2 hA1 h0 mP mG hmP hmG c hc o
  have hk : inKind L o = false := rfl
  have hEul : fineEuler L f = f := by
    rw [hf, map_sub, fineEuler_fineF t _ s δ B₀ C₀ hD 0 o,
      fineEuler_lowLin hD mP mG hP o, hk]
    simp
  obtain ⟨q, hq⟩ := eq_rat_mul_clock hs f hpar hEul
  refine ⟨q, by rw [← hq, hf]; ring, fun hne => ?_⟩
  have hw : fineWeight L t f = ((s - ((inPos L o : ℤ) - δ) + L.μ.period.toNat * 0 : ℤ) :
      CoordField (FineCoords L)) * f := by
    rw [hf, map_sub, fineWeight_fineF (L := L) t L.μ.period.toNat s δ B₀ C₀ hD 0 o,
      fineWeight_lowLin hD mP mG hP hmP hmG o]
    push_cast
    ring
  have hf0 := eq_zero_of_weight_clock (t := t) hs f q hq _ hw (by
    have : (inPos L o : ℤ) = (g.val.toNat : ℤ) := rfl
    intro h; apply hne; rw [this] at h ⊢; linarith)
  rw [hq] at hf0
  have hcl := coordElt_ne_zero' (L := L) (clockCoord L s)
  have := (mul_eq_zero.mp hf0).resolve_right hcl
  exact_mod_cast this

/-- **Numerator rows of `F_0 = Aℓ - e_0 + R_0 d_0`.** -/
theorem fineF_zero_inl_decomp (hl : WholeLists L s B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ) (hm : FineMates L s t)
    (hs : s ∈ lowPPositions L)
    (hF2 : ∀ o j, partialField (inFine L j) (fineF L t L.μ.period.toNat s δ B₀ C₀ 2 o) = 0)
    (hA1 : ∀ o j j', partialField (inFine L j')
      (fineA t L.μ.period.toNat s δ B₀ C₀ o j) = 0)
    (h0 : ∀ o j, partialField (inFine L j) (fineF L t L.μ.period.toNat s δ B₀ C₀ 0 o) = 0)
    (mP : ℕ → OutsideP L.μ.E L.μ.width) (mG : ℕ → OutsideG L.μ.E L.μ.width)
    (hmP : ∀ k₀ ∈ (lowPPositions L).erase s, (mP k₀).val.toNat = L.μ.period.toNat + k₀)
    (hmG : ∀ k₀ ∈ lowGPositions L t, (mG k₀).val.toNat = L.μ.period.toNat + k₀)
    (p : OutsideP L.μ.E L.μ.width) :
    ∃ q : ℚ, fineF L t L.μ.period.toNat s δ B₀ C₀ 0 (.inl p)
        = lowLin L s t δ B₀ C₀ mP mG (.inl p) + (q : CoordField (FineCoords L)) ∧
      ((inPos L (.inl p) : ℤ) ≠ δ + s → q = 0) := by
  set o : OutIn L := .inl p with ho
  have hP : (lowPPositions L).erase s ⊆ lowPPositions L := Finset.erase_subset _ _
  set f := fineF L t L.μ.period.toNat s δ B₀ C₀ 0 o - lowLin L s t δ B₀ C₀ mP mG o with hf
  have hpar : ∀ c, c ≠ clockCoord L s → partialField c f = 0 := fun c hc =>
    partialField_fineF_zero_sub_lowLin hl hD hin hm hs hF2 hA1 h0 mP mG hmP hmG c hc o
  have hk : inKind L o = true := rfl
  have hEul : fineEuler L f = 0 := by
    rw [hf, map_sub, fineEuler_fineF t _ s δ B₀ C₀ hD 0 o,
      fineEuler_lowLin hD mP mG hP o, hk]
    simp
  have hclk : partialField (clockCoord L s) f = 0 := by
    rw [fineEuler_apply, Finset.sum_eq_single (clockCoord L s)] at hEul
    · exact (mul_eq_zero.mp hEul).resolve_left (coordElt_ne_zero' _)
    · intro c _ hc
      rw [hpar c hc, mul_zero]
    · intro hn
      exact absurd (clockCoord_mem_eulerSet hs) hn
  obtain ⟨q, hq⟩ := exists_rat_of_partialField_eq_zero f fun c => by
    by_cases hc : c = clockCoord L s
    · rw [hc]; exact hclk
    · exact hpar c hc
  refine ⟨q, by rw [← hq, hf]; ring, fun hne => ?_⟩
  have hw : fineWeight L t f = ((s - ((inPos L o : ℤ) - δ) + L.μ.period.toNat * 0 : ℤ) :
      CoordField (FineCoords L)) * f := by
    rw [hf, map_sub, fineWeight_fineF (L := L) t L.μ.period.toNat s δ B₀ C₀ hD 0 o,
      fineWeight_lowLin hD mP mG hP hmP hmG o]
    push_cast
    ring
  rw [hq, fineWeight_rat] at hw
  have hne' : ((s - ((inPos L o : ℤ) - δ) + L.μ.period.toNat * 0 : ℤ) :
      CoordField (FineCoords L)) ≠ 0 := by
    have := charZero_coordField (FineCoords L)
    have h1 : (s - ((inPos L o : ℤ) - δ) + L.μ.period.toNat * 0 : ℤ) ≠ 0 := by
      intro h; apply hne; linarith
    exact_mod_cast h1
  have : ((q : ℚ) : CoordField (FineCoords L)) = 0 :=
    (mul_eq_zero.mp hw.symm).resolve_left hne'
  exact_mod_cast this

end SkewRibbonRecognition.Comparison
