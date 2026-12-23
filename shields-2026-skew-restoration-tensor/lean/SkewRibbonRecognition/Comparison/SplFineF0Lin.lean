-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplFineF0Lin.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplFineF0Lin.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplFineF0Lin.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplFineF0

/-!
# Euler degree and weight of the low-coordinate linearization

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`: the term `(Aℓ)_o` of the
integration of `F_0` has the coherent degree of `F_{0,o}` (`fineEuler_lowLin`) and its weight
`s + δ - i_o` (`fineWeight_lowLin`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial PowerSeries

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgSF0L {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

variable {L : LandingData} {k : ℕ} {s t : ℕ} {δ : ℤ} {B₀ C₀ : Fin k → ℤ}

/-- **`(Aℓ)_o` has the Euler degree of the response row.** -/
theorem fineEuler_lowLin
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (mP : ℕ → OutsideP L.μ.E L.μ.width) (mG : ℕ → OutsideG L.μ.E L.μ.width)
    (hP : (lowPPositions L).erase s ⊆ lowPPositions L) (o : OutIn L) :
    fineEuler L (lowLin L s t δ B₀ C₀ mP mG o)
      = (if inKind L o then 0 else 1) * lowLin L s t δ B₀ C₀ mP mG o := by
  unfold lowLin
  rw [map_add, map_sum, map_sum]
  have h1 : ∀ k₀ ∈ (lowPPositions L).erase s,
      fineEuler L (fineA t L.μ.period.toNat s δ B₀ C₀ o (.inl (mP k₀)) *
        coordElt (lowPC k₀ : FineCoords L)) =
      (if inKind L o then 0 else 1) * (fineA t L.μ.period.toNat s δ B₀ C₀ o (.inl (mP k₀)) *
        coordElt (lowPC k₀ : FineCoords L)) := by
    intro k₀ hk
    rw [Derivation.leibniz, fineEuler_fineA (L := L) t L.μ.period.toNat s δ B₀ C₀ hD o,
      fineEuler_coordElt, if_pos (lowPC_mem_eulerSet (hP hk))]
    have hk' : inKind L (.inl (mP k₀) : OutIn L) = true := rfl
    rw [hk']
    simp only [smul_eq_mul, if_true]
    ring
  have h2 : ∀ k₀ ∈ lowGPositions L t,
      fineEuler L (fineA t L.μ.period.toNat s δ B₀ C₀ o (.inr (mG k₀)) *
        coordElt (lowGC k₀ : FineCoords L)) =
      (if inKind L o then 0 else 1) * (fineA t L.μ.period.toNat s δ B₀ C₀ o (.inr (mG k₀)) *
        coordElt (lowGC k₀ : FineCoords L)) := by
    intro k₀ hk
    rw [Derivation.leibniz, fineEuler_fineA (L := L) t L.μ.period.toNat s δ B₀ C₀ hD o,
      fineEuler_coordElt, if_neg (lowGC_not_mem_eulerSet k₀)]
    have hk' : inKind L (.inr (mG k₀) : OutIn L) = false := rfl
    rw [hk']
    simp only [smul_eq_mul, smul_zero, add_zero]
    simp
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ← Finset.mul_sum, ← Finset.mul_sum,
    ← mul_add]

/-- **`(Aℓ)_o` has the weight `s + δ - i_o` of the zeroth response.** -/
theorem fineWeight_lowLin
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (mP : ℕ → OutsideP L.μ.E L.μ.width) (mG : ℕ → OutsideG L.μ.E L.μ.width)
    (hP : (lowPPositions L).erase s ⊆ lowPPositions L)
    (hmP : ∀ k₀ ∈ (lowPPositions L).erase s, (mP k₀).val.toNat = L.μ.period.toNat + k₀)
    (hmG : ∀ k₀ ∈ lowGPositions L t, (mG k₀).val.toNat = L.μ.period.toNat + k₀) (o : OutIn L) :
    fineWeight L t (lowLin L s t δ B₀ C₀ mP mG o)
      = (((s : ℤ) - ((inPos L o : ℤ) - δ) : ℤ) : CoordField (FineCoords L)) *
          lowLin L s t δ B₀ C₀ mP mG o := by
  unfold lowLin
  rw [map_add, map_sum, map_sum]
  have h1 : ∀ k₀ ∈ (lowPPositions L).erase s,
      fineWeight L t (fineA t L.μ.period.toNat s δ B₀ C₀ o (.inl (mP k₀)) *
        coordElt (lowPC k₀ : FineCoords L)) =
      (((s : ℤ) - ((inPos L o : ℤ) - δ) : ℤ) : CoordField (FineCoords L)) *
        (fineA t L.μ.period.toNat s δ B₀ C₀ o (.inl (mP k₀)) *
        coordElt (lowPC k₀ : FineCoords L)) := by
    intro k₀ hk
    rw [Derivation.leibniz, fineWeight_fineA (L := L) t L.μ.period.toNat s δ B₀ C₀ hD o,
      fineWeight_coordElt, if_pos (lowPC_mem_weightSet (hP hk))]
    have hi : (inPos L (.inl (mP k₀) : OutIn L) : ℤ) = L.μ.period.toNat + k₀ := by
      have := hmP k₀ hk
      exact_mod_cast this
    have hw : fineCoordWeight L t (lowPC k₀ : FineCoords L) = (k₀ : ℤ) - t := rfl
    rw [hi, hw]
    simp only [smul_eq_mul]
    push_cast
    ring
  have h2 : ∀ k₀ ∈ lowGPositions L t,
      fineWeight L t (fineA t L.μ.period.toNat s δ B₀ C₀ o (.inr (mG k₀)) *
        coordElt (lowGC k₀ : FineCoords L)) =
      (((s : ℤ) - ((inPos L o : ℤ) - δ) : ℤ) : CoordField (FineCoords L)) *
        (fineA t L.μ.period.toNat s δ B₀ C₀ o (.inr (mG k₀)) *
        coordElt (lowGC k₀ : FineCoords L)) := by
    intro k₀ hk
    rw [Derivation.leibniz, fineWeight_fineA (L := L) t L.μ.period.toNat s δ B₀ C₀ hD o,
      fineWeight_coordElt, if_pos (lowGC_mem_weightSet hk)]
    have hi : (inPos L (.inr (mG k₀) : OutIn L) : ℤ) = L.μ.period.toNat + k₀ := by
      have := hmG k₀ hk
      exact_mod_cast this
    have hw : fineCoordWeight L t (lowGC k₀ : FineCoords L) = (k₀ : ℤ) - t := rfl
    rw [hi, hw]
    simp only [smul_eq_mul]
    push_cast
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ← Finset.mul_sum, ← Finset.mul_sum,
    ← mul_add]

end SkewRibbonRecognition.Comparison
