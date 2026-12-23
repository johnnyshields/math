-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingStageC2Fine.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingStageC2Fine.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingStageC2Fine.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingStageC2Kind
import SkewRibbonRecognition.Comparison.LandingWholeFirst

/-!
# The coherent scaling and the pulses of the fine series

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:finite-block` ("Its coherent degree
makes its `P` part constant and its `G` part proportional to `R_0`"), on the fine series
`H = P'/G'` of an ordinary landing.

* `fineEuler`: the derivation `∑ x_c ∂_c` over the numerator coordinates, the infinitesimal coherent
  scaling.  `serDer_fineEuler_fineH`: it sends every letter of the fine alphabet to itself.
* `fineEuler_fineF`: the fine response is annihilated by it for a numerator input and fixed by it for
  a denominator input.
* `partialField_fineNeutralP_coeff`, `partialField_fineBaseG_coeff`: the partial derivatives of the
  coefficients of the numerator and denominator of the fine series.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial PowerSeries

attribute [local instance] Classical.propDecidable

/-- The algebra structure the partial derivations of the coordinate field are written against. -/
noncomputable local instance (priority := 2000) oreAlg {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

variable (L : LandingData)

section Euler

/-- The numerator coordinates: the low numerator coefficients at the missing rows and the outside
numerator coefficients. -/
noncomputable def eulerSet : Finset (FineCoords L) :=
  (lowPPositions L).image (fun k => (.inr (.inr (.inl k)) : FineCoords L)) ∪
    (Finset.univ : Finset (OutsideP L.μ.E L.μ.width)).image
      (fun p => (.inl (.inl p) : FineCoords L))

/-- The infinitesimal coherent scaling `∑_c x_c ∂_c` of the numerator coordinates. -/
noncomputable def fineEuler :
    Derivation ℚ (CoordField (FineCoords L)) (CoordField (FineCoords L)) :=
  ∑ c ∈ eulerSet L, coordElt c • partialField c

theorem fineEuler_apply (f : CoordField (FineCoords L)) :
    fineEuler L f = ∑ c ∈ eulerSet L, coordElt c * partialField c f := by
  simp [fineEuler]

theorem fineEuler_coordElt (c : FineCoords L) :
    fineEuler L (coordElt c) = if c ∈ eulerSet L then coordElt c else 0 := by
  rw [fineEuler_apply]
  simp only [partialField_coordElt, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' (eulerSet L) c (fun c' => coordElt c')]

end Euler

section Coeff

variable {L}

/-- The low numerator coordinate at the position `k`. -/
abbrev lowPC (k : ℕ) : FineCoords L := .inr (.inr (.inl k))

/-- The low denominator coordinate at the position `k`. -/
abbrev lowGC (k : ℕ) : FineCoords L := .inr (.inr (.inr k))

/-- The outside numerator coordinate. -/
abbrev outPC (p : OutsideP L.μ.E L.μ.width) : FineCoords L := .inl (.inl p)

/-- The outside denominator coordinate. -/
abbrev outGC (g : OutsideG L.μ.E L.μ.width) : FineCoords L := .inl (.inr g)

theorem coeff_fineNeutralP (n : ℕ) :
    (fineNeutralP L).coeff n
      = ∑ k ∈ lowPPositions L, (if n = k then coordElt (lowPC (L := L) k) else 0)
        + ∑ p : OutsideP L.μ.E L.μ.width, (if n = p.val.toNat then coordElt (outPC p) else 0) := by
  simp [fineNeutralP, lowPC, outPC]

theorem coeff_fineBaseG (t n : ℕ) :
    (fineBaseG L t).coeff n
      = (if n = t then 1 else 0)
        + ∑ k ∈ lowGPositions L t, (if n = k then coordElt (lowGC (L := L) k) else 0)
        + ∑ g : OutsideG L.μ.E L.μ.width, (if n = g.val.toNat then coordElt (outGC g) else 0) := by
  simp [fineBaseG, lowGC, outGC, Polynomial.coeff_X_pow]

theorem der_coeff_fineNeutralP (D : Derivation ℚ (CoordField (FineCoords L)) (CoordField (FineCoords L)))
    (n : ℕ) :
    D ((fineNeutralP L).coeff n)
      = ∑ k ∈ lowPPositions L, (if n = k then D (coordElt (lowPC (L := L) k)) else 0)
        + ∑ p : OutsideP L.μ.E L.μ.width, (if n = p.val.toNat then D (coordElt (outPC p)) else 0) := by
  rw [coeff_fineNeutralP, map_add, map_sum, map_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ => ?_ <;> split_ifs <;> simp

theorem der_coeff_fineBaseG (D : Derivation ℚ (CoordField (FineCoords L)) (CoordField (FineCoords L)))
    (t n : ℕ) :
    D ((fineBaseG L t).coeff n)
      = ∑ k ∈ lowGPositions L t, (if n = k then D (coordElt (lowGC (L := L) k)) else 0)
        + ∑ g : OutsideG L.μ.E L.μ.width, (if n = g.val.toNat then D (coordElt (outGC g)) else 0) := by
  rw [coeff_fineBaseG, map_add, map_add, map_sum, map_sum]
  have h1 : D (if n = t then (1 : CoordField (FineCoords L)) else 0) = 0 := by
    split_ifs
    · exact Derivation.map_one_eq_zero D
    · exact map_zero D
  rw [h1, zero_add]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ => ?_ <;> split_ifs <;> simp

end Coeff

section EulerH

variable {L}

theorem fineBaseGinv_mul (t : ℕ) :
    (fineBaseG L t : PowerSeries (CoordField (FineCoords L)))⁻¹
      * (fineBaseG L t : PowerSeries (CoordField (FineCoords L))) = 1 := by
  rw [mul_comm]; exact PowerSeries.mul_inv_cancel _ (constantCoeff_fineBaseG_ne_zero L t)

theorem lowPC_mem_eulerSet {k : ℕ} (hk : k ∈ lowPPositions L) : (lowPC k : FineCoords L) ∈ eulerSet L := by
  unfold eulerSet
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, hk, rfl⟩)

theorem outPC_mem_eulerSet (p : OutsideP L.μ.E L.μ.width) : (outPC p : FineCoords L) ∈ eulerSet L := by
  unfold eulerSet
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩)

theorem lowGC_not_mem_eulerSet (k : ℕ) : (lowGC k : FineCoords L) ∉ eulerSet L := by
  unfold eulerSet
  simp [lowGC]

theorem outGC_not_mem_eulerSet (g : OutsideG L.μ.E L.μ.width) : (outGC g : FineCoords L) ∉ eulerSet L := by
  unfold eulerSet
  simp [outGC]

theorem fineEuler_neutralP (n : ℕ) :
    fineEuler L ((fineNeutralP L).coeff n) = (fineNeutralP L).coeff n := by
  rw [der_coeff_fineNeutralP, coeff_fineNeutralP]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    split_ifs
    · rw [fineEuler_coordElt, if_pos (lowPC_mem_eulerSet hk)]
    · rfl
  · refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs
    · rw [fineEuler_coordElt, if_pos (outPC_mem_eulerSet p)]
    · rfl

theorem fineEuler_baseG (t n : ℕ) : fineEuler L ((fineBaseG L t).coeff n) = 0 := by
  rw [der_coeff_fineBaseG]
  have h1 : ∀ k : ℕ, fineEuler L (coordElt (lowGC (L := L) k)) = 0 := fun k => by
    rw [fineEuler_coordElt, if_neg (lowGC_not_mem_eulerSet k)]
  have h2 : ∀ g : OutsideG L.μ.E L.μ.width, fineEuler L (coordElt (outGC g)) = 0 := fun g => by
    rw [fineEuler_coordElt, if_neg (outGC_not_mem_eulerSet g)]
  simp [h1, h2]

/-- **The coherent scaling fixes every letter of the fine alphabet.** -/
theorem fineEuler_alphabet_fineH (t : ℕ) (m : ℤ) :
    fineEuler L (alphabet (fineH L t) m) = alphabet (fineH L t) m := by
  have hP : serDer (fineEuler L) (fineNeutralP L : PowerSeries (CoordField (FineCoords L)))
      = (fineNeutralP L : PowerSeries (CoordField (FineCoords L))) := by
    ext n; rw [coeff_serDer, Polynomial.coeff_coe, fineEuler_neutralP]
  have hG : serDer (fineEuler L) (fineBaseG L t : PowerSeries (CoordField (FineCoords L))) = 0 := by
    ext n; rw [coeff_serDer, Polynomial.coeff_coe, fineEuler_baseG, map_zero]
  have hGi := serDer_inv_of_serDer_eq_zero (fineEuler L) _ _ (fineBaseGinv_mul t) hG
  have hH : serDer (fineEuler L) (fineH L t) = fineH L t := by
    unfold fineH
    rw [Derivation.leibniz, hP, hGi]
    simp only [smul_zero, zero_add, smul_eq_mul]
    ring
  unfold alphabet
  split_ifs
  · rw [← coeff_serDer, hH]
  · exact map_zero _

end EulerH

section Cov

variable {L}

theorem partialField_fineEuler (j : FineCoords L) (f : CoordField (FineCoords L)) :
    partialField j (fineEuler L f)
      = fineEuler L (partialField j f) + (if j ∈ eulerSet L then partialField j f else 0) := by
  have key : ∀ c ∈ eulerSet L, partialField j (coordElt c * partialField c f)
      = coordElt c * partialField c (partialField j f)
        + (if j = c then partialField c f else 0) := by
    intro c _
    rw [Derivation.leibniz, partialField_coordElt, partialField_comm c j f]
    by_cases hjc : j = c
    · subst hjc; simp only [if_true, smul_eq_mul]; ring
    · simp only [hjc, if_false, smul_eq_mul]; ring
  rw [fineEuler_apply, fineEuler_apply, map_sum, Finset.sum_congr rfl key, Finset.sum_add_distrib,
    Finset.sum_ite_eq]

variable {k : ℕ}

/-- **The fine response has coherent degree `0` for a numerator input and `1` for a denominator
input.** -/
theorem fineEuler_fineF (t r : ℕ) (s δ : ℤ) (B₀ C₀ : Fin k → ℤ)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) r B₀ C₀).det) (n : ℤ) (o : OutIn L) :
    fineEuler L (fineF L t r s δ B₀ C₀ n o)
      = if inKind L o then 0 else fineF L t r s δ B₀ C₀ n o := by
  unfold fineF
  rw [der_coeffZ, serDer_kindF_euler (fineEuler L) _ (fineEuler_alphabet_fineH t) _ r s δ B₀ C₀ hD]
  cases hk : inKind L o <;> simp [coeffZ]

theorem inFine_mem_eulerSet_iff (j : OutIn L) : inFine L j ∈ eulerSet L ↔ inKind L j = true := by
  unfold eulerSet
  cases j <;> simp [inFine, inKind]

/-- **The first matrix has coherent degree `-1` on `PP`, `1` on `GG` and `0` on the mixed blocks.** -/
theorem fineEuler_fineA (t r : ℕ) (s δ : ℤ) (B₀ C₀ : Fin k → ℤ)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) r B₀ C₀).det) (o j : OutIn L) :
    fineEuler L (fineA t r s δ B₀ C₀ o j)
      = ((if inKind L o then 0 else 1) - (if inKind L j then 1 else 0))
          * fineA t r s δ B₀ C₀ o j := by
  have h := partialField_fineEuler (inFine L j) (fineF L t r s δ B₀ C₀ 1 o)
  have hm := inFine_mem_eulerSet_iff j
  simp only [fineEuler_fineF t r s δ B₀ C₀ hD, hm] at h
  unfold fineA
  cases ho : inKind L o <;> cases hj : inKind L j <;> simp [ho, hj] at h ⊢ <;>
    first
    | linear_combination (-1 : CoordField (FineCoords L)) * h
    | linear_combination h

end Cov

end SkewRibbonRecognition.Comparison
