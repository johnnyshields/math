-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/OrdPinChain.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/OrdPinChain.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/OrdPinChain.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.OrdPinAffine

/-!
# The chain rule for a homomorphism of coordinate fields

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`: for a ring homomorphism
`φ : CoordField ι₁ → CoordField ι₂` and a `ℚ`-derivation `D` of the target,
`D (φ f) = ∑_c φ(∂_c f) · D(φ x_c)`.  This is what turns the entry `∂_{g'} F₁` of the dual first
matrix into a derivative of `φ F₁` in the corresponding coordinate of `L`.

* `chain_poly`, `chain_rule`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgChain {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

open MvPolynomial

variable {ι₁ ι₂ : Type*}

theorem chain_poly (φ : CoordField ι₁ →+* CoordField ι₂) (D : Derivation ℚ (CoordField ι₂) (CoordField ι₂))
    (q : MvPolynomial ι₁ ℚ) :
    ∃ S : Finset ι₁, ∀ T : Finset ι₁, S ⊆ T →
      D (φ (algebraMap _ (CoordField ι₁) q)) =
        ∑ c ∈ T, φ (algebraMap _ (CoordField ι₁) (pderiv c q)) * D (φ (coordElt c)) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    refine ⟨∅, fun T _ => ?_⟩
    have h1 : φ (algebraMap (MvPolynomial ι₁ ℚ) (CoordField ι₁) (C a)) =
        algebraMap ℚ (CoordField ι₂) a := by
      have : algebraMap (MvPolynomial ι₁ ℚ) (CoordField ι₁) (C a) = (a : CoordField ι₁) := by
        rw [← eq_ratCast (algebraMap ℚ (CoordField ι₁)) a,
          IsScalarTower.algebraMap_apply ℚ (MvPolynomial ι₁ ℚ) (CoordField ι₁) a]
        rfl
      rw [this, map_ratCast]; exact (eq_ratCast (algebraMap ℚ (CoordField ι₂)) a).symm
    rw [h1, Derivation.map_algebraMap]
    simp
  | add p q hp hq =>
    obtain ⟨S1, h1⟩ := hp
    obtain ⟨S2, h2⟩ := hq
    refine ⟨S1 ∪ S2, fun T hT => ?_⟩
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    rw [h1 T ((Finset.subset_union_left).trans hT), h2 T ((Finset.subset_union_right).trans hT)]
  | mul_X p c hp =>
    obtain ⟨S1, h1'⟩ := hp
    refine ⟨insert c S1, fun T hT => ?_⟩
    have hcT : c ∈ T := hT (Finset.mem_insert_self _ _)
    have hS1 : S1 ⊆ T := (Finset.subset_insert _ _).trans hT
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, h1' T hS1, Derivation.leibniz]
    simp only [pderiv_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib]
    have h1 : ∑ x ∈ T, φ (algebraMap (MvPolynomial ι₁ ℚ) (CoordField ι₁) p) *
        φ (algebraMap (MvPolynomial ι₁ ℚ) (CoordField ι₁) (pderiv x (X c : MvPolynomial ι₁ ℚ))) * D (φ (coordElt x)) =
        φ (algebraMap (MvPolynomial ι₁ ℚ) (CoordField ι₁) p) *
          D (φ (algebraMap (MvPolynomial ι₁ ℚ) (CoordField ι₁) (X c))) := by
      rw [Finset.sum_eq_single_of_mem c hcT]
      · rw [pderiv_X]; simp [coordElt]
      · intro x _ hx
        have : (pderiv x (X c : MvPolynomial ι₁ ℚ)) = 0 := by
          rw [pderiv_X]; exact Pi.single_eq_of_ne (Ne.symm hx) _
        simp [this]
    rw [h1, Finset.mul_sum]
    have h2 : ∀ x, φ (algebraMap (MvPolynomial ι₁ ℚ) (CoordField ι₁) (X c)) *
        (φ (algebraMap (MvPolynomial ι₁ ℚ) (CoordField ι₁) (pderiv x p)) * D (φ (coordElt x))) =
        φ (algebraMap (MvPolynomial ι₁ ℚ) (CoordField ι₁) (X c)) *
          φ (algebraMap (MvPolynomial ι₁ ℚ) (CoordField ι₁) (pderiv x p)) * D (φ (coordElt x)) :=
      fun x => by ring
    simp only [h2]

/-- **The chain rule.** -/
theorem chain_rule (φ : CoordField ι₁ →+* CoordField ι₂)
    (D : Derivation ℚ (CoordField ι₂) (CoordField ι₂)) (f : CoordField ι₁) :
    ∃ S : Finset ι₁, ∀ T : Finset ι₁, S ⊆ T →
      D (φ f) = ∑ c ∈ T, φ (partialField c f) * D (φ (coordElt c)) := by
  obtain ⟨a, b, hb, hf⟩ := IsFractionRing.div_surjective (A := MvPolynomial ι₁ ℚ) f
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  set al := algebraMap (MvPolynomial ι₁ ℚ) (CoordField ι₁) with hal
  have hbne : al b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hb0
  have hfb : f * al b = al a := by rw [← hf]; field_simp
  have hφb : φ (al b) ≠ 0 := by
    intro h; exact hbne (by simpa using (map_eq_zero_iff φ φ.injective).1 h)
  have key : ∀ c, partialField c f * al b + f * al (pderiv c b) = al (pderiv c a) := by
    intro c
    have := congrArg (partialField c) hfb
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, partialField_algebraMap,
      partialField_algebraMap] at this
    linear_combination this
  obtain ⟨Sa, ha⟩ := chain_poly φ D a
  obtain ⟨Sb, hb'⟩ := chain_poly φ D b
  refine ⟨Sa ∪ Sb, fun T hT => ?_⟩
  have h1 := congrArg D (congrArg φ hfb)
  rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ha T ((Finset.subset_union_left).trans hT), hb' T ((Finset.subset_union_right).trans hT)] at h1
  apply mul_right_cancel₀ hφb
  have hs : ∀ c, φ (partialField c f) * φ (al b) = φ (al (pderiv c a)) - φ f * φ (al (pderiv c b)) := by
    intro c
    rw [← map_mul, ← map_mul, ← map_sub]
    exact congrArg φ (by linear_combination key c)
  rw [Finset.sum_mul]
  have : ∀ c, φ (partialField c f) * D (φ (coordElt c)) * φ (al b) =
      (φ (al (pderiv c a)) - φ f * φ (al (pderiv c b))) * D (φ (coordElt c)) := by
    intro c; rw [← hs c]; ring
  simp only [this, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  linear_combination h1

end SkewRibbonRecognition.Comparison
