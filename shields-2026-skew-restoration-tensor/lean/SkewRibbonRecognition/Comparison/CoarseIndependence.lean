-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/CoarseIndependence.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/CoarseIndependence.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/CoarseIndependence.lean (dependency closure of the cell admission)
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import SkewRibbonRecognition.Comparison.RationalField

/-!
# The coarse letters are independent over the fine field

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:finite-block`, `ph:stationary-packet`): "the positive
coarse letters are independent over the neutral fine field", the hypothesis `hind` of
`finite_block_of_keyed`.

The fine field is the rational coordinate field `CoordField ι₁` of a subset of the chart
coordinates, embedded in the chart field `CoordField ι` along an injection `f : ι₁ → ι`
(`coordMap`).  The remaining coordinates, those outside the range of `f`, are algebraically
independent over it (`algebraicIndependent_coordElt_compl`), for any algebra structure whose
algebra map sends each fine coordinate to its image.

* `algebraicIndependent_coordElt`: the coordinates are algebraically independent over `ℚ`.
* `coordMap`: the field map of a renaming of coordinates.
* `algebraicIndependent_coordElt_compl`: the coordinates outside the range are independent over
  the fine field.
* `partialField_coordMap`, `partialField_coordMap_compl`: the partial derivations of the chart
  field along a fine coordinate restrict to the fine partial derivations, and along a coordinate
  outside the range they kill the fine field.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open MvPolynomial

variable {ι ι₁ : Type*}

/-- The coordinates of the rational coordinate field are algebraically independent over `ℚ`. -/
theorem algebraicIndependent_coordElt :
    AlgebraicIndependent ℚ (coordElt : ι → CoordField ι) := by
  have := (MvPolynomial.algebraicIndependent_X ι ℚ).map'
    (f := IsScalarTower.toAlgHom ℚ (MvPolynomial ι ℚ) (CoordField ι))
    (IsFractionRing.injective (MvPolynomial ι ℚ) (CoordField ι))
  exact this

/-- The polynomial map of a renaming of coordinates, into the coordinate field. -/
noncomputable def coordPolyMap (f : ι₁ → ι) : MvPolynomial ι₁ ℚ →ₐ[ℚ] CoordField ι :=
  (IsScalarTower.toAlgHom ℚ (MvPolynomial ι ℚ) (CoordField ι)).comp (rename f)

theorem coordPolyMap_injective (f : ι₁ → ι) (hf : Function.Injective f) :
    Function.Injective (coordPolyMap f) :=
  (IsFractionRing.injective (MvPolynomial ι ℚ) (CoordField ι)).comp (rename_injective f hf)

/-- **The field map of an injective renaming of coordinates.** -/
noncomputable def coordMap (f : ι₁ → ι) (hf : Function.Injective f) :
    CoordField ι₁ →ₐ[ℚ] CoordField ι :=
  IsFractionRing.liftAlgHom (coordPolyMap_injective f hf)

theorem coordMap_coordElt (f : ι₁ → ι) (hf : Function.Injective f) (i : ι₁) :
    coordMap f hf (coordElt i) = coordElt (f i) := by
  unfold coordMap coordElt
  rw [IsFractionRing.coe_liftAlgHom, IsFractionRing.lift_algebraMap]
  simp [coordPolyMap]

/-- A ring map out of the coordinate polynomials is determined by the coordinates. -/
theorem ringHom_mvPolynomial_ext {K : Type*} [Field K] {φ ψ : MvPolynomial ι₁ ℚ →+* K}
    (h : ∀ i, φ (X i) = ψ (X i)) : φ = ψ :=
  MvPolynomial.ringHom_ext (fun q => by
    have := congrArg (fun g : ℚ →+* K => g q)
      (Subsingleton.elim (φ.comp MvPolynomial.C) (ψ.comp MvPolynomial.C))
    exact this) h

/-- **The coarse letters are independent over the fine field.**  For an injection `f : ι₁ → ι`
and an algebra structure of the chart field over the fine field `CoordField ι₁` sending each fine
coordinate `x_i` to `x_{f i}`, the coordinates outside the range of `f` are algebraically
independent over the fine field. -/
theorem algebraicIndependent_coordElt_compl (f : ι₁ → ι) [Algebra (CoordField ι₁) (CoordField ι)]
    (h : ∀ i, algebraMap (CoordField ι₁) (CoordField ι) (coordElt i) = coordElt (f i)) :
    AlgebraicIndependent (CoordField ι₁)
      (fun j : ↥(Set.range f)ᶜ => (coordElt (j : ι) : CoordField ι)) := by
  classical
  open scoped IntermediateField.algebraAdjoinAdjoin in
  · set S : Set (CoordField ι) := coordElt '' Set.range f
    set F' := IntermediateField.adjoin ℚ S
    have h1 : AlgebraicIndependent (Algebra.adjoin ℚ S)
        (fun j : ↥(Set.range f)ᶜ => (coordElt (j : ι) : CoordField ι)) :=
      algebraicIndependent_coordElt.adjoin_of_disjoint disjoint_compl_right
    have h2 : AlgebraicIndependent F'
        (fun j : ↥(Set.range f)ᶜ => (coordElt (j : ι) : CoordField ι)) :=
      IntermediateField.algebraicIndependent_adjoin_iff.mpr h1
    -- the fine field lands in `F'`
    have hmemX : ∀ i, coordElt (f i) ∈ F' := fun i =>
      IntermediateField.subset_adjoin ℚ S ⟨f i, ⟨i, rfl⟩, rfl⟩
    have hpoly : ∀ a : MvPolynomial ι₁ ℚ,
        algebraMap (CoordField ι₁) (CoordField ι) (algebraMap _ _ a) ∈ F' := by
      intro a
      let ψ : MvPolynomial ι₁ ℚ →ₐ[ℚ] F' := aeval fun i => ⟨coordElt (f i), hmemX i⟩
      have e : ((algebraMap (CoordField ι₁) (CoordField ι)).comp
          (algebraMap (MvPolynomial ι₁ ℚ) (CoordField ι₁)))
          = (F'.val.toRingHom.comp ψ.toRingHom) := by
        refine ringHom_mvPolynomial_ext fun i => ?_
        simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, ψ, aeval_X]
        exact h i
      have := congrArg (fun g => g a) e
      simp only [RingHom.coe_comp, Function.comp_apply] at this
      rw [this]
      exact (ψ a).2
    have hmem : ∀ y : CoordField ι₁, algebraMap (CoordField ι₁) (CoordField ι) y ∈ F' := by
      intro y
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial ι₁ ℚ) y
      rw [map_div₀]
      exact div_mem (hpoly a) (hpoly b)
    letI : Algebra (CoordField ι₁) F' :=
      ((algebraMap (CoordField ι₁) (CoordField ι)).codRestrict F'.toSubfield hmem).toAlgebra
    haveI : IsScalarTower (CoordField ι₁) F' (CoordField ι) :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact h2.restrictScalars (RingHom.injective _)

theorem coordMap_algebraMap (f : ι₁ → ι) (hf : Function.Injective f) (p : MvPolynomial ι₁ ℚ) :
    coordMap f hf (algebraMap (MvPolynomial ι₁ ℚ) (CoordField ι₁) p)
      = algebraMap (MvPolynomial ι ℚ) (CoordField ι) (rename f p) := by
  unfold coordMap
  rw [IsFractionRing.coe_liftAlgHom, IsFractionRing.lift_algebraMap]
  rfl

theorem pderiv_rename_compl (f : ι₁ → ι) (c : ι) (hc : c ∉ Set.range f)
    (p : MvPolynomial ι₁ ℚ) : MvPolynomial.pderiv c (rename f p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p j hp =>
    rw [map_mul, Derivation.leibniz, hp, rename_X, MvPolynomial.pderiv_X,
      Pi.single_eq_of_ne (fun h => hc ⟨j, h⟩)]
    simp

/-- **The partial derivation along a fine coordinate restricts to the fine field.** -/
theorem partialField_coordMap (f : ι₁ → ι) (hf : Function.Injective f) (i : ι₁)
    (x : CoordField ι₁) :
    partialField (f i) (coordMap f hf x) = coordMap f hf (partialField i x) := by
  letI : Algebra ℚ (CoordField ι) := OreLocalization.instAlgebra
  letI : Algebra ℚ (CoordField ι₁) := OreLocalization.instAlgebra
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial ι₁ ℚ) x
  rw [map_div₀, Derivation.leibniz_div, Derivation.leibniz_div, coordMap_algebraMap,
    coordMap_algebraMap, partialField_algebraMap, partialField_algebraMap, partialField_algebraMap,
    partialField_algebraMap, MvPolynomial.pderiv_rename hf, MvPolynomial.pderiv_rename hf]
  simp only [smul_eq_mul, map_mul, map_sub, map_pow, map_inv₀, coordMap_algebraMap]

/-- **The partial derivation along a coordinate outside the range kills the fine field.** -/
theorem partialField_coordMap_compl (f : ι₁ → ι) (hf : Function.Injective f) (c : ι)
    (hc : c ∉ Set.range f) (x : CoordField ι₁) :
    partialField c (coordMap f hf x) = 0 := by
  letI : Algebra ℚ (CoordField ι) := OreLocalization.instAlgebra
  letI : Algebra ℚ (CoordField ι₁) := OreLocalization.instAlgebra
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial ι₁ ℚ) x
  rw [map_div₀, Derivation.leibniz_div, coordMap_algebraMap, coordMap_algebraMap,
    partialField_algebraMap, partialField_algebraMap, pderiv_rename_compl f c hc,
    pderiv_rename_compl f c hc]
  simp

end SkewRibbonRecognition.Comparison
