-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/TriangularResidue.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/TriangularResidue.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/TriangularResidue.lean (dependency closure of the cell admission)
import SkewPeriodComparison.CandidateHighQuotient
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Multiplicity

/-!
# Triangular coordinates and residues

The lower generators are treated as coefficients, as in the relative probe congruence.
Adjoining the nonpivot high generators gives actual coordinates, not an extra
surjectivity hypothesis. Quotienting and taking fractions gives `lem:triangular-residue`.
-/

noncomputable section

namespace SkewPeriodComparison.TriangularResidue

open MvPolynomial SkewGluing SkewMarkedFactor SkewRibbonPeriod

private theorem aeval_agree {ι K S : Type*} [CommRing K] [CommRing S] [Algebra K S]
    {f g : MvPolynomial ι K →ₐ[K] S} {s : Set ι}
    (h : ∀ i ∈ s, f (X i) = g (X i)) {P : MvPolynomial ι K} (hP : P ∈ supported K s) :
    f P = g P := by
  have hle : supported K s ≤ AlgHom.equalizer f g := by
    rw [supported_eq_adjoin_X]
    apply Algebra.adjoin_le
    rintro _ ⟨i, hi, rfl⟩
    exact h i hi
  exact hle hP

section Affine

variable {ι K : Type*} [Preorder ι] [Field K]

/-- An affine triangular map in all coordinates is inverted by solving in index order. -/
private def affineEquiv (wf : WellFounded (α := ι) (· < ·))
    (a : ι → K) (d : ι → MvPolynomial ι K) (ha : ∀ j, a j ≠ 0)
    (hd : ∀ j, d j ∈ supported K {i | i < j}) : MvPolynomial ι K ≃ₐ[K] MvPolynomial ι K := by
  classical
  let E (j : ι) (x : ∀ i, i < j → MvPolynomial ι K) (i : ι) : MvPolynomial ι K :=
    if h : i < j then x i h else 0
  let F (j : ι) (x : ∀ i, i < j → MvPolynomial ι K) : MvPolynomial ι K :=
    C ((a j)⁻¹) * (X j - aeval (E j x) (d j))
  let x := wf.fix F
  let f : MvPolynomial ι K →ₐ[K] MvPolynomial ι K := aeval fun j => C (a j) * X j + d j
  let g : MvPolynomial ι K →ₐ[K] MvPolynomial ι K := aeval x
  have hx (j : ι) : x j = C (a j)⁻¹ * (X j - g (d j)) := by
    have he : aeval (E j (fun i _ => x i)) (d j) = g (d j) := by
      apply aeval_agree _ (hd j)
      intro i hi
      change i < j at hi
      simp only [g, E, aeval_X, dite_eq_left hi]
    have hfix : x j = F j (fun i _ => x i) := WellFounded.fix_eq wf F j
    change x j = C ((a j)⁻¹) * (X j - aeval (E j (fun i _ => x i)) (d j)) at hfix
    rwa [he] at hfix
  have hfX (j : ι) : f (X j) = C (a j) * X j + d j := aeval_X _ _
  have hgX (j : ι) : g (X j) = x j := aeval_X _ _
  have hm (j : ι) : (C (a j) : MvPolynomial ι K) * C (a j)⁻¹ = 1 := by
    rw [← C_mul, mul_inv_cancel₀ (ha j), C_1]
  have hleft : g.comp f = AlgHom.id K _ := by
    apply algHom_ext
    intro j
    rw [AlgHom.comp_apply, AlgHom.id_apply, hfX, map_add, map_mul, algHom_C,
      MvPolynomial.algebraMap_eq, hgX, hx j, ← mul_assoc, hm, one_mul, sub_add_cancel]
  have hinv (j : ι) : f (x j) = X j := by
    induction j using wf.induction with
    | _ j ih =>
      have he : f (g (d j)) = d j := by
        apply aeval_agree (f := f.comp g) (g := AlgHom.id K _) _ (hd j)
        intro i hi
        exact (congrArg f (hgX i)).trans (ih i hi)
      rw [hx j, map_mul, algHom_C, MvPolynomial.algebraMap_eq, map_sub, he, hfX,
        add_sub_cancel_right, ← mul_assoc, mul_comm (C ((a j)⁻¹)), hm, one_mul]
  have hright : f.comp g = AlgHom.id K _ := by
    apply algHom_ext
    intro j
    rw [AlgHom.comp_apply, AlgHom.id_apply, hgX, hinv]
  exact AlgEquiv.ofAlgHom f g hright hleft

private theorem affineEquiv_X (wf : WellFounded (α := ι) (· < ·))
    (a : ι → K) (d : ι → MvPolynomial ι K) (ha : ∀ j, a j ≠ 0)
    (hd : ∀ j, d j ∈ supported K {i | i < j}) (j : ι) :
    affineEquiv wf a d ha hd (X j) = C (a j) * X j + d j := aeval_X _ _

end Affine

section Coordinates

variable {ι K : Type*} [Field K]

/-- The original coordinates not used as pivots. -/
abbrev Nonpivot (v : ℕ+ → ι) := {i : ι // i ∉ Set.range v}

private def pivotIndex (v : ℕ+ → ι) (hv : Function.Injective v) : Nonpivot v ⊕ ℕ+ ≃ ι := by
  classical
  exact ((Equiv.sumComm _ _).trans ((Equiv.ofInjective v hv).sumCongr (Equiv.refl _))).trans
    (Equiv.Set.sumCompl (Set.range v))

private theorem pivotIndex_inl {v : ℕ+ → ι} (hv : Function.Injective v) (z : Nonpivot v) :
    pivotIndex v hv (Sum.inl z) = z := rfl

private theorem pivotIndex_inr {v : ℕ+ → ι} (hv : Function.Injective v) (j : ℕ+) :
    pivotIndex v hv (Sum.inr j) = v j := rfl

open Classical in
private def pivotCoefficient (v : ℕ+ → ι) (a : ℕ+ → K) (i : ι) : K :=
  if h : i ∈ Set.range v then a h.choose else 1

open Classical in
private def pivotRemainder (v : ℕ+ → ι) (d : ℕ+ → MvPolynomial ι K) (i : ι) :
    MvPolynomial ι K := if h : i ∈ Set.range v then d h.choose else 0

variable [Preorder ι]

/-- Independent coordinates consisting of the supplied triangular images and every nonpivot. -/
def coordinateEquiv (wf : WellFounded (α := ι) (· < ·)) (v : ℕ+ → ι) (hv : Function.Injective v)
    (a : ℕ+ → K) (d : ℕ+ → MvPolynomial ι K) (ha : ∀ j, a j ≠ 0)
    (hd : ∀ j, d j ∈ supported K {i | i < v j}) :
    MvPolynomial (Nonpivot v ⊕ ℕ+) K ≃ₐ[K] MvPolynomial ι K := by
  classical
  refine (renameEquiv K (pivotIndex v hv)).trans
    (affineEquiv wf (pivotCoefficient v a) (pivotRemainder v d) ?_ ?_)
  · intro i
    by_cases h : i ∈ Set.range v
    · simpa only [pivotCoefficient, dite_eq_left h] using ha h.choose
    · simp [pivotCoefficient, h]
  · intro i
    by_cases h : i ∈ Set.range v
    · simpa only [pivotRemainder, dite_eq_left h, h.choose_spec] using hd h.choose
    · simp [pivotRemainder, h]

theorem coordinateEquiv_X_pivot (wf : WellFounded (α := ι) (· < ·)) (v : ℕ+ → ι)
    (hv : Function.Injective v) (a : ℕ+ → K) (d : ℕ+ → MvPolynomial ι K)
    (ha : ∀ j, a j ≠ 0) (hd : ∀ j, d j ∈ supported K {i | i < v j}) (j : ℕ+) :
    coordinateEquiv wf v hv a d ha hd (X (Sum.inr j)) = C (a j) * X (v j) + d j := by
  classical
  have h : v j ∈ Set.range v := ⟨j, rfl⟩
  have hh : h.choose = j := hv h.choose_spec
  simp [coordinateEquiv, pivotIndex_inr, affineEquiv_X, pivotCoefficient, pivotRemainder, h, hh]

theorem coordinateEquiv_X_nonpivot (wf : WellFounded (α := ι) (· < ·)) (v : ℕ+ → ι)
    (hv : Function.Injective v) (a : ℕ+ → K) (d : ℕ+ → MvPolynomial ι K)
    (ha : ∀ j, a j ≠ 0) (hd : ∀ j, d j ∈ supported K {i | i < v j}) (z : Nonpivot v) :
    coordinateEquiv wf v hv a d ha hd (X (Sum.inl z)) = X z.val := by
  classical
  simp [coordinateEquiv, pivotIndex_inl, affineEquiv_X, pivotCoefficient, pivotRemainder,
    z.property]

private theorem exists_coordinateEquiv (wf : WellFounded (α := ι) (· < ·)) (v : ℕ+ → ι)
    (hv : Function.Injective v) (a : ℕ+ → K) (d : ℕ+ → MvPolynomial ι K)
    (ha : ∀ j, a j ≠ 0) (hd : ∀ j, d j ∈ supported K {i | i < v j}) :
    ∃ e : MvPolynomial (Nonpivot v ⊕ ℕ+) K ≃ₐ[K] MvPolynomial ι K,
      (∀ j, e (X (Sum.inr j)) = C (a j) * X (v j) + d j) ∧
      ∀ z : Nonpivot v, e (X (Sum.inl z)) = X z.val :=
  ⟨coordinateEquiv wf v hv a d ha hd, coordinateEquiv_X_pivot wf v hv a d ha hd,
    coordinateEquiv_X_nonpivot wf v hv a d ha hd⟩

end Coordinates

section Fractions

variable {A K σ : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K]
  [IsFractionRing A K]

/-- Taking fractions commutes with replacing the coefficients of a polynomial ring by fractions.
The equivalence is induced by mapping the coefficients into the fraction field. -/
private def polynomialFractionEquiv :
    FractionRing (MvPolynomial σ A) ≃+* FractionRing (MvPolynomial σ K) := by
  let j := MvPolynomial.map (σ := σ) (algebraMap A K)
  let k := algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))
  have hj : Function.Injective j := MvPolynomial.map_injective _ (IsFractionRing.injective A K)
  have hk : Function.Injective k := IsFractionRing.injective _ _
  have hkj : Function.Injective (k.comp j) := hk.comp hj
  let g : FractionRing (MvPolynomial σ A) →+* FractionRing (MvPolynomial σ K) :=
    IsFractionRing.lift (g := k.comp j) hkj
  have hmap (P : MvPolynomial σ A) : g (algebraMap _ _ P) = k (j P) :=
    IsFractionRing.lift_algebraMap (K := FractionRing (MvPolynomial σ A)) hkj P
  have hconst (b : K) : k (C b) ∈ g.fieldRange := by
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective A b
    have hx : k (C (algebraMap A K x)) ∈ g.fieldRange :=
      ⟨_, by simpa only [j, map_C] using hmap (C x)⟩
    have hy' : k (C (algebraMap A K y)) ∈ g.fieldRange :=
      ⟨_, by simpa only [j, map_C] using hmap (C y)⟩
    have hn : algebraMap A K y ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy
    have hd : k (C (algebraMap A K y)) ≠ 0 := (map_ne_zero_iff k hk).mpr (C_ne_zero.mpr hn)
    rw [show k (C (algebraMap A K x / algebraMap A K y)) =
        k (C (algebraMap A K x)) / k (C (algebraMap A K y)) from by
      apply (eq_div_iff hd).mpr
      rw [← map_mul, ← C_mul, div_mul_cancel₀ _ hn]]
    exact g.fieldRange.div_mem hx hy'
  have hpoly (P : MvPolynomial σ K) : k P ∈ g.fieldRange := by
    induction P using MvPolynomial.induction_on with
    | C b => exact hconst b
    | add P Q hP hQ => rw [map_add]; exact g.fieldRange.add_mem hP hQ
    | mul_X P i hP =>
      rw [map_mul]
      refine g.fieldRange.mul_mem hP ?_
      exact ⟨_, by simpa only [j, map_X] using hmap (X i)⟩
  refine RingEquiv.ofBijective g ⟨g.injective, fun z => ?_⟩
  obtain ⟨P, Q, _, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial σ K) z
  exact g.fieldRange.div_mem (hpoly P) (hpoly Q)

private theorem polynomialFractionEquiv_algebraMap (P : MvPolynomial σ A) :
    (polynomialFractionEquiv : FractionRing (MvPolynomial σ A) ≃+*
      FractionRing (MvPolynomial σ K)) (algebraMap _ _ P) =
        algebraMap _ _ (map (algebraMap A K) P) := by
  exact IsFractionRing.lift_algebraMap (K := FractionRing (MvPolynomial σ A))
    (g := (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))).comp
      (map (algebraMap A K)))
    ((IsFractionRing.injective (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))).comp
      (MvPolynomial.map_injective _ (IsFractionRing.injective A K))) P

end Fractions

section Residue

variable {Z K B : Type*} [Field K] [CommRing B] [Algebra K B]

/-- The ideal generated by one element, used for both residue rings. -/
abbrev principal {R : Type*} [CommRing R] (x : R) : Ideal R := Ideal.span ({x} : Set R)

private def quotientLocalizationFractionEquiv {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (M : Submonoid R) [IsLocalization M S] (I : Ideal R) [I.IsPrime]
    (hJ : (I.map (algebraMap R S)).IsPrime) :
    FractionRing (R ⧸ I) ≃+* FractionRing (S ⧸ I.map (algebraMap R S)) := by
  let J := I.map (algebraMap R S)
  letI : J.IsPrime := hJ
  have hdis : Disjoint (M : Set R) (I : Set R) := by
    rw [Set.disjoint_left]
    intro m hm hmI
    exact hJ.ne_top (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hmI)
      (IsLocalization.map_units S ⟨m, hm⟩))
  have hI : J.comap (algebraMap R S) = I :=
    IsLocalization.under_map_of_isPrime_disjoint M S ‹I.IsPrime› hdis
  let j : (R ⧸ I) →+* (S ⧸ J) := Ideal.quotientMap J (algebraMap R S) Ideal.le_comap_map
  have hj : Function.Injective j := Ideal.quotientMap_injective' hI.le
  let k := algebraMap (S ⧸ J) (FractionRing (S ⧸ J))
  have hk : Function.Injective k := IsFractionRing.injective _ _
  have hkj : Function.Injective (k.comp j) := hk.comp hj
  let g : FractionRing (R ⧸ I) →+* FractionRing (S ⧸ J) :=
    IsFractionRing.lift (g := k.comp j) hkj
  let f := k.comp (Ideal.Quotient.mk J)
  have hf (x : R) : f (algebraMap R S x) ∈ g.fieldRange :=
    ⟨algebraMap _ _ (Ideal.Quotient.mk I x),
      IsFractionRing.lift_algebraMap (K := FractionRing (R ⧸ I)) hkj _⟩
  have hS (x : S) : f x ∈ g.fieldRange := by
    obtain ⟨⟨a, m⟩, he⟩ := IsLocalization.surj M x
    have hprod : f x * f (algebraMap R S m) = f (algebraMap R S a) := by
      rw [← map_mul, he]
    have hnonzero : f (algebraMap R S m) ≠ 0 :=
      ((IsLocalization.map_units S m).map f).ne_zero
    rw [(eq_div_iff hnonzero).mpr hprod]
    exact g.fieldRange.div_mem (hf a) (hf m)
  refine RingEquiv.ofBijective g ⟨g.injective, fun z => ?_⟩
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (S ⧸ J) z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact g.fieldRange.div_mem (hS a) (hS b)

/-- Quotienting by a constant polynomial quotients the coefficient ring. -/
private def quotientConstantEquiv {A : Type*} [CommRing A] (p : A) :
    MvPolynomial Z A ⧸ principal (C p : MvPolynomial Z A) ≃+* MvPolynomial Z (A ⧸ principal p) := by
  let f := MvPolynomial.map (σ := Z) (Ideal.Quotient.mk (principal p))
  have hf (a : A) : Ideal.Quotient.mk (principal p) a = 0 ↔ p ∣ a := by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have hk : principal (C p : MvPolynomial Z A) = RingHom.ker f := by
    ext P
    rw [Ideal.mem_span_singleton, RingHom.mem_ker]
    exact C_dvd_iff_map_hom_eq_zero _ p hf P
  exact (Ideal.quotEquivOfEq hk).trans
    (RingHom.quotientKerEquivOfSurjective
      (MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective))

private theorem sum_rename_outer (P : MvPolynomial ℕ+ K) :
    sumAlgEquiv K Z ℕ+ (rename Sum.inr P) = C P := by
  have he := DFunLike.congr_fun (sumAlgEquiv_comp_rename_inr (R := K) (S₁ := Z) (S₂ := ℕ+)) P
  exact he

private theorem unit_mul_span (a : K) (ha : a ≠ 0) (f : B) :
    principal (algebraMap K B a * f) = principal f := by
  unfold principal
  rw [← Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_eq_top.mpr ((IsUnit.mk0 a ha).map (algebraMap K B)), Ideal.top_mul]

/-- In the actual coordinates, quotienting by the image prime leaves the extra variables free. -/
def residueRingEquiv (e : MvPolynomial (Z ⊕ ℕ+) K ≃ₐ[K] B)
    (π : MvPolynomial ℕ+ K) (ξ : B) {u : K} (hu : u ≠ 0)
    (hξ : e (rename Sum.inr π) = algebraMap K B u * ξ) :
    B ⧸ principal ξ ≃+* MvPolynomial Z (MvPolynomial ℕ+ K ⧸ principal π) := by
  let p := rename (R := K) (Sum.inr : ℕ+ → Z ⊕ ℕ+) π
  have h₁ : principal ξ = (principal p).map (e.toRingEquiv : _ →+* _) := by
    rw [Ideal.map_span, Set.image_singleton]
    change principal ξ = principal (e p)
    rw [hξ, unit_mul_span u hu ξ]
  let s := sumAlgEquiv K Z ℕ+
  have h₂ : principal (C π : MvPolynomial Z (MvPolynomial ℕ+ K)) =
      (principal p).map (s.toRingEquiv : _ →+* _) := by
    rw [Ideal.map_span, Set.image_singleton]
    change _ = principal (s p)
    rw [sum_rename_outer]
  exact ((Ideal.quotientEquiv _ _ e.toRingEquiv h₁).symm.trans
    (Ideal.quotientEquiv _ _ s.toRingEquiv h₂)).trans (quotientConstantEquiv π)

theorem residueRingEquiv_mk (e : MvPolynomial (Z ⊕ ℕ+) K ≃ₐ[K] B)
    (π : MvPolynomial ℕ+ K) (ξ : B) {u : K} (hu : u ≠ 0)
    (hξ : e (rename Sum.inr π) = algebraMap K B u * ξ)
    (P : MvPolynomial (Z ⊕ ℕ+) K) :
    residueRingEquiv e π ξ hu hξ (Ideal.Quotient.mk _ (e P)) =
      map (Ideal.Quotient.mk (principal π)) (sumAlgEquiv K Z ℕ+ P) := by
  change residueRingEquiv e π ξ hu hξ (Ideal.Quotient.mk _ (e.toRingEquiv P)) = _
  rw [residueRingEquiv, RingEquiv.trans_apply, RingEquiv.trans_apply,
    Ideal.quotientEquiv_symm_mk, RingEquiv.symm_apply_apply, Ideal.quotientEquiv_mk]
  simp only [quotientConstantEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]
  rfl

theorem residueRingEquiv_outer (e : MvPolynomial (Z ⊕ ℕ+) K ≃ₐ[K] B)
    (π : MvPolynomial ℕ+ K) (ξ : B) {u : K} (hu : u ≠ 0)
    (hξ : e (rename Sum.inr π) = algebraMap K B u * ξ) (P : MvPolynomial ℕ+ K) :
    residueRingEquiv e π ξ hu hξ (Ideal.Quotient.mk _ (e (rename Sum.inr P))) =
      C (Ideal.Quotient.mk (principal π) P) := by
  rw [residueRingEquiv_mk, sum_rename_outer, map_C]

/-- The residue field is rational in the nonpivot coordinates over the outer residue field.
No surjectivity of the outer substitution is needed. -/
def residueFractionEquiv (e : MvPolynomial (Z ⊕ ℕ+) K ≃ₐ[K] B)
    (π : MvPolynomial ℕ+ K) (ξ : B) {u : K} (hu : u ≠ 0)
    (hξ : e (rename Sum.inr π) = algebraMap K B u * ξ)
    [IsDomain (MvPolynomial ℕ+ K ⧸ principal π)] :
    FractionRing (B ⧸ principal ξ) ≃+*
      FractionRing (MvPolynomial Z (FractionRing (MvPolynomial ℕ+ K ⧸ principal π))) :=
  (IsFractionRing.ringEquivOfRingEquiv (residueRingEquiv e π ξ hu hξ)).trans
    (polynomialFractionEquiv (A := MvPolynomial ℕ+ K ⧸ principal π)
      (K := FractionRing (MvPolynomial ℕ+ K ⧸ principal π)))

theorem residueFractionEquiv_algebraMap (e : MvPolynomial (Z ⊕ ℕ+) K ≃ₐ[K] B)
    (π : MvPolynomial ℕ+ K) (ξ : B) {u : K} (hu : u ≠ 0)
    (hξ : e (rename Sum.inr π) = algebraMap K B u * ξ)
    [IsDomain (MvPolynomial ℕ+ K ⧸ principal π)] (P : B ⧸ principal ξ) :
    residueFractionEquiv e π ξ hu hξ (algebraMap _ _ P) =
      algebraMap _ _ (map (algebraMap (MvPolynomial ℕ+ K ⧸ principal π)
        (FractionRing (MvPolynomial ℕ+ K ⧸ principal π))) (residueRingEquiv e π ξ hu hξ P)) := by
  rw [residueFractionEquiv, RingEquiv.trans_apply, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  exact polynomialFractionEquiv_algebraMap _

private theorem rename_inr_dvd {P Q : MvPolynomial ℕ+ K} :
    rename (R := K) (Sum.inr : ℕ+ → Z ⊕ ℕ+) P ∣ rename Sum.inr Q ↔ P ∣ Q := by
  let s : MvPolynomial (Z ⊕ ℕ+) K →ₐ[K] MvPolynomial ℕ+ K := aeval (Sum.elim (fun _ => 0) X)
  have hs : s.comp (rename Sum.inr) = AlgHom.id K _ := by
    apply algHom_ext
    intro j
    simp [s]
  refine ⟨fun h => ?_, map_dvd (rename Sum.inr)⟩
  have he := map_dvd s h
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, hs] at he
  exact he

/-- Order preservation in its divisibility form, including zero and all prime powers. -/
theorem pow_dvd_coordinates_iff (e : MvPolynomial (Z ⊕ ℕ+) K ≃ₐ[K] B)
    {π P : MvPolynomial ℕ+ K} {ξ : B} {u : K} (hu : u ≠ 0)
    (hξ : e (rename Sum.inr π) = algebraMap K B u * ξ) (n : ℕ) :
    ξ ^ n ∣ e (rename Sum.inr P) ↔ π ^ n ∣ P := by
  have he : e (rename Sum.inr (π ^ n)) = algebraMap K B (u ^ n) * ξ ^ n := by
    rw [map_pow, map_pow, hξ, mul_pow, map_pow]
  have hu' : IsUnit (algebraMap K B (u ^ n)) := (IsUnit.mk0 _ (pow_ne_zero n hu)).map _
  rw [← hu'.mul_left_dvd, ← he]
  refine Iff.trans ⟨fun h => ?_, map_dvd e⟩ rename_inr_dvd
  simpa using map_dvd e.symm h

/-- The extended multiplicities agree; subtracting those for a numerator and a denominator
therefore preserves the order of a nonzero rational element. -/
theorem emultiplicity_coordinates (e : MvPolynomial (Z ⊕ ℕ+) K ≃ₐ[K] B)
    {π P : MvPolynomial ℕ+ K} {ξ : B} {u : K} (hu : u ≠ 0)
    (hξ : e (rename Sum.inr π) = algebraMap K B u * ξ) :
    emultiplicity ξ (e (rename Sum.inr P)) = emultiplicity π P := by
  apply ENat.eq_of_forall_natCast_le_iff
  intro n
  rw [← pow_dvd_iff_le_emultiplicity, ← pow_dvd_iff_le_emultiplicity]
  exact pow_dvd_coordinates_iff e hu hξ n

/-- The integer order of a quotient is the difference of the two multiplicities. -/
theorem fraction_order_coordinates (e : MvPolynomial (Z ⊕ ℕ+) K ≃ₐ[K] B)
    {π P Q : MvPolynomial ℕ+ K} {ξ : B} {u : K} (hu : u ≠ 0)
    (hξ : e (rename Sum.inr π) = algebraMap K B u * ξ) :
    (multiplicity ξ (e (rename Sum.inr P)) : ℤ) - multiplicity ξ (e (rename Sum.inr Q)) =
      (multiplicity π P : ℤ) - multiplicity π Q := by
  rw [multiplicity_eq_of_emultiplicity_eq (emultiplicity_coordinates (P := P) e hu hξ),
    multiplicity_eq_of_emultiplicity_eq (emultiplicity_coordinates (P := Q) e hu hξ)]

end Residue

section Grading

variable {Z K B : Type*} [Field K] [CommRing B] [Algebra K B]

private theorem aeval_scaled_weight {S : Type*} [CommRing S] [Algebra K S]
    {P : MvPolynomial ℕ+ K} {n : ℕ} (hP : P.IsWeightedHomogeneous degWeight n)
    (u : S) (y : ℕ+ → S) :
    aeval (fun j : ℕ+ => u ^ (j : ℕ) * y j) P = u ^ n * aeval y P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have he := hP (mem_support_iff.mp hd)
  rw [aeval_monomial, aeval_monomial]
  simp only [Finsupp.prod, mul_pow, ← pow_mul, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [← he]
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, degWeight]
  rw [show (∑ j ∈ d.support, (j : ℕ) * d j) = ∑ j ∈ d.support, d j * (j : ℕ) by
    exact Finset.sum_congr rfl fun j _ => Nat.mul_comm _ _]
  ring

/-- The rational grading on a residue field scales the outer generators and fixes every
nonpivot and the lower coefficient field. At `T = 1` the polynomial substitution is the
original inclusion, so it extends to all fractions. -/
theorem residue_scaling (e : MvPolynomial (Z ⊕ ℕ+) K ≃ₐ[K] B)
    {π : MvPolynomial ℕ+ K} {n : ℕ} (hπ : π.IsWeightedHomogeneous degWeight n)
    {ξ : B} {u : K} (hu : u ≠ 0)
    (hξ : e (rename Sum.inr π) = algebraMap K B u * ξ)
    [IsDomain (B ⧸ principal ξ)] :
    let D := B ⧸ principal ξ
    let L := FractionRing D
    let val := (algebraMap D L).comp (Ideal.Quotient.mk (principal ξ))
    ∃ Γ : L →+* RatFunc L,
      (∀ k : K, Γ (val (algebraMap K B k)) = RatFunc.C (val (algebraMap K B k))) ∧
      (∀ z : Z, Γ (val (e (X (Sum.inl z)))) = RatFunc.C (val (e (X (Sum.inl z))))) ∧
      ∀ j : ℕ+, Γ (val (e (X (Sum.inr j)))) =
        RatFunc.X ^ (j : ℕ) * RatFunc.C (val (e (X (Sum.inr j)))) := by
  let D := B ⧸ principal ξ
  let L := FractionRing D
  let q : B →ₐ[K] D := Ideal.Quotient.mkₐ K (principal ξ)
  let i : D →ₐ[K] L := IsScalarTower.toAlgHom K D L
  let val : B →ₐ[K] L := i.comp q
  let c : L →ₐ[K] Polynomial L := IsScalarTower.toAlgHom K L _
  let evOne : Polynomial L →ₐ[K] L := (Polynomial.aeval (1 : L)).restrictScalars K
  let scaled : MvPolynomial (Z ⊕ ℕ+) K →ₐ[K] Polynomial L :=
    aeval (Sum.elim (fun z => c (val (e (X (Sum.inl z)))))
      (fun j => Polynomial.X ^ (j : ℕ) * c (val (e (X (Sum.inr j))))))
  have heval : evOne.comp scaled = val.comp e.toAlgHom := by
    apply algHom_ext
    intro z
    cases z <;> simp [scaled, evOne, c]
  have hzero : val ξ = 0 := by
    have hq : q ξ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self ξ)
    exact (congrArg i hq).trans (map_zero i)
  have hπzero : scaled (rename Sum.inr π) = 0 := by
    let r : MvPolynomial ℕ+ K →ₐ[K] MvPolynomial (Z ⊕ ℕ+) K := rename Sum.inr
    let y (j : ℕ+) := c (val (e (X (Sum.inr j))))
    have hs : scaled.comp r = aeval (fun j : ℕ+ => Polynomial.X ^ (j : ℕ) * y j) := by
      apply algHom_ext
      intro j
      simp [scaled, r, y]
    have hy : aeval y = c.comp (val.comp (e.toAlgHom.comp r)) := by
      apply algHom_ext
      intro j
      simp [r, y]
    change (scaled.comp r) π = 0
    rw [hs, aeval_scaled_weight hπ, hy]
    change Polynomial.X ^ n * c (val (e (rename Sum.inr π))) = 0
    rw [hξ, map_mul, hzero, mul_zero, map_zero, mul_zero]
  let f := scaled.comp e.symm.toAlgHom
  have hfξ : f ξ = 0 := by
    have hf : f (e (rename Sum.inr π)) = 0 := by simpa [f] using hπzero
    rw [hξ, map_mul] at hf
    have hu' : IsUnit (f (algebraMap K B u)) :=
      ((IsUnit.mk0 u hu).map (algebraMap K B)).map f
    exact (mul_eq_zero.mp hf).resolve_left hu'.ne_zero
  have hkill (x : B) (hx : x ∈ principal ξ) : f x = 0 := by
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul, hfξ, zero_mul]
  let F : D →ₐ[K] Polynomial L := Ideal.Quotient.liftₐ (principal ξ) f hkill
  have hFq (P : B) : F (q P) = f P :=
    DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp (principal ξ) f hkill) P
  have hFe (P : MvPolynomial (Z ⊕ ℕ+) K) : F (q (e P)) = scaled P := by
    simp [hFq, f]
  have hsec (x : D) : evOne (F x) = i x := by
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective (I := principal ξ) x
    change evOne (F (q P)) = _
    rw [← e.apply_symm_apply P, hFe]
    exact DFunLike.congr_fun heval _
  have hF : Function.Injective F := fun x y h =>
    (IsFractionRing.injective D L) ((hsec x).symm.trans ((congrArg evOne h).trans (hsec y)))
  let j := algebraMap (Polynomial L) (RatFunc L)
  let g := j.comp F.toRingHom
  have hg : Function.Injective g := (RatFunc.algebraMap_injective L).comp hF
  let Γ : L →+* RatFunc L := IsFractionRing.lift (g := g) hg
  have hΓ (x : D) : Γ (i x) = j (F x) := IsFractionRing.lift_algebraMap (K := L) hg x
  have hc (x : L) : j (c x) = RatFunc.C x := by
    change algebraMap (Polynomial L) (RatFunc L) (algebraMap L (Polynomial L) x) = _
    rw [Polynomial.algebraMap_eq, RatFunc.algebraMap_C]
  refine ⟨Γ, ?_, ?_, ?_⟩
  · intro k
    change Γ (i (q (algebraMap K B k))) = _
    rw [hΓ]
    rw [show F (q (algebraMap K B k)) = algebraMap K (Polynomial L) k by
      rw [q.commutes, F.commutes]]
    change j (c (algebraMap K L k)) = RatFunc.C (val (algebraMap K B k))
    rw [hc, val.commutes]
  · intro z
    change Γ (i (q (e (X (Sum.inl z))))) = RatFunc.C (val (e (X (Sum.inl z))))
    rw [hΓ, hFe]
    simp only [scaled, aeval_X, Sum.elim_inl, hc]
  · intro m
    change Γ (i (q (e (X (Sum.inr m))))) =
      RatFunc.X ^ (m : ℕ) * RatFunc.C (val (e (X (Sum.inr m))))
    rw [hΓ, hFe]
    simp only [scaled, aeval_X, Sum.elim_inr, map_mul, map_pow, hc]
    rw [show j (Polynomial.X : Polynomial L) = RatFunc.X from RatFunc.algebraMap_X]

end Grading

section Actual

/-- Original generator indices that become coefficients. -/
abbrev Low (q : ℕ+) := {j : ℕ+ // j < q}

/-- Original generator indices retained after localizing the lower coefficients. -/
abbrev High (q : ℕ+) := {j : ℕ+ // ¬ j < q}

abbrev LowerField (q : ℕ+) := FractionRing (MvPolynomial (Low q) ℚ)
abbrev LocalTarget (q : ℕ+) := MvPolynomial (High q) (LowerField q)

private def lowSplit (q : ℕ+) : ℕ+ ≃ High q ⊕ Low q := by
  classical
  exact (Equiv.Set.sumCompl {j : ℕ+ | j < q}).symm.trans (Equiv.sumComm _ _)

private def splitTarget (q : ℕ+) : Lambda ≃ₐ[ℚ] MvPolynomial (High q) (MvPolynomial (Low q) ℚ) :=
  (renameEquiv ℚ (lowSplit q)).trans (sumAlgEquiv ℚ (High q) (Low q))

/-- Move the actual generators below `q` into the lower field, retaining the high variables. -/
def localTarget (q : ℕ+) : Lambda →ₐ[ℚ] LocalTarget q :=
  (mapAlgHom (IsScalarTower.toAlgHom ℚ (MvPolynomial (Low q) ℚ) (LowerField q))).comp
    (splitTarget q).toAlgHom

/-- Localizing the lower variables does not change the fraction field of the target. -/
def targetFractionEquiv (q : ℕ+) : FractionRing Lambda ≃+* FractionRing (LocalTarget q) :=
  (IsFractionRing.ringEquivOfRingEquiv (splitTarget q).toRingEquiv).trans
    (polynomialFractionEquiv (A := MvPolynomial (Low q) ℚ) (K := LowerField q))

theorem targetFractionEquiv_algebraMap (q : ℕ+) (P : Lambda) :
    targetFractionEquiv q (algebraMap _ _ P) = algebraMap _ _ (localTarget q P) := by
  rw [targetFractionEquiv, RingEquiv.trans_apply, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  exact polynomialFractionEquiv_algebraMap _

theorem localTarget_X_low {q j : ℕ+} (hj : j < q) :
    localTarget q (X j) =
      C (algebraMap (MvPolynomial (Low q) ℚ) (LowerField q) (X ⟨j, hj⟩)) := by
  classical
  have hj' : j ∈ {i : ℕ+ | i < q} := hj
  simp [localTarget, splitTarget, lowSplit, Equiv.Set.sumCompl_symm_apply_of_mem hj']

theorem localTarget_X_high {q j : ℕ+} (hj : ¬ j < q) :
    localTarget q (X j) = X ⟨j, hj⟩ := by
  classical
  have hj' : j ∉ {i : ℕ+ | i < q} := hj
  simp [localTarget, splitTarget, lowSplit, Equiv.Set.sumCompl_symm_apply_of_notMem hj']

private theorem localTarget_low {q : ℕ+} {P : Lambda} (hP : P ∈ supported ℚ {j | j < q}) :
    ∃ a : LowerField q, localTarget q P = C a ∧ (a = 0 ↔ P = 0) := by
  rw [supported_eq_range_rename, AlgHom.mem_range] at hP
  obtain ⟨Q, rfl⟩ := hP
  let a := IsScalarTower.toAlgHom ℚ (MvPolynomial (Low q) ℚ) (LowerField q)
  let b := IsScalarTower.toAlgHom ℚ (LowerField q) (LocalTarget q)
  have he : (localTarget q).comp (rename (fun i : Low q => i.val)) = b.comp a := by
    apply algHom_ext
    intro i
    simpa only [AlgHom.comp_apply, rename_X, a, b, IsScalarTower.toAlgHom_apply,
      MvPolynomial.algebraMap_eq] using (localTarget_X_low (q := q) i.property)
  refine ⟨a Q, DFunLike.congr_fun he Q, ?_⟩
  have ha : Function.Injective a := IsFractionRing.injective _ _
  have hr : Function.Injective (rename (R := ℚ) (fun i : Low q => i.val)) :=
    rename_injective _ Subtype.val_injective
  exact (map_eq_zero_iff a ha).trans (map_eq_zero_iff _ hr).symm

private theorem localTarget_supported {q : ℕ+} {s : Set ℕ+} {P : Lambda}
    (hP : P ∈ supported ℚ s) :
    localTarget q P ∈ supported (LowerField q) {i : High q | i.val ∈ s} := by
  let S := supported (LowerField q) {i : High q | i.val ∈ s}
  have hle : supported ℚ s ≤ (S.restrictScalars ℚ).comap (localTarget q) := by
    rw [supported_eq_adjoin_X]
    apply Algebra.adjoin_le
    rintro _ ⟨j, hj, rfl⟩
    change localTarget q (X j) ∈ S
    by_cases hk : j < q
    · rw [localTarget_X_low hk, ← MvPolynomial.algebraMap_eq]
      exact S.algebraMap_mem _
    · rw [localTarget_X_high hk]
      exact X_mem_supported.mpr hj
  exact hle hP

private theorem period_not_lt_pivot (q : ℕ+) (w : ℕ) (j : ℕ+) : ¬ pv q w j < q := by
  have h := le_pv q w j
  change ¬ (pv q w j : ℕ) < (q : ℕ)
  omega

/-- The pivot of the `j`th source generator, as an actual high target index. -/
def highPivot (q : ℕ+) (w : ℕ) (j : ℕ+) : High q :=
  ⟨pv q w j, period_not_lt_pivot q w j⟩

private theorem coordinate_agrees_with_chart {Z ι L : Type*} [Field L] [Algebra ℚ L]
    (e : MvPolynomial (Z ⊕ ℕ+) L ≃ₐ[L] MvPolynomial ι L)
    (Φ : Lambda →ₐ[ℚ] MvPolynomial ι L)
    (hX : ∀ j : ℕ+, e (X (Sum.inr j)) = Φ (X j)) (P : Lambda) :
    e (rename Sum.inr (map (algebraMap ℚ L) P)) = Φ P := by
  let r : MvPolynomial ℕ+ L →ₐ[L] MvPolynomial (Z ⊕ ℕ+) L := rename Sum.inr
  let f := e.toRingEquiv.toRingHom.comp (r.toRingHom.comp (map (algebraMap ℚ L)))
  have he : f = Φ.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      exact DFunLike.congr_fun (Subsingleton.elim (f.comp C) (Φ.toRingHom.comp C)) a
    · intro j
      change e (rename Sum.inr (map (algebraMap ℚ L) (X j))) = Φ (X j)
      rw [map_X, rename_X]
      exact hX j
  exact DFunLike.congr_fun he P

/-- For a legal mark, coordinate substitution agrees with the actual row map after moving
the lower generators to the coefficient field. All high nonpivots retain their original values. -/
theorem marked_coordinates {η : MarkedInner} (hη : η.IsLegal) :
    let q := periodPNat η hη
    let v := highPivot q η.width
    ∃ e : MvPolynomial (Nonpivot v ⊕ ℕ+) (LowerField q) ≃ₐ[LowerField q] LocalTarget q,
      (∀ P : Lambda, e (rename Sum.inr (map (algebraMap ℚ (LowerField q)) P)) =
        localTarget q (compositionMap η P)) ∧
      ∀ z : Nonpivot v, e (X (Sum.inl z)) = X z.val := by
  let q := periodPNat η hη
  let v := highPivot q η.width
  let L := LowerField q
  have hv : Function.Injective v := fun _ _ h => pv_injective q η.width
    (congrArg (fun i : High q => i.val) h)
  have wf : WellFounded (α := High q) (· < ·) := InvImage.wf Subtype.val wellFounded_lt
  obtain ⟨c, d, hc0, hc, hd, _, _, hform⟩ := compositionMap_primitive_form hη
  have hcs (j : ℕ+) : ∃ a : L, localTarget q (c j) = C a ∧ a ≠ 0 := by
    obtain ⟨a, ha, he⟩ := localTarget_low (q := q) (hc j)
    exact ⟨a, ha, fun h => hc0 j (he.mp h)⟩
  choose a ha ha0 using hcs
  let d' (j : ℕ+) := localTarget q (d j)
  have hd' (j : ℕ+) : d' j ∈ supported L {i : High q | i < v j} := by
    change d' j ∈ supported L {i : High q | i.val < pv q η.width j}
    exact localTarget_supported (q := q) (s := {i : ℕ+ | i < pv q η.width j}) (hd j)
  obtain ⟨e, hpivot, hnonpivot⟩ := exists_coordinateEquiv wf v hv a d' ha0 hd'
  refine ⟨e, coordinate_agrees_with_chart e ((localTarget q).comp (compositionMap η)) ?_,
    hnonpivot⟩
  intro j
  rw [hpivot, AlgHom.comp_apply, hform (X j), aeval_X, map_add, map_mul, ha j,
    localTarget_X_high (period_not_lt_pivot q η.width j)]
  rfl

section PrimeBaseChange

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- Extending the coefficients by the independent lower generators, and then their
fractions, preserves the outer prime. -/
theorem outer_prime_over_lowerField (q : ℕ+) {π : Lambda} (hπ : Prime π) :
    (principal (map (algebraMap ℚ (LowerField q)) π)).IsPrime := by
  let A := MvPolynomial (Low q) ℚ
  let S := MvPolynomial ℕ+ A
  let K := LowerField q
  let πA : S := map (C : ℚ →+* A) π
  let e := commAlgEquiv ℚ (Low q) ℕ+
  have hI : principal πA = (principal (C π : MvPolynomial (Low q) Lambda)).map
      e.toRingEquiv.toRingHom := by
    rw [Ideal.map_span, Set.image_singleton]
    change principal πA = principal (e (C π))
    rw [commAlgEquiv_C]
  let r := (Ideal.quotientEquiv _ _ e.toRingEquiv hI).symm.trans
    (quotientConstantEquiv (Z := Low q) π)
  let : (principal π).IsPrime := Ideal.isPrime_span_singleton_of_prime hπ
  have hp : (principal πA).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).mp (MulEquiv.isDomain _ r.toMulEquiv)
  have hvar : π.vars.Nonempty := by
    by_contra hn
    have hz := vars_eq_empty_iff_eq_C.mp (Finset.not_nonempty_iff_eq_empty.mp hn)
    have hz0 : π.coeff 0 ≠ 0 := fun h => hπ.ne_zero (by simpa only [h, map_zero] using hz)
    apply hπ.not_isUnit
    rw [hz]
    exact (IsUnit.mk0 _ hz0).map (C : ℚ →+* Lambda)
  obtain ⟨j, hj⟩ := hvar
  have hdeg : degreeOf j πA ≠ 0 := by
    apply mem_vars_iff_degreeOf_ne_zero.mp
    change j ∈ (map (C : ℚ →+* A) π).vars
    rwa [vars_map_of_injective _ (C_injective (Low q) ℚ)]
  have hπA0 : πA ≠ 0 := fun h => hdeg (by simp [h])
  let M := (nonZeroDivisors A).map (C : A →+* S)
  have hdis : Disjoint (M : Set S) (principal πA : Set S) := by
    rw [Set.disjoint_left]
    intro P hP hd
    obtain ⟨a, ha, rfl⟩ := hP
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hd
    have ha0 : (C a : S) ≠ 0 := C_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp ha)
    have hs0 : s ≠ 0 := fun h => ha0 (by simp [hs, h])
    have he : degreeOf j (C a : S) = 0 := degreeOf_C _ _
    rw [hs, degreeOf_mul_eq hπA0 hs0] at he
    omega
  have h := IsLocalization.isPrime_of_isPrime_disjoint M (MvPolynomial ℕ+ K)
    (principal πA) hp hdis
  have hc : (algebraMap A K).comp (C : ℚ →+* A) = algebraMap ℚ K := Subsingleton.elim _ _
  rw [Ideal.map_span, Set.image_singleton, MvPolynomial.algebraMap_def, map_map, hc] at h
  exact h

private def quotientFractionEquivOfEq {R : Type*} [CommRing R] {I J : Ideal R}
    (h : I = J) : FractionRing (R ⧸ I) ≃+* FractionRing (R ⧸ J) := by
  subst J
  exact RingEquiv.refl _

private def targetResidueLocalizationEquiv (q : ℕ+) {ξ : Lambda} (hξ : Prime ξ)
    (hlocal : (principal (localTarget q ξ)).IsPrime) :
    FractionRing (Lambda ⧸ principal ξ) ≃+* FractionRing (LocalTarget q ⧸
      principal (localTarget q ξ)) := by
  let A := MvPolynomial (Low q) ℚ
  let S := MvPolynomial (High q) A
  let e := splitTarget q
  let I := principal (e ξ)
  have hI : I = (principal ξ).map e.toRingEquiv.toRingHom := by
    simp only [I, Ideal.map_span, Set.image_singleton]
    change principal (e ξ) = principal (e ξ)
    rfl
  letI : (principal ξ).IsPrime := Ideal.isPrime_span_singleton_of_prime hξ
  letI : I.IsPrime := hI.symm ▸ Ideal.map_isPrime_of_equiv e.toRingEquiv (I := principal ξ)
  have hJ : I.map (algebraMap S (LocalTarget q)) = principal (localTarget q ξ) := by
    rw [show I = principal (e ξ) from rfl, Ideal.map_span, Set.image_singleton]
    change principal (map (algebraMap A (LowerField q)) (e ξ)) =
      principal (localTarget q ξ)
    rfl
  let M := (nonZeroDivisors A).map (C : A →+* S)
  let f : FractionRing (Lambda ⧸ principal ξ) ≃+* FractionRing (S ⧸ I) :=
    IsFractionRing.ringEquivOfRingEquiv (Ideal.quotientEquiv _ _ e.toRingEquiv hI)
  let g := quotientLocalizationFractionEquiv (S := LocalTarget q) M I (hJ.symm ▸ hlocal)
  exact f.trans (g.trans (quotientFractionEquivOfEq hJ))

end PrimeBaseChange

/-- An actual marked relation yields the residue extension in the localized coordinates.
The nonzero lower multiplier is mapped to a coefficient, not specialized to a rational value. -/
theorem marked_residue_fraction {η : MarkedInner} (hη : η.IsLegal)
    {π ξ ν : Lambda} (hπ : Prime π) (hξp : Prime ξ)
    (hν0 : ν ≠ 0) (hν : IsBelow η.period.toNat ν)
    (hξ : compositionMap η π = ν * ξ) :
    let q := periodPNat η hη
    let v := highPivot q η.width
    let π' := map (algebraMap ℚ (LowerField q)) π
    Nonempty (FractionRing (Lambda ⧸ principal ξ) ≃+*
      FractionRing (MvPolynomial (Nonpivot v) (FractionRing (MvPolynomial ℕ+ (LowerField q) ⧸
        principal π')))) := by
  let q := periodPNat η hη
  let := outer_prime_over_lowerField q hπ
  obtain ⟨e, he, -⟩ := marked_coordinates hη
  have hv : ν ∈ supported ℚ {j | j < q} := by
    change ν ∈ supported ℚ {j : ℕ+ | (j : ℕ) < (periodPNat η hη : ℕ)}
    simpa only [IsBelow, periodPNat_coe] using hν
  obtain ⟨u, hu, h0⟩ := localTarget_low hv
  have hr := he π
  rw [hξ, map_mul, hu] at hr
  have hunit : u ≠ 0 := fun h => hν0 (h0.mp h)
  let r := residueRingEquiv e _ _ hunit hr
  have hlocal : (principal (localTarget q ξ)).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).mp (MulEquiv.isDomain _ r.toMulEquiv)
  exact ⟨(targetResidueLocalizationEquiv q hξp hlocal).trans
    (residueFractionEquiv e _ _ hunit hr)⟩

/-- Orders in the original rational polynomial rings agree as well as in the localized
coordinates. -/
theorem marked_emultiplicity {η : MarkedInner} (hη : η.IsLegal)
    {π ξ ν P : Lambda} (hν0 : ν ≠ 0) (hν : IsBelow η.period.toNat ν)
    (hξ : compositionMap η π = ν * ξ) :
    emultiplicity ξ (compositionMap η P) = emultiplicity π P := by
  apply ENat.eq_of_forall_natCast_le_iff
  intro n
  rw [← pow_dvd_iff_le_emultiplicity, ← pow_dvd_iff_le_emultiplicity]
  exact pow_dvd_compositionMap_iff hη hν0 hν hξ n

end Actual

end SkewPeriodComparison.TriangularResidue
