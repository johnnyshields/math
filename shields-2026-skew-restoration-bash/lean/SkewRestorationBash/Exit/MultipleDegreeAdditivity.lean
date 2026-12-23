/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# Degree additivity in the spectators

Manuscript, `a22repeat:all-phase`: "Lemma~\ref{a22repeat:image-ring} makes this product
spectator-flat.  Each denominator is itself spectator-flat and \(f\)-regular.  After clearing
them, every factor is a polynomial in the same physical spectators over the residue fraction field
of the coarse pivot ring.  Degree additivity in each spectator forces every \(B_i(0)\) to be
spectator-flat individually."

Let `F` be a field (the residue fraction field of the coarse pivot ring) and `E` a field extension
of `F` containing spectators `z : σ → E` algebraically independent over `F`.  A factor `B` of the
form `p(z) · e` with `p` a polynomial over `F` and `e ∈ F` nonzero is a polynomial in the
spectators after its flat denominator is cleared.  If a finite product of such factors lies in
`F`, each factor lies in `F`.

The hypothesis that each factor is a polynomial in the spectators cannot be dropped, and a
derivation-killing form of flatness does not suffice: in `F(z)` the factors `z` and `z⁻¹` have
product `1`, and the product is killed by `∂_z`, but neither factor lies in `F`
(`rat_func_X_mul_inv_X`).
-/

open MvPolynomial

namespace SkewRestorationBash

section Polynomial

variable {F : Type*} [Field F] {σ : Type*}

/-- Degree additivity: a finite product of nonzero polynomials over a field that is constant has
constant factors. -/
theorem mvPolynomial_factors_const {ι : Type*} (s : Finset ι) (N : ι → MvPolynomial σ F)
    (hN : ∀ i ∈ s, N i ≠ 0) (a : F) (h : ∏ i ∈ s, N i = C a) :
    ∀ i ∈ s, ∃ b : F, N i = C b := by
  classical
  intro i hi
  have hrest : ∏ j ∈ s.erase i, N j ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj => hN j (Finset.mem_of_mem_erase hj)
  have hmul : N i * ∏ j ∈ s.erase i, N j = C a := by
    rw [Finset.mul_prod_erase s N hi, h]
  have hdeg := totalDegree_mul_of_isDomain (hN i hi) hrest
  rw [hmul, totalDegree_C] at hdeg
  have h0 : (N i).totalDegree = 0 := by omega
  exact ⟨_, totalDegree_eq_zero_iff_eq_C.mp h0⟩

end Polynomial

section Extension

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {σ : Type*}

/-- **Spectator-flatness of the individual factors.**  Factors that are polynomials in the
spectators times a nonzero element of the coarse field, whose product lies in the coarse field,
each lie in the coarse field. -/
theorem factors_flat_of_product_flat {z : σ → E} (hz : AlgebraicIndependent F z) {ι : Type*}
    (s : Finset ι) (N : ι → MvPolynomial σ F) (e : ι → F) (hN : ∀ i ∈ s, N i ≠ 0)
    (he : ∀ i ∈ s, e i ≠ 0) (a : F)
    (h : ∏ i ∈ s, (aeval z (N i) * algebraMap F E (e i)) = algebraMap F E a) :
    ∀ i ∈ s, ∃ b : F, aeval z (N i) * algebraMap F E (e i) = algebraMap F E b := by
  have hinj : Function.Injective (aeval z : MvPolynomial σ F →ₐ[F] E) := hz
  have hprod : ∏ i ∈ s, (aeval z (N i) * algebraMap F E (e i)) =
      aeval z (∏ i ∈ s, N i) * algebraMap F E (∏ i ∈ s, e i) := by
    rw [Finset.prod_mul_distrib, map_prod, map_prod]
  have hE : (∏ i ∈ s, e i) ≠ 0 := Finset.prod_ne_zero_iff.mpr he
  have hconst : ∏ i ∈ s, N i = C (a / ∏ i ∈ s, e i) := by
    apply hinj
    rw [aeval_C]
    have h2 := h
    rw [hprod] at h2
    have hne : algebraMap F E (∏ i ∈ s, e i) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap F E).injective).mpr hE
    rw [map_div₀, eq_div_iff hne]
    exact h2
  intro i hi
  obtain ⟨b, hb⟩ := mvPolynomial_factors_const s N hN _ hconst i hi
  exact ⟨b * e i, by rw [hb, aeval_C, map_mul]⟩

end Extension

/-- The derivation-killing form of flatness does not give flat factors: in `F(z)` the product
`z · z⁻¹` is `1`, which is flat, and the factor `z` is not in `F`. -/
theorem rat_func_X_mul_inv_X :
    (RatFunc.X : RatFunc ℚ) * (RatFunc.X : RatFunc ℚ)⁻¹ = 1 ∧
      ¬ ∃ b : ℚ, (RatFunc.X : RatFunc ℚ) = algebraMap ℚ (RatFunc ℚ) b := by
  refine ⟨mul_inv_cancel₀ RatFunc.X_ne_zero, ?_⟩
  rintro ⟨b, hb⟩
  have h : (algebraMap (Polynomial ℚ) (RatFunc ℚ)) Polynomial.X =
      (algebraMap (Polynomial ℚ) (RatFunc ℚ)) (Polynomial.C b) := by
    rw [RatFunc.algebraMap_X, hb, IsScalarTower.algebraMap_apply ℚ (Polynomial ℚ) (RatFunc ℚ) b]
    rfl
  exact Polynomial.X_ne_C b (RatFunc.algebraMap_injective ℚ h)

/-- The setting is inhabited: the fraction field of a polynomial ring over `F`, with the
variables as spectators. -/
theorem algebraicIndependent_spectators (F : Type*) [Field F] (σ : Type*) :
    AlgebraicIndependent F (fun i : σ =>
      algebraMap (MvPolynomial σ F) (FractionRing (MvPolynomial σ F)) (MvPolynomial.X i)) := by
  have h := (MvPolynomial.algebraicIndependent_X σ F).map' (f := IsScalarTower.toAlgHom F (MvPolynomial σ F)
    (FractionRing (MvPolynomial σ F))) (IsFractionRing.injective _ _)
  exact h

end SkewRestorationBash
