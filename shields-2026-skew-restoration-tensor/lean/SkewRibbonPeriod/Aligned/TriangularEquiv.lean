-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/TriangularEquiv.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/TriangularEquiv.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/TriangularEquiv.lean (dependency closure of the cell admission)
import SkewClassInflation.TriangularSubstitution
import Mathlib.Algebra.MvPolynomial.Supported

/-!
# A triangular affine substitution is an automorphism

Supports `prop:full-image` in `shields-2026-skew-ribbon-period.tex` (`app:aligned`).

Let `y_j = a_j X_j + d_j` with `a_j` a nonzero rational and `d_j` involving only the variables
`X_k`, `k < j`.  The algebra endomorphism `aeval y` of `ℚ[X_j]` is injective (the triangular
criterion) and surjective, since `X_j = a_j⁻¹ (y_j - d_j)` lies in its range by induction on `j`.  It
therefore preserves and reflects relative primality.

Sorry-free.
-/

namespace SkewRibbonPeriod

open MvPolynomial

variable {a : ℕ+ → ℚ} {d : ℕ+ → MvPolynomial ℕ+ ℚ}

theorem degreeOf_zero_of_supported_lt {f : MvPolynomial ℕ+ ℚ} {i j : ℕ+}
    (hf : f ∈ supported ℚ {k : ℕ+ | k < i}) (hij : i ≤ j) : f.degreeOf j = 0 := by
  by_contra h
  have hv : j ∈ f.vars := mem_vars_iff_degreeOf_ne_zero.2 h
  have := mem_supported.1 hf (Finset.mem_coe.2 hv)
  simp only [Set.mem_ofPred_eq] at this
  exact absurd (lt_of_lt_of_le this hij) (lt_irrefl _)

/-- A triangular affine substitution with nonzero constant leading coefficients is surjective. -/
theorem triangular_affine_surjective (ha : ∀ j, a j ≠ 0)
    (hd : ∀ j, d j ∈ supported ℚ {k : ℕ+ | k < j}) :
    Function.Surjective (aeval (fun j => C (a j) * X j + d j) :
      MvPolynomial ℕ+ ℚ →ₐ[ℚ] MvPolynomial ℕ+ ℚ) := by
  set Γ : MvPolynomial ℕ+ ℚ →ₐ[ℚ] MvPolynomial ℕ+ ℚ := aeval (fun j => C (a j) * X j + d j)
  have hX : ∀ j : ℕ+, (X j : MvPolynomial ℕ+ ℚ) ∈ Γ.range := by
    intro j
    induction j using PNat.strongInductionOn with
    | _ j ih =>
      have hdj : d j ∈ Γ.range := by
        have hsub : supported ℚ {k : ℕ+ | k < j} ≤ Γ.range := by
          rw [supported_eq_adjoin_X, Algebra.adjoin_le_iff]
          rintro _ ⟨k, hk, rfl⟩
          exact ih k hk
        exact hsub (hd j)
      have hy : (C (a j) * X j + d j : MvPolynomial ℕ+ ℚ) ∈ Γ.range :=
        ⟨X j, by simp [Γ]⟩
      have h1 : (C (a j) * X j : MvPolynomial ℕ+ ℚ) ∈ Γ.range := by
        have := Subalgebra.sub_mem _ hy hdj
        simpa using this
      have h2 : (C (a j)⁻¹ : MvPolynomial ℕ+ ℚ) ∈ Γ.range := Γ.range.algebraMap_mem _
      have := Subalgebra.mul_mem _ h2 h1
      rwa [← mul_assoc, ← C_mul, inv_mul_cancel₀ (ha j), C_1, one_mul] at this
  intro f
  have : f ∈ Γ.range := by
    have htop : Γ.range = ⊤ := by
      rw [eq_top_iff, ← adjoin_range_X, Algebra.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      exact hX j
    rw [htop]; trivial
  exact this

/-- The triangular affine substitution as an algebra automorphism. -/
noncomputable def triangularEquiv (ha : ∀ j, a j ≠ 0)
    (hd : ∀ j, d j ∈ supported ℚ {k : ℕ+ | k < j}) :
    MvPolynomial ℕ+ ℚ ≃ₐ[ℚ] MvPolynomial ℕ+ ℚ :=
  AlgEquiv.ofBijective (aeval (fun j => C (a j) * X j + d j))
    ⟨by
      refine SkewClassInflation.triangular_pnat_injective (K := ℚ)
        (fun j => C (a j) * X j + d j) id (fun j => ?_) (fun i j hij => ?_)
      · have h0 := degreeOf_zero_of_supported_lt (hd j) (le_refl j)
        have h1 : (C (a j) * X j : MvPolynomial ℕ+ ℚ).degreeOf j = 1 := by
          rw [degreeOf_C_mul _ _ (by simpa using ha j)]; simp
        show degreeOf j (C (a j) * X j + d j) = 1
        rw [degreeOf_add_eq_of_degreeOf_lt (by rw [h0, h1]; decide), h1]
      · have h0 := degreeOf_zero_of_supported_lt (hd i) hij.le
        have h1 : (C (a i) * X i : MvPolynomial ℕ+ ℚ).degreeOf j = 0 := by
          rw [degreeOf_C_mul _ _ (by simpa using ha i)]; simp [degreeOf_X, hij.ne']
        show degreeOf j (C (a i) * X i + d i) = 0
        have := degreeOf_add_le j (C (a i) * X i) (d i)
        rw [h0, h1] at this
        simpa using this,
     triangular_affine_surjective ha hd⟩

/-- Relative primality is invariant under an algebra automorphism. -/
theorem isRelPrime_algEquiv_iff {A : Type*} [CommRing A] [Algebra ℚ A] (e : A ≃ₐ[ℚ] A) {f g : A} :
    IsRelPrime (e f) (e g) ↔ IsRelPrime f g := by
  constructor
  · intro h d hdf hdg
    have := h (map_dvd e hdf) (map_dvd e hdg)
    simpa using this.map e.symm
  · intro h d hdf hdg
    have h1 : e.symm d ∣ f := by simpa using map_dvd e.symm hdf
    have h2 : e.symm d ∣ g := by simpa using map_dvd e.symm hdg
    have := (h h1 h2).map e
    simpa using this

/-- A triangular affine substitution preserves and reflects relative primality. -/
theorem isRelPrime_triangular_iff (ha : ∀ j, a j ≠ 0)
    (hd : ∀ j, d j ∈ supported ℚ {k : ℕ+ | k < j}) {f g : MvPolynomial ℕ+ ℚ} :
    IsRelPrime (aeval (fun j => C (a j) * X j + d j) f : MvPolynomial ℕ+ ℚ)
      (aeval (fun j => C (a j) * X j + d j) g) ↔ IsRelPrime f g :=
  isRelPrime_algEquiv_iff (triangularEquiv ha hd)

end SkewRibbonPeriod
