/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# The inverse of a matrix over a subfield lies in the subfield

If a square matrix has all its entries in a subfield and an inverse over the ambient field, the
inverse has all its entries in the subfield.
-/

open scoped Matrix

namespace SkewRestorationBash

theorem inverse_entries_mem_subfield {K : Type*} [Field K] (F : Subfield K) {I : Type*}
    [Fintype I] [DecidableEq I] (A V : Matrix I I K) (hA : ∀ i j, A i j ∈ F)
    (hAV : A * V = 1) (i j : I) : V i j ∈ F := by
  let A' : Matrix I I F := Matrix.of fun i j => ⟨A i j, hA i j⟩
  have hmap : A'.map F.subtype = A := by
    ext i j; rfl
  have hdet : A.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hAV
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hdet' : A'.det ≠ 0 := by
    intro h0
    apply hdet
    rw [← hmap]
    have := RingHom.map_det F.subtype A'
    rw [h0, map_zero] at this
    exact this.symm
  have hu : IsUnit A'.det := isUnit_iff_ne_zero.mpr hdet'
  have hA'inv : A' * A'⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have hV' : A * (A'⁻¹.map F.subtype) = 1 := by
    rw [← hmap, ← Matrix.map_mul, hA'inv, Matrix.map_one _ (map_zero _) (map_one _)]
  have hVA : V * A = 1 := mul_eq_one_comm.mp hAV
  have hEq : V = A'⁻¹.map F.subtype := by
    calc V = V * (A * (A'⁻¹.map F.subtype)) := by rw [hV', Matrix.mul_one]
      _ = (V * A) * (A'⁻¹.map F.subtype) := by rw [Matrix.mul_assoc]
      _ = A'⁻¹.map F.subtype := by rw [hVA, Matrix.one_mul]
  rw [hEq]
  exact (A'⁻¹ i j).2

theorem inverse_entries_mem_subfield_rect {K : Type*} [Field K] (F : Subfield K) {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (A : Matrix I J K)
    (V : Matrix J I K) (hA : ∀ i j, A i j ∈ F) (hAV : A * V = 1) (hVA : V * A = 1)
    (j : J) (i : I) : V j i ∈ F := by
  have h1 : Matrix.toLin' A ∘ₗ Matrix.toLin' V = LinearMap.id := by
    rw [← Matrix.toLin'_mul, hAV, Matrix.toLin'_one]
  have h2 : Matrix.toLin' V ∘ₗ Matrix.toLin' A = LinearMap.id := by
    rw [← Matrix.toLin'_mul, hVA, Matrix.toLin'_one]
  have hcard : Fintype.card J = Fintype.card I := by
    have e : (J → K) ≃ₗ[K] (I → K) :=
      LinearEquiv.ofLinear (Matrix.toLin' A) (Matrix.toLin' V) h1 h2
    have := LinearEquiv.finrank_eq e
    simpa [Module.finrank_fintype_fun_eq_card] using this
  let e : I ≃ J := (Fintype.equivOfCardEq hcard.symm)
  let A₂ : Matrix J J K := A.submatrix e.symm id
  let V₂ : Matrix J J K := V.submatrix id e.symm
  have hA₂ : A₂ * V₂ = 1 := by
    ext a b
    simp only [A₂, V₂, Matrix.mul_apply, Matrix.submatrix_apply, id]
    have := congrFun (congrFun hAV (e.symm a)) (e.symm b)
    rw [Matrix.mul_apply] at this
    rw [this, Matrix.one_apply, Matrix.one_apply]
    simp
  have := inverse_entries_mem_subfield F A₂ V₂ (fun a b => hA _ _) hA₂ j (e i)
  simpa [V₂] using this

end SkewRestorationBash
