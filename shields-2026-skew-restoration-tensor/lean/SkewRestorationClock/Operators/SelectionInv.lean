/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/SelectionInv.lean (proper square)
import SkewRestorationClock.Operators.Selection

/-!
# Entries of the padded inverse of an indexed selection

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`, the definition of `L_B`).

For injective index lists `u` (rows) and `v` (columns), the padded inverse `paddedInv M` of the
selection with pairing `selectEquiv u v` has the entries of the inverse of the indexed square:
`L (v j) (u i) = ((M (u i) (v j))_{i,j})⁻¹ j i` (`paddedInv_apply_select`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix Finset

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n K)
  {ι : Type*} [Fintype ι] [DecidableEq ι] (u v : ι → n)

omit [Fintype n] in
theorem paddedInv_apply_select (hu : Function.Injective u) (hv : Function.Injective v) (j i : ι) :
    paddedInv M (selectEquiv u v hu hv) (v j) (u i) =
      (Matrix.of fun i j => M (u i) (v j))⁻¹ j i := by
  let fC : ι ≃ (Finset.univ.image v) :=
    Equiv.ofBijective (fun i : ι => (⟨v i, by simp⟩ : Finset.univ.image v))
      ⟨fun a b h => hv (congrArg Subtype.val h), fun ⟨c, hc⟩ => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
        exact ⟨i, rfl⟩⟩
  have hS : squareOf M (selectEquiv u v hu hv) =
      (Matrix.of fun i j => M (u i) (v j)).submatrix fC.symm fC.symm := by
    ext c c'
    obtain ⟨i, rfl⟩ := fC.surjective c
    obtain ⟨j, rfl⟩ := fC.surjective c'
    simp [selectEquiv, squareOf, fC]
    rfl
  have hc : v j ∈ Finset.univ.image v := by simp
  have hi : u i ∈ Finset.univ.image u := by simp
  unfold paddedInv
  simp only [Matrix.of_apply, hc, hi, dite_true]
  rw [hS, Matrix.inv_submatrix_equiv]
  simp only [Matrix.submatrix_apply]
  have h1 : fC.symm ⟨v j, hc⟩ = j := by rw [Equiv.symm_apply_eq]; rfl
  have h2 : (selectEquiv u v hu hv).symm ⟨u i, hi⟩ = fC i := by
    rw [Equiv.symm_apply_eq]
    simp [selectEquiv, fC]
    rfl
  rw [h1, h2, Equiv.symm_apply_apply]

/-- Sums against a matrix supported on `v(ι) × u(ι)` reduce to sums over `ι`. -/
theorem sum_over_selection (hu : Function.Injective u) (hv : Function.Injective v)
    (L : Matrix n n K) (hr : ∀ c ∉ Finset.univ.image v, ∀ i, L c i = 0)
    (hc : ∀ c, ∀ i ∉ Finset.univ.image u, L c i = 0) (f g : n → K) :
    ∑ c, f c * ∑ i, L c i * g i = ∑ j, f (v j) * ∑ i', L (v j) (u i') * g (u i') := by
  have hin : ∀ c, ∑ i, L c i * g i = ∑ i', L c (u i') * g (u i') := by
    intro c
    rw [← Finset.sum_image (f := fun i => L c i * g i) (s := Finset.univ) (g := u)
      (fun a _ b _ h => hu h)]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    rw [hc c i hi, zero_mul]
  simp only [hin]
  rw [← Finset.sum_image (f := fun c => f c * ∑ i', L c (u i') * g (u i')) (s := Finset.univ)
    (g := v) (fun a _ b _ h => hv h)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro c _ hcn
  have : ∑ i', L c (u i') * g (u i') = 0 :=
    Finset.sum_eq_zero fun i' _ => by rw [hr c hcn, zero_mul]
  rw [this, mul_zero]

end SkewRestorationClock.Operators
