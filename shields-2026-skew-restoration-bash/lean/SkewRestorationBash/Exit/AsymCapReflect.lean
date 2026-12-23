/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryPinch

/-!
# The reflection of a cap inverse

The cap matrix of the flags `(R, C)` with entries `raw (r - c)` becomes, after the reflection
`x ↦ w - x` of both flag lists, the transpose of the original with rows and columns swapped.  So
the inverse of the reflected cap is the transpose of the original inverse, entry by entry.
-/

open scoped Matrix

namespace SkewRestorationBash

/-- **The reflected cap inverse is the transposed cap inverse.** -/
theorem reflect_cap_inverse {K : Type*} [Field K] (raw : ℤ → K) (R C : Finset ℤ) (w : ℤ)
    (B : Matrix ↥C ↥R K) (hBM : B * ordinaryCapMatrix raw R C = 1)
    (hMB : ordinaryCapMatrix raw R C * B = 1) :
    ∃ B' : Matrix ↥(R.image fun x => w - x) ↥(C.image fun x => w - x) K,
      B' * ordinaryCapMatrix raw (C.image fun x => w - x) (R.image fun x => w - x) = 1 ∧
      ordinaryCapMatrix raw (C.image fun x => w - x) (R.image fun x => w - x) * B' = 1 ∧
      ∀ (r : ℤ) (hr : r ∈ R) (c : ℤ) (hc : c ∈ C),
        B' ⟨w - r, Finset.mem_image_of_mem _ hr⟩ ⟨w - c, Finset.mem_image_of_mem _ hc⟩ =
          B ⟨c, hc⟩ ⟨r, hr⟩ := by
  classical
  let refl : ℤ → ℤ := fun x => w - x
  have hinj : Function.Injective refl := fun a b h => by simp only [refl] at h; omega
  let eR : ↥R ≃ ↥(R.image refl) := Equiv.ofBijective
    (fun x => ⟨refl x, Finset.mem_image_of_mem _ x.2⟩)
    ⟨fun a b h => Subtype.ext (hinj (congrArg Subtype.val h)), fun y => by
      obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  let eC : ↥C ≃ ↥(C.image refl) := Equiv.ofBijective
    (fun x => ⟨refl x, Finset.mem_image_of_mem _ x.2⟩)
    ⟨fun a b h => Subtype.ext (hinj (congrArg Subtype.val h)), fun y => by
      obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  have hM : ordinaryCapMatrix raw (C.image refl) (R.image refl) =
      (ordinaryCapMatrix raw R C)ᵀ.submatrix eC.symm eR.symm := by
    ext a b
    simp only [ordinaryCapMatrix, Matrix.of_apply, Matrix.transpose_apply, Matrix.submatrix_apply]
    congr 1
    have h1 : refl (eC.symm a : ℤ) = (a : ℤ) := congrArg Subtype.val (eC.apply_symm_apply a)
    have h2 : refl (eR.symm b : ℤ) = (b : ℤ) := congrArg Subtype.val (eR.apply_symm_apply b)
    simp only [refl] at h1 h2
    omega
  refine ⟨(Bᵀ).submatrix eR.symm eC.symm, ?_, ?_, ?_⟩
  · rw [hM, Matrix.submatrix_mul_equiv, ← Matrix.transpose_mul, hMB, Matrix.transpose_one,
      Matrix.submatrix_one_equiv]
  · rw [hM, Matrix.submatrix_mul_equiv, ← Matrix.transpose_mul, hBM, Matrix.transpose_one,
      Matrix.submatrix_one_equiv]
  · intro r hr c hc
    have h1 : eR.symm ⟨w - r, Finset.mem_image_of_mem _ hr⟩ = ⟨r, hr⟩ := by
      apply eR.injective
      simp only [Equiv.apply_symm_apply]
      exact Subtype.ext rfl
    have h2 : eC.symm ⟨w - c, Finset.mem_image_of_mem _ hc⟩ = ⟨c, hc⟩ := by
      apply eC.injective
      simp only [Equiv.apply_symm_apply]
      exact Subtype.ext rfl
    simp only [Matrix.submatrix_apply, Matrix.transpose_apply, h1, h2]

end SkewRestorationBash
