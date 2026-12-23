/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Selection.lean (proper square)
import SkewRestorationClock.Operators.LogDet

/-!
# The padded inverse of a selected square

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`, the definition of `L_B`).

For a matrix `M` over a field and a selection of rows `I` and columns `C` with a pairing
`e : C ≃ I` (row `e c` is paired with column `c`), the selected square is `squareOf M e`.  When its
determinant is nonzero, `paddedInv M e` is its inverse padded by zeros: output seats the selected
columns, input seats the selected rows.  `isPaddedInverse_paddedInv` shows that it is an
`IsPaddedInverse`; by uniqueness it is the only one (`IsPaddedInverse.eq_paddedInv`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix Finset

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]
  (M : Matrix n n K) {C I : Finset n} (e : C ≃ I)

/-- The inverse of the selected square, padded by zeros outside `C × I`. -/
noncomputable def paddedInv : Matrix n n K :=
  Matrix.of fun c i =>
    if hc : c ∈ C then (if hi : i ∈ I then (squareOf M e)⁻¹ ⟨c, hc⟩ (e.symm ⟨i, hi⟩) else 0)
    else 0

omit [Fintype n] in
theorem isPaddedInverse_paddedInv (h : (squareOf M e).det ≠ 0) :
    IsPaddedInverse M (paddedInv M e) C I where
  row_eq_zero c hc i := by simp [paddedInv, hc]
  col_eq_zero c i hi := by simp [paddedInv, hi]
  left c hc c' hc' := by
    have hS : (squareOf M e)⁻¹ * squareOf M e = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h)
    have h1 : ∑ i ∈ I, paddedInv M e c i * M i c' =
        ∑ b : C, (squareOf M e)⁻¹ ⟨c, hc⟩ b * M (e b) c' := by
      rw [← Finset.sum_coe_sort I (fun i => paddedInv M e c i * M i c')]
      rw [← Equiv.sum_comp e (fun i : I => paddedInv M e c i * M i c')]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [paddedInv, hc]
    rw [h1]
    have := congrFun (congrFun hS ⟨c, hc⟩) ⟨c', hc'⟩
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    refine this.trans ?_
    simp [Subtype.ext_iff]
  right i hi i' hi' := by
    have hS : squareOf M e * (squareOf M e)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h)
    have h1 : ∑ c ∈ C, M i c * paddedInv M e c i' =
        ∑ a : C, squareOf M e (e.symm ⟨i, hi⟩) a * (squareOf M e)⁻¹ a (e.symm ⟨i', hi'⟩) := by
      rw [← Finset.sum_coe_sort C (fun c => M i c * paddedInv M e c i')]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [paddedInv, hi', squareOf]
    rw [h1]
    have := congrFun (congrFun hS (e.symm ⟨i, hi⟩)) (e.symm ⟨i', hi'⟩)
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    refine this.trans ?_
    simp [Subtype.ext_iff]

omit [Fintype n] in
/-- Any padded inverse of the selection is `paddedInv`. -/
theorem IsPaddedInverse.eq_paddedInv [Finite n] {L : Matrix n n K} (hL : IsPaddedInverse M L C I)
    (h : (squareOf M e).det ≠ 0) : L = paddedInv M e :=
  hL.unique (isPaddedInverse_paddedInv M e h)

omit [Fintype n] in
/-- A padded inverse exists exactly when the selected square is invertible. -/
theorem exists_isPaddedInverse_iff [Finite n] :
    (∃ L, IsPaddedInverse M L C I) ↔ (squareOf M e).det ≠ 0 := by
  refine ⟨fun ⟨L, hL⟩ => det_square_ne_zero hL e, fun h => ⟨_, isPaddedInverse_paddedInv M e h⟩⟩

section Indexed

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (u v : ι → n)

/-- The selection by two injective index lists: rows `u i`, columns `v i`, paired by index. -/
noncomputable def selectEquiv (hu : Function.Injective u) (hv : Function.Injective v) :
    (Finset.univ.image v) ≃ (Finset.univ.image u) :=
  (Equiv.ofBijective (fun i : ι => (⟨v i, by simp⟩ : Finset.univ.image v))
      ⟨fun a b h => hv (congrArg Subtype.val h), fun ⟨c, hc⟩ => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
        exact ⟨i, rfl⟩⟩).symm.trans
    (Equiv.ofBijective (fun i : ι => (⟨u i, by simp⟩ : Finset.univ.image u))
      ⟨fun a b h => hu (congrArg Subtype.val h), fun ⟨c, hc⟩ => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
        exact ⟨i, rfl⟩⟩)

omit [Fintype n] in
/-- The determinant of the selected square, read through the index list. -/
theorem det_squareOf_selectEquiv (hu : Function.Injective u) (hv : Function.Injective v) :
    (squareOf M (selectEquiv u v hu hv)).det = (Matrix.of fun i j => M (u i) (v j)).det := by
  let fC : ι ≃ (Finset.univ.image v) :=
    Equiv.ofBijective (fun i : ι => (⟨v i, by simp⟩ : Finset.univ.image v))
      ⟨fun a b h => hv (congrArg Subtype.val h), fun ⟨c, hc⟩ => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
        exact ⟨i, rfl⟩⟩
  rw [← Matrix.det_reindex_self fC (Matrix.of fun i j => M (u i) (v j))]
  congr 1
  ext c c'
  obtain ⟨i, rfl⟩ := fC.surjective c
  obtain ⟨j, rfl⟩ := fC.surjective c'
  simp [selectEquiv, squareOf, fC, Matrix.reindex_apply]
  rfl

end Indexed

end SkewRestorationClock.Operators
