/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailLinkGauge

/-!
# The embedded inverse of a window as a regular part plus a pole

For mutually inverse \(A, D\) with a nonzero corner, when the minor and the two border
vectors of \(A\) come from a subfield, the embedded inverse of \(D\) is the image of a
subfield matrix plus \(D_{bt}\) times the image of a subfield matrix.
-/

open scoped Matrix

namespace SkewRestorationBash

section Split

/-- A two-sided inverse over `K` of a matrix with entries in the subfield `L` has entries in
`L`, for index types in bijection. -/
theorem exists_lower_inverse {L K m₁ m₂ : Type*} [Field L] [Field K] [Fintype m₁] [Fintype m₂]
    [DecidableEq m₁] [DecidableEq m₂] (f : L →+* K) (e : m₂ ≃ m₁) (M : Matrix m₁ m₂ L)
    (N : Matrix m₂ m₁ K) (h1 : M.map f * N = 1) (h2 : N * M.map f = 1) :
    ∃ Nl : Matrix m₂ m₁ L, Nl.map f = N := by
  let M' : Matrix m₁ m₁ L := M.submatrix id e.symm
  let N' : Matrix m₁ m₁ K := N.submatrix e.symm id
  have hM' : M'.map f * N' = 1 := by
    ext i k
    have h := congrFun (congrFun h1 i) k
    have hs : ∑ k', f (M i (e.symm k')) * N (e.symm k') k = ∑ j, f (M i j) * N j k :=
      Equiv.sum_comp e.symm (fun j => f (M i j) * N j k)
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.submatrix_apply, id, M', N']
    rw [hs]
    simpa [Matrix.mul_apply] using h
  have hN' : N' * M'.map f = 1 := by
    ext i k
    have h := congrFun (congrFun h2 (e.symm i)) (e.symm k)
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.submatrix_apply, id, M', N']
    have hone : (1 : Matrix m₂ m₂ K) (e.symm i) (e.symm k) = (1 : Matrix m₁ m₁ K) i k := by
      simp [Matrix.one_apply]
    rw [hone] at h
    simpa [Matrix.mul_apply] using h
  have hdet : IsUnit M'.det := by
    rw [isUnit_iff_ne_zero]
    intro hz
    have := Matrix.isUnit_det_of_left_inverse hN'
    rw [isUnit_iff_ne_zero] at this
    apply this
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hz, map_zero]
  refine ⟨(M'⁻¹).submatrix e id, ?_⟩
  have hinv : (M'.map f)⁻¹ = N' := Matrix.inv_eq_right_inv hM'
  rw [SkewRibbonRecognition.Comparison.map_nonsing_inv_of_isUnit f M' hdet] at hinv
  ext j i
  have := congrFun (congrFun hinv (e j)) i
  simpa [N', Matrix.submatrix_apply] using this

variable {ι s L K : Type*} [DecidableEq ι] [Fintype ι] [Fintype s] [DecidableEq s]
  [Field L] [Field K]

/-- The split of the embedded inverse over a subfield. -/
theorem embed_split (f : L →+* K) (rows cols : s ↪ ι) (A D : Matrix s s K)
    (hAD : A * D = 1) (hDA : D * A = 1) (top bot : s) (hc : D bot top ≠ 0)
    (Mlow : Matrix {i // i ≠ top} {j // j ≠ bot} L) (hM : Mlow.map f = minorOf A top bot)
    (acol : {i // i ≠ top} → L) (hacol : ∀ i, f (acol i) = A i bot)
    (arow : {j // j ≠ bot} → L) (harow : ∀ j, f (arow j) = A top j) :
    ∃ (Nlow : Matrix {j // j ≠ bot} {i // i ≠ top} L) (u v : s → L),
      u bot = 1 ∧ v top = 1 ∧
      (∀ j, f (u j) = poleCol top bot A (minorInverse D top bot) j) ∧
      (∀ i, f (v i) = poleRow top bot A (minorInverse D top bot) i) ∧
      Nlow.map f = minorInverse D top bot ∧
      embeddedNegativeInverse rows cols D =
        (embeddedNegativeInverse (rowsWithout rows top) (colsWithout cols bot) Nlow).map f +
          D bot top • (embeddedNegativeInverse rows cols (Matrix.vecMulVec u v)).map f := by
  obtain ⟨hMN, hNM⟩ := minorOf_mul_minorInverse A D hAD hDA top bot hc
  rw [← hM] at hMN hNM
  let e : {j // j ≠ bot} ≃ {i // i ≠ top} :=
    Equiv.subtypeEquiv (Equiv.swap bot top) (fun a => by
      rw [ne_eq, ne_eq, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right])
  obtain ⟨Nlow, hNlow⟩ := exists_lower_inverse f e Mlow (minorInverse D top bot) hMN hNM
  let u : s → L := fun j =>
    if h : j ≠ bot then -∑ i : {i // i ≠ top}, Nlow ⟨j, h⟩ i * acol i else 1
  let v : s → L := fun i =>
    if h : i ≠ top then -∑ j : {j // j ≠ bot}, arow j * Nlow j ⟨i, h⟩ else 1
  have hu : poleCol top bot A (minorInverse D top bot) = fun j => f (u j) := by
    funext j
    by_cases h : j ≠ bot
    · simp only [poleCol, u, dif_pos h, map_neg, map_sum, map_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hNlow, hacol]; rfl
    · have h' : j = bot := not_not.mp h
      simp [poleCol, u, h', map_one]
  have hv : poleRow top bot A (minorInverse D top bot) = fun i => f (v i) := by
    funext i
    by_cases h : i ≠ top
    · simp only [poleRow, v, dif_pos h, map_neg, map_sum, map_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hNlow, harow]; rfl
    · have h' : i = top := not_not.mp h
      simp [poleRow, v, h', map_one]
  have hdec : D = (extendZero top bot Nlow).map f +
      D bot top • (Matrix.vecMulVec u v).map f := by
    ext j i
    have h := inverse_decomp A D hAD hDA top bot hc j i
    rw [hu, hv] at h
    rw [h]
    simp only [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, map_mul]
    congr 1
    · simp only [extendZero, Matrix.of_apply]
      split_ifs with hh
      · rw [← hNlow]; rfl
      · simp
  refine ⟨Nlow, u, v, by simp [u], by simp [v], fun j => (congrFun hu j).symm,
    fun i => (congrFun hv i).symm, hNlow, ?_⟩
  conv_lhs => rw [hdec]
  rw [embed_add, embed_smul, ← live_cap_embedded_map, ← live_cap_embedded_map,
    ← embed_extendZero]

end Split

end SkewRestorationBash
