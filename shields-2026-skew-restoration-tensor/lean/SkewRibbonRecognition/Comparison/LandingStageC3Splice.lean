-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingStageC3Splice.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingStageC3Splice.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingStageC3Splice.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingGradientJ

/-!
# The cutoff-two current of one coarse diagram is its cell-splice difference

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`: "at cutoff two, duplicate-row
and duplicate-column cancellation gives `J_2 = s_{V ◁ CELL} - s_{CELL ◁ V}`".

For flag lists `x` (rows) and `y` (columns) and a letter function `R`, the matrix of the diagram is
`R (x i - y l)` and `cwAdj` is its adjugate entry at the flags `(j, k)`, zero at an absent flag.
With the row flag `M` and the column flag `0` present, the Jacobi current
`J_2 = ∑ C_{2,D} R_{D+1}` of the adjugate array is

* `jacobi_two_cwAdj`: the determinant of the matrix with the column flag `0` replaced by `-1`
  (the splice `V ◁ CELL` up to a common shift) minus the determinant of the matrix with the row flag
  `M` replaced by `M + 1` (the splice `CELL ◁ V`).

The column flag `1` and the row flag `M - 1` contribute duplicate determinants.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Finset Matrix

section Splice

variable {K : Type*} [CommRing K] {N : ℕ}

/-- The matrix of a diagram with row flags `x`, column flags `y` and letters `R`. -/
def cwMatrix (x y : Fin N → ℤ) (R : ℤ → K) : Matrix (Fin N) (Fin N) K :=
  Matrix.of fun i l => R (x i - y l)

/-- The adjugate entry at the row flag `j` and the column flag `k`, zero at an absent flag. -/
noncomputable def cwAdj (x y : Fin N → ℤ) (R : ℤ → K) (j k : ℤ) : K := by
  classical
  exact if hx : ∃ i, x i = j then
    if hy : ∃ l, y l = k then adjugate (cwMatrix x y R) hy.choose hx.choose else 0
  else 0

theorem cwAdj_apply (x y : Fin N → ℤ) (R : ℤ → K) (hx : Function.Injective x)
    (hy : Function.Injective y) (i l : Fin N) :
    cwAdj x y R (x i) (y l) = adjugate (cwMatrix x y R) l i := by
  classical
  have h1 : ∃ i', x i' = x i := ⟨i, rfl⟩
  have h2 : ∃ l', y l' = y l := ⟨l, rfl⟩
  unfold cwAdj
  rw [dif_pos h1, dif_pos h2]
  rw [hx h1.choose_spec, hy h2.choose_spec]

theorem cwAdj_absent_row (x y : Fin N → ℤ) (R : ℤ → K) (j k : ℤ) (h : ¬ ∃ i, x i = j) :
    cwAdj x y R j k = 0 := by
  unfold cwAdj
  rw [dif_neg h]

theorem cwAdj_absent_col (x y : Fin N → ℤ) (R : ℤ → K) (j k : ℤ) (h : ¬ ∃ l, y l = k) :
    cwAdj x y R j k = 0 := by
  unfold cwAdj
  by_cases hx : ∃ i, x i = j
  · rw [dif_pos hx, dif_neg h]
  · rw [dif_neg hx]

/-- A sum over `Finset.range M` of a function supported on the image of the flags is the sum over
the flags. -/
theorem sum_range_flags (y : Fin N → ℤ) (hy : Function.Injective y) (M : ℕ)
    (hyr : ∀ l, 0 ≤ y l ∧ y l < M) (f : ℕ → K) (hz : ∀ k : ℕ, (¬ ∃ l, y l = k) → f k = 0) :
    ∑ k ∈ Finset.range M, f k = ∑ l, f (y l).toNat := by
  classical
  have hinj : Function.Injective (fun l => (y l).toNat) := by
    intro a b h
    apply hy
    have := hyr a
    have := hyr b
    simp only at h
    omega
  rw [← Finset.sum_image (f := f) (s := Finset.univ) (g := fun l => (y l).toNat)
    (fun a _ b _ h => hinj h)]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro k hk
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hk
    rw [Finset.mem_range]
    have := hyr l
    omega
  · intro k _ hk
    apply hz
    rintro ⟨l, hl⟩
    apply hk
    refine Finset.mem_image.mpr ⟨l, Finset.mem_univ _, ?_⟩
    omega

theorem sum_Icc_flags (x : Fin N → ℤ) (hx : Function.Injective x) (M : ℕ)
    (hxr : ∀ i, 1 ≤ x i ∧ x i ≤ M) (f : ℕ → K) (hz : ∀ j : ℕ, (¬ ∃ i, x i = j) → f j = 0) :
    ∑ j ∈ Finset.Icc 1 M, f j = ∑ i, f (x i).toNat := by
  classical
  have hinj : Function.Injective (fun i => (x i).toNat) := by
    intro a b h
    apply hx
    have := hxr a
    have := hxr b
    simp only at h
    omega
  rw [← Finset.sum_image (f := f) (s := Finset.univ) (g := fun i => (x i).toNat)
    (fun a _ b _ h => hinj h)]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro j hj
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hj
    rw [Finset.mem_Icc]
    have := hxr i
    omega
  · intro j _ hj
    apply hz
    rintro ⟨i, hi⟩
    apply hj
    refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
    omega

/-- The double sum over the array flags is the double sum over the flag indices. -/
theorem sum_cwAdj (x y : Fin N → ℤ) (R : ℤ → K) (hx : Function.Injective x)
    (hy : Function.Injective y) (M : ℕ) (hxr : ∀ i, 1 ≤ x i ∧ x i ≤ M)
    (hyr : ∀ l, 0 ≤ y l ∧ y l < M) (g : ℕ → ℕ → K) :
    ∑ j ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range M, cwAdj x y R j k * g j k
      = ∑ i, ∑ l, adjugate (cwMatrix x y R) l i * g (x i).toNat (y l).toNat := by
  rw [sum_Icc_flags x hx M hxr (fun j => ∑ k ∈ Finset.range M, cwAdj x y R j k * g j k)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_range_flags y hy M hyr (fun k => cwAdj x y R ((x i).toNat : ℤ) k * g (x i).toNat k)]
    · refine Finset.sum_congr rfl fun l _ => ?_
      have hxi : (((x i).toNat : ℕ) : ℤ) = x i := by have := hxr i; omega
      have hyl : (((y l).toNat : ℕ) : ℤ) = y l := by have := hyr l; omega
      rw [hxi, hyl, cwAdj_apply x y R hx hy]
    · intro k hk
      rw [cwAdj_absent_col x y R _ _ hk, zero_mul]
  · intro j hj
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [cwAdj_absent_row x y R _ _ hj, zero_mul]

/-- Expanding along a column: `∑_i adj(l, i) v_i = det (A with column l replaced by v)`. -/
theorem sum_adjugate_col (A : Matrix (Fin N) (Fin N) K) (v : Fin N → K) (l : Fin N) :
    ∑ i, adjugate A l i * v i = det (A.updateCol l v) := by
  rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
  simp [Matrix.mulVec, dotProduct]

/-- Expanding along a row: `∑_l adj(l, i) u_l = det (A with row i replaced by u)`. -/
theorem sum_adjugate_row (A : Matrix (Fin N) (Fin N) K) (u : Fin N → K) (i : Fin N) :
    ∑ l, adjugate A l i * u l = det (A.updateRow i u) := by
  have h := sum_adjugate_col Aᵀ u i
  rw [Matrix.updateCol_transpose, Matrix.det_transpose, ← Matrix.adjugate_transpose] at h
  rw [← h]
  simp [Matrix.transpose_apply]

/-- The cutoff-two current as a double sum over the flag indices. -/
theorem jacobi_two_eq_sum (x y : Fin N → ℤ) (R : ℤ → K) (hx : Function.Injective x)
    (hy : Function.Injective y) (M : ℕ) (hxr : ∀ i, 1 ≤ x i ∧ x i ≤ M)
    (hyr : ∀ l, 0 ≤ y l ∧ y l < M) :
    jacobiForm (fun j k : ℕ => cwAdj x y R j k) (fun l : ℤ => if 1 ≤ l then R l else 0) M 2
      = ∑ i, ∑ l, adjugate (cwMatrix x y R) l i *
          (((if y l < 2 then 1 else 0) - (if (M : ℤ) - 2 < x i then 1 else 0)) *
            (fun l : ℤ => if 1 ≤ l then R l else 0) (x i - y l + 1)) := by
  unfold jacobiForm
  rw [sum_cwAdj x y R hx hy M hxr hyr]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  have hxi : (((x i).toNat : ℕ) : ℤ) = x i := by have := hxr i; omega
  have hyl : (((y l).toNat : ℕ) : ℤ) = y l := by have := hyr l; omega
  have h1 : ((y l).toNat < 2) ↔ y l < 2 := by have := hyr l; omega
  rw [hxi, hyl]
  have e : x i - y l + ((2 : ℕ) : ℤ) - 1 = x i - y l + 1 := by push_cast; ring
  rw [e]
  simp only [h1, Nat.cast_ofNat]

/-- **The cutoff-two current of a coarse diagram is its cell-splice difference.**  With the row flag
`M` and the column flag `0` present, `J_2 = ∑ C_{2,D} R_{D+1}` of the adjugate array of the matrix
`R (x_i - y_l)` is the determinant with the column flag `0` replaced by `-1` (so that the rows move
up by one: `V ◁ CELL`) minus the determinant with the row flag `M` replaced by `M + 1`
(`CELL ◁ V`). -/
theorem jacobi_two_cwAdj (x y : Fin N → ℤ) (R : ℤ → K) (hx : Function.Injective x)
    (hy : Function.Injective y) (M : ℕ) (hM : 2 ≤ M) (hxr : ∀ i, 1 ≤ x i ∧ x i ≤ M)
    (hyr : ∀ l, 0 ≤ y l ∧ y l < M) (i0 l0 : Fin N) (hi0 : x i0 = M) (hl0 : y l0 = 0) :
    jacobiForm (fun j k : ℕ => cwAdj x y R j k) (fun l : ℤ => if 1 ≤ l then R l else 0) M 2
      = det ((cwMatrix x y R).updateCol l0 (fun i => R (x i + 1)))
        - det ((cwMatrix x y R).updateRow i0 (fun l => R (M + 1 - y l))) := by
  classical
  rw [jacobi_two_eq_sum x y R hx hy M hxr hyr]
  set A := cwMatrix x y R with hA
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · -- the column part
    rw [Finset.sum_comm, ← sum_adjugate_col A _ l0]
    rw [Finset.sum_eq_single l0]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : y l0 < 2 := by omega
      have h2 := hxr i
      rw [if_pos h1, if_pos (by omega)]
      simp only [one_mul, hl0, sub_zero]
    · intro l _ hne
      have hyl1 : y l = 1 ∨ 2 ≤ y l := by
        have := hyr l
        have : y l ≠ 0 := fun h => hne (hy (h.trans hl0.symm))
        omega
      rcases hyl1 with h | h
      · have key : ∑ i, adjugate A l i * A i l0 = 0 := by
          have := congrFun (congrFun (Matrix.adjugate_mul A) l) l0
          simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at this
          rw [if_neg hne, mul_zero] at this
          exact this
        rw [← key]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h2 := hxr i
        rw [if_pos (by omega), h, hA]
        simp only [cwMatrix, Matrix.of_apply, hl0, sub_zero]
        rw [if_pos (by omega)]
        simp
      · refine Finset.sum_eq_zero fun i _ => ?_
        rw [if_neg (by omega)]
        simp
    · simp
  · rw [Finset.sum_eq_single i0]
    · rw [← sum_adjugate_row A _ i0]
      refine Finset.sum_congr rfl fun l _ => ?_
      have h2 := hyr l
      rw [if_pos (by omega), hi0]
      simp only [one_mul]
      rw [if_pos (by omega)]
      congr 2
      omega
    · intro i _ hne
      have hxi : x i = M - 1 ∨ x i < M - 1 := by
        have := hxr i
        have : x i ≠ M := fun h => hne (hx (h.trans hi0.symm))
        omega
      rcases hxi with h | h
      · have key : ∑ l, adjugate A l i * A i0 l = 0 := by
          have := congrFun (congrFun (Matrix.mul_adjugate A) i0) i
          simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at this
          rw [if_neg (Ne.symm hne), mul_zero] at this
          rw [← this]
          exact Finset.sum_congr rfl fun l _ => mul_comm _ _
        rw [← key]
        refine Finset.sum_congr rfl fun l _ => ?_
        have h2 := hyr l
        rw [if_pos (by omega), hA]
        simp only [cwMatrix, Matrix.of_apply, hi0, one_mul]
        rw [if_pos (by omega)]
        congr 2
        omega
      · refine Finset.sum_eq_zero fun l _ => ?_
        rw [if_neg (by omega)]
        simp
    · simp

end Splice

end SkewRibbonRecognition.Comparison
