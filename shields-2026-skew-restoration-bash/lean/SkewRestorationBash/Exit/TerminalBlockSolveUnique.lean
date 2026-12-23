/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TerminalSpectrumActual

/-!
# The square block solve is unique (`a12terminal:spectrum`)

For a square retained board `(rows, cols)` with `B H_{rows,cols} = 1`, a vector `y` supported on
the output columns whose retained row equations `V_{rows i} + ∑_x H_{rows i,x} y_x = 0` hold equals
`P V`, where `P` is the embedded negative inverse.  The scalars of `H` and `B` act on the
coefficient ring through a ring map.
-/

namespace SkewRestorationBash

open Matrix

variable {ι I C K S : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [Fintype C] [DecidableEq C] [Field K]
  [CommRing S]

omit [DecidableEq C] in
theorem embedded_apply_sum (rows : I ↪ ι) (cols : C ↪ ι) (B : Matrix C I K) (x j : ι) :
    embeddedNegativeInverse rows cols B x j =
      -∑ c, ∑ r, (if cols c = x then 1 else 0) * B c r * (if rows r = j then 1 else 0) := by
  rw [embedded_eq']
  simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
    Matrix.one_apply, id]
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]

omit [DecidableEq C] in
theorem embedded_dot (c : K →+* S) (rows : I ↪ ι) (cols : C ↪ ι) (B : Matrix C I K)
    (V : ι → S) (x : ι) :
    ∑ j, c (embeddedNegativeInverse rows cols B x j) * V j =
      -∑ c', ∑ r, (if cols c' = x then (1 : S) else 0) * (c (B c' r) * V (rows r)) := by
  simp only [embedded_apply_sum, map_neg, map_sum, map_mul, neg_mul, Finset.sum_neg_distrib,
    Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases h : cols c' = x
  · simp [h]
  · simp [h]

theorem block_solve_unique (c : K →+* S) (rows : I ↪ ι) (cols : C ↪ ι) (H : Matrix ι ι K)
    (B : Matrix C I K) (hBA : B * H.submatrix rows cols = 1) (y V : ι → S)
    (hsupp : ∀ x, x ∉ Set.range cols → y x = 0)
    (hrow : ∀ i, V (rows i) + ∑ x, c (H (rows i) x) * y x = 0) (x : ι) :
    y x = ∑ j, c (embeddedNegativeInverse rows cols B x j) * V j := by
  classical
  by_cases hx : x ∈ Set.range cols
  · obtain ⟨c0, rfl⟩ := hx
    rw [embedded_dot]
    have hsum : ∀ r, ∑ x, c (H (rows r) x) * y x = ∑ c', c (H (rows r) (cols c')) * y (cols c') := by
      intro r
      rw [← Finset.sum_image (f := fun x => c (H (rows r) x) * y x) (g := cols)
        (fun a _ b _ h => cols.injective h)]
      refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_).symm
      have : x ∉ Set.range cols := fun ⟨a, ha⟩ => hx (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩)
      rw [hsupp x this, mul_zero]
    have hV : ∀ r, V (rows r) = -∑ c', c (H (rows r) (cols c')) * y (cols c') := by
      intro r
      have := hrow r
      rw [hsum r] at this
      exact eq_neg_of_add_eq_zero_left this
    have h1 : ∀ c', ∑ r, (if cols c' = cols c0 then (1 : S) else 0) * (c (B c' r) * V (rows r)) =
        if c' = c0 then ∑ r, c (B c0 r) * V (rows r) else 0 := by
      intro c'
      by_cases h : c' = c0
      · subst h; simp
      · have : cols c' ≠ cols c0 := fun h' => h (cols.injective h')
        simp [this, h]
    simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [hV, mul_neg, Finset.sum_neg_distrib, neg_neg]
    have h2 : ∑ r, c (B c0 r) * ∑ c', c (H (rows r) (cols c')) * y (cols c') =
        ∑ c', c ((B * H.submatrix rows cols) c0 c') * y (cols c') := by
      simp only [Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul,
        Matrix.submatrix_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun r _ => by ring
    rw [h2, hBA]
    simp [Matrix.one_apply]
  · rw [hsupp x hx]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [embedded_zero_of_not_out _ _ _ hx, map_zero, zero_mul]

end SkewRestorationBash
