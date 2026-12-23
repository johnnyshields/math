/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultiplePackedIdentity
import SkewRestorationBash.OrdinaryStrideProjection
import SkewRestorationBash.PhysicalRawShift

/-!
# The adjacent projected derivative of a normalized inverse, over any coefficient ring

For a normalized inverse `Q = G⁻¹ P G` in a Toeplitz gauge `G = T(g)`, with `P` solving the Riccati
equation of a Toeplitz raw matrix `T(h)` and `δ` a derivation, the derivative is
`Q T(δh) Q + Q C - C Q` with `C = G⁻¹ ∂G` again Toeplitz.  The true input-left and output-right cuts
of two windows at distance `ell` project that to the adjacent edge
`pathEdge T(δh(ell + ·)) C(ell + ·) Q_a Q_b`, with no exceptional row, when the shift and the
connection have zero prefix below `ell`.  The argument uses only a commutative ring and a
derivation: no valuation.  It is the residue-field counterpart of
`physical_central_edge_with_earlier_row`, with an arbitrary Toeplitz shift in place of the single
physical shift.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open Shields

section Project

variable {R : Type*} [CommRing R] {N a m ell : ℕ}

private theorem toeplitz_project_quadratic (Q S : Matrix (Fin N) (Fin N) R) (ha : a + m ≤ N)
    (hb : a + ell + m ≤ N)
    (hLeft : ∀ (k : Fin N) (j : Fin m), k.val < a → Q k (strideWindow ha j) = 0)
    (hRight : ∀ (i : Fin m) (k : Fin N), a + ell + m ≤ k.val → Q (strideWindow hb i) k = 0)
    (hShift : ∀ i j : Fin N, i.val < j.val + ell → S i j = 0) :
    (Q * S * Q).submatrix (strideWindow hb) (strideWindow ha) =
      Q.submatrix (strideWindow hb) (strideWindow hb) *
        S.submatrix (strideWindow hb) (strideWindow ha) *
        Q.submatrix (strideWindow ha) (strideWindow ha) := by
  have hsum {f : Fin N → R} {c : ℕ} (h : c + m ≤ N)
      (hz : ∀ i : Fin N, i.val < c ∨ c + m ≤ i.val → f i = 0) :
      (∑ i, f i) = ∑ j : Fin m, f (strideWindow h j) := by
    have hinj : Function.Injective (strideWindow h) := by
      intro i j hij
      apply Fin.ext
      have he := congrArg Fin.val hij
      change c + i.val = c + j.val at he
      omega
    calc
      _ = ∑ i ∈ (Finset.univ : Finset (Fin m)).image (strideWindow h), f i := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hz i ?_
        by_contra hn
        have hx : i.val - c < m := by omega
        apply hi
        refine Finset.mem_image.mpr ⟨⟨i.val - c, hx⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext
        change c + (i.val - c) = i.val
        omega
      _ = _ := Finset.sum_image hinj.injOn
  apply Matrix.ext
  intro i j
  calc
    _ = ∑ x : Fin N, ∑ y : Fin N,
        Q (strideWindow hb i) x * S x y * Q y (strideWindow ha j) := by
      simp only [Matrix.submatrix_apply, Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_comm
    _ = ∑ x : Fin m, ∑ y : Fin N,
        Q (strideWindow hb i) (strideWindow hb x) * S (strideWindow hb x) y *
          Q y (strideWindow ha j) := by
      apply hsum hb
      intro x hx
      refine Finset.sum_eq_zero fun y _ => ?_
      rcases hx with hx | hx
      · by_cases hy : y.val < a
        · rw [hLeft y j hy, mul_zero]
        · rw [hShift x y (by omega), mul_zero, zero_mul]
      · rw [hRight i x hx, zero_mul, zero_mul]
    _ = ∑ x : Fin m, ∑ y : Fin m,
        Q (strideWindow hb i) (strideWindow hb x) * S (strideWindow hb x) (strideWindow ha y) *
          Q (strideWindow ha y) (strideWindow ha j) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      apply hsum ha
      intro y hy
      rcases hy with hy | hy
      · rw [hLeft y j hy, mul_zero]
      · have hx : (strideWindow hb x).val < y.val + ell := by
          change a + ell + x.val < y.val + ell
          have := x.isLt
          omega
        rw [hShift _ _ hx, mul_zero, zero_mul]
    _ = _ := by
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, Finset.sum_mul]
      exact Finset.sum_comm

private theorem toeplitz_project_connections (Q W : Matrix (Fin N) (Fin N) R) (ha : a + m ≤ N)
    (hb : a + ell + m ≤ N)
    (hLeft : ∀ (k : Fin N) (j : Fin m), k.val < a → Q k (strideWindow ha j) = 0)
    (hRight : ∀ (i : Fin m) (k : Fin N), a + ell + m ≤ k.val → Q (strideWindow hb i) k = 0)
    (hShift : ∀ i j : Fin N, i.val < j.val + ell → W i j = 0) :
    (Q * W).submatrix (strideWindow hb) (strideWindow ha) =
        Q.submatrix (strideWindow hb) (strideWindow hb) *
          W.submatrix (strideWindow hb) (strideWindow ha) ∧
      (W * Q).submatrix (strideWindow hb) (strideWindow ha) =
        W.submatrix (strideWindow hb) (strideWindow ha) *
          Q.submatrix (strideWindow ha) (strideWindow ha) := by
  have hsum {f : Fin N → R} {c : ℕ} (h : c + m ≤ N)
      (hz : ∀ i : Fin N, i.val < c ∨ c + m ≤ i.val → f i = 0) :
      (∑ i, f i) = ∑ j : Fin m, f (strideWindow h j) := by
    have hinj : Function.Injective (strideWindow h) := by
      intro i j hij
      apply Fin.ext
      have he := congrArg Fin.val hij
      change c + i.val = c + j.val at he
      omega
    calc
      _ = ∑ i ∈ (Finset.univ : Finset (Fin m)).image (strideWindow h), f i := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hz i ?_
        by_contra hn
        have hx : i.val - c < m := by omega
        apply hi
        refine Finset.mem_image.mpr ⟨⟨i.val - c, hx⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext
        change c + (i.val - c) = i.val
        omega
      _ = _ := Finset.sum_image hinj.injOn
  constructor
  · apply Matrix.ext
    intro i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    apply hsum hb
    intro k hk
    rcases hk with hk | hk
    · have he : k.val < (strideWindow ha j).val + ell := by
        change k.val < a + j.val + ell
        omega
      rw [hShift _ _ he, mul_zero]
    · rw [hRight i k hk, zero_mul]
  · apply Matrix.ext
    intro i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    apply hsum ha
    intro k hk
    rcases hk with hk | hk
    · rw [hLeft k j hk, mul_zero]
    · have he : (strideWindow hb i).val < k.val + ell := by
        change a + ell + i.val < k.val + ell
        have := i.isLt
        omega
      rw [hShift _ _ he, zero_mul]

private theorem toeplitz_low_prefix (s : ℕ → R) (hs0 : ∀ r < ell, s r = 0) (i j : Fin N)
    (h : i.val < j.val + ell) : toeplitzLower s N i j = 0 := by
  rw [toeplitzLower_apply]
  by_cases he : j.val ≤ i.val
  · rw [ite_eq_left he, hs0 _ (by omega)]
  · rw [ite_eq_right he]

/-- **Adjacent projection with Toeplitz shift and connection.**  The true input-left and
output-right cuts of two windows at distance `ell` reduce the quadratic term and both connection
terms to the windows' own blocks, with the shift and connection read at lags `ell + r`. -/
theorem toeplitz_stride_project (Q : Matrix (Fin N) (Fin N) R) (s c : ℕ → R)
    (ha : a + m ≤ N) (hb : a + ell + m ≤ N)
    (hLeft : ∀ (k : Fin N) (j : Fin m), k.val < a → Q k (strideWindow ha j) = 0)
    (hRight : ∀ (i : Fin m) (k : Fin N), a + ell + m ≤ k.val → Q (strideWindow hb i) k = 0)
    (hs0 : ∀ r < ell, s r = 0) (hc0 : ∀ r < ell, c r = 0) :
    (Q * toeplitzLower s N * Q + Q * toeplitzLower c N - toeplitzLower c N * Q).submatrix
        (strideWindow hb) (strideWindow ha) =
      pathEdge (toeplitzLower (fun r => s (ell + r)) m) (toeplitzLower (fun r => c (ell + r)) m)
        (Q.submatrix (strideWindow ha) (strideWindow ha))
        (Q.submatrix (strideWindow hb) (strideWindow hb)) := by
  have hquad := toeplitz_project_quadratic Q _ ha hb hLeft hRight (toeplitz_low_prefix s hs0)
  obtain ⟨hl, hr⟩ := toeplitz_project_connections Q _ ha hb hLeft hRight
    (toeplitz_low_prefix c hc0)
  rw [ordinary_stride_connection_project s ha hb hs0] at hquad
  rw [ordinary_stride_connection_project c ha hb hc0] at hl hr
  apply Matrix.ext
  intro i j
  simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.sub_apply]
  change ((Q * toeplitzLower s N * Q).submatrix (strideWindow hb) (strideWindow ha)) i j +
    ((Q * toeplitzLower c N).submatrix (strideWindow hb) (strideWindow ha)) i j -
    ((toeplitzLower c N * Q).submatrix (strideWindow hb) (strideWindow ha)) i j = _
  rw [hquad, hl, hr]
  simp only [pathEdge, Matrix.add_apply, Matrix.sub_apply]

end Project

section Derivative

variable {R K : Type*} [CommSemiring R] [CommRing K] [Algebra R K] {N : ℕ}

/-- **The derivative of a normalized inverse in a Toeplitz gauge.**  With `P` solving the Riccati
equation of the Toeplitz raw matrix `T(h)`, the derivative of `Q = G⁻¹ P G` is
`Q T(δh) Q + Q C - C Q`, with `C = T(c)`, `c = g⁻¹ ⋆ δg`. -/
theorem normalized_derivative_toeplitz (δ : Derivation R K K) (g : ℕ → K) (hg0 : g 0 = 1)
    (h : ℕ → K) (P : Matrix (Fin N) (Fin N) K)
    (hP : matrixDerivative δ P = P * matrixDerivative δ (toeplitzLower h N) * P) :
    let G := toeplitzGaugeUnit N hg0
    let Q := normalizedInverse G P
    let c := convCoeff (recipCoeff g) (fun k => δ (g k))
    matrixDerivative δ Q =
      Q * toeplitzLower (fun k => δ (h k)) N * Q + Q * toeplitzLower c N -
        toeplitzLower c N * Q := by
  intro G Q c
  have hder := normalized_inverse_derivative δ G P
  have hC : (↑G⁻¹ : Matrix (Fin N) (Fin N) K) * matrixDerivative δ (↑G : Matrix (Fin N) (Fin N) K) =
      toeplitzLower c N := by
    change toeplitzLower (recipCoeff g) N * matrixDerivative δ (toeplitzLower g N) = _
    rw [matrixDerivative_toeplitzLower, toeplitzLower_mul]
  rw [hC, hP] at hder
  have hcomm : Commute (↑G : Matrix (Fin N) (Fin N) K) (toeplitzLower (fun k => δ (h k)) N) :=
    toeplitzLower_commute _ _ _
  have hdh : matrixDerivative δ (toeplitzLower h N) = toeplitzLower (fun k => δ (h k)) N :=
    matrixDerivative_toeplitzLower δ h N
  rw [hdh] at hder
  have hT2 : (↑G : Matrix (Fin N) (Fin N) K) * toeplitzLower (fun k => δ (h k)) N *
      (↑G⁻¹ : Matrix (Fin N) (Fin N) K) = toeplitzLower (fun k => δ (h k)) N := by
    rw [hcomm.eq, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  have e1 : Q * toeplitzLower (fun k => δ (h k)) N * Q =
      (↑G⁻¹ : Matrix (Fin N) (Fin N) K) * P *
        ((↑G : Matrix (Fin N) (Fin N) K) * toeplitzLower (fun k => δ (h k)) N *
          (↑G⁻¹ : Matrix (Fin N) (Fin N) K)) * P * (↑G : Matrix (Fin N) (Fin N) K) := by
    change normalizedInverse G P * _ * normalizedInverse G P = _
    unfold normalizedInverse
    simp only [Matrix.mul_assoc]
  rw [hT2] at e1
  have hmid : normalizedInverse G (P * toeplitzLower (fun k => δ (h k)) N * P) =
      Q * toeplitzLower (fun k => δ (h k)) N * Q := by
    rw [e1]
    unfold normalizedInverse
    simp only [Matrix.mul_assoc]
  rw [hmid] at hder
  change matrixDerivative δ (normalizedInverse G P) = _
  rw [hder]
  change _ + (Q * toeplitzLower c N - toeplitzLower c N * Q) = _
  abel

/-- **The adjacent projected derivative in the residue.**  For a normalized inverse in a Toeplitz
gauge and a tested derivation, the derivative at two windows at distance `ell` with the true cuts is
the path edge with the shift and connection read at lags `ell + r`. -/
theorem residue_adjacent_edge (δ : Derivation R K K) (g : ℕ → K) (hg0 : g 0 = 1)
    (h : ℕ → K) (P : Matrix (Fin N) (Fin N) K)
    (hP : matrixDerivative δ P = P * matrixDerivative δ (toeplitzLower h N) * P)
    {a m ell : ℕ} (ha : a + m ≤ N) (hb : a + ell + m ≤ N)
    (hLeft : ∀ (k : Fin N) (j : Fin m), k.val < a →
      normalizedInverse (toeplitzGaugeUnit N hg0) P k (strideWindow ha j) = 0)
    (hRight : ∀ (i : Fin m) (k : Fin N), a + ell + m ≤ k.val →
      normalizedInverse (toeplitzGaugeUnit N hg0) P (strideWindow hb i) k = 0)
    (hs0 : ∀ r < ell, δ (h r) = 0)
    (hc0 : ∀ r < ell, convCoeff (recipCoeff g) (fun k => δ (g k)) r = 0) :
    (matrixDerivative δ (normalizedInverse (toeplitzGaugeUnit N hg0) P)).submatrix
        (strideWindow hb) (strideWindow ha) =
      pathEdge (toeplitzLower (fun r => δ (h (ell + r))) m)
        (toeplitzLower (fun r => convCoeff (recipCoeff g) (fun k => δ (g k)) (ell + r)) m)
        ((normalizedInverse (toeplitzGaugeUnit N hg0) P).submatrix
          (strideWindow ha) (strideWindow ha))
        ((normalizedInverse (toeplitzGaugeUnit N hg0) P).submatrix
          (strideWindow hb) (strideWindow hb)) := by
  have hd := normalized_derivative_toeplitz δ g hg0 h P hP
  have hproj := toeplitz_stride_project (normalizedInverse (toeplitzGaugeUnit N hg0) P)
    (fun k => δ (h k)) (convCoeff (recipCoeff g) (fun k => δ (g k))) ha hb hLeft hRight hs0 hc0
  simp only at hd
  rw [hd]
  exact hproj

end Derivative

end SkewRestorationBash
