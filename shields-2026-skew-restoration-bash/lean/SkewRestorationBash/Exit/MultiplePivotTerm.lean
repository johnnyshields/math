/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultiplePairBlocks

/-!
# The intervening pivot does not reach the edge block

Two adjacent windows at distance `ell` have a head and a pivot column `A` between them.  The
packed identity on the column of a spectator with driver `u` in the first window reads, in the rows
below the end cut of the second window, `S(i,u) + π S(i,A) = S'(i,u) + π S'(i,A)`.  Differentiating
it along a derivation `δ` that fixes `π` and has shift and connection vanishing below lag `ell`
gives the equality of the derivatives on the edge block, because the derivative of every reading
vanishes in the column `A` in those rows: the two inner cuts leave no path from a row of the second
window to `A` through a product that starts at lag `ell` or later.
-/

open scoped Matrix

namespace SkewRestorationBash

open Shields

section Pivot

variable {R K : Type*} [CommSemiring R] [CommRing K] [Algebra R K]
  {δ : Derivation R K K} {h : ℕ → K} {N a m ell : ℕ} {ha : a + m ≤ N} {hb : a + ell + m ≤ N}

/-- A lower Toeplitz matrix of a series vanishing below `ell` has no entry within `ell` of the
diagonal. -/
theorem toeplitzLower_zero_of_lag {f : ℕ → K} {n : ℕ} (hf : ∀ r < ell, f r = 0)
    (i j : Fin n) (hij : i.val < j.val + ell) : toeplitzLower f n i j = 0 := by
  rw [toeplitzLower_apply]
  split_ifs with hle
  · exact hf _ (by omega)
  · rfl

/-- **The derivative of a reading vanishes in a column behind the inner cut, in the rows below
the outer cut.**  The reading has cuts at `c1` and at `c1 + ell`; its tested derivation has shift
and connection vanishing below lag `ell`. -/
theorem derivative_head_column_zero (D : ReadingData R K δ h N a m ell ha hb)
    (hs0 : ∀ r < ell, δ (h r) = 0) {c1 : ℕ}
    (hc1 : HasPhysicalInverseCut D.Q c1) (hc2 : HasPhysicalInverseCut D.Q (c1 + ell))
    (i A : Fin N) (hA : c1 ≤ A.val) (hi : i.val < c1 + ell) :
    matrixDerivative δ D.Q i A = 0 := by
  have hd := normalized_derivative_toeplitz δ D.g D.g0 h D.P D.riccati
  simp only at hd
  change matrixDerivative δ (normalizedInverse (toeplitzGaugeUnit N D.g0) D.P) i A = 0
  rw [hd]
  set Q := normalizedInverse (toeplitzGaugeUnit N D.g0) D.P with hQ
  have hQc1 : HasPhysicalInverseCut Q c1 := hc1
  have hQc2 : HasPhysicalInverseCut Q (c1 + ell) := hc2
  set T := toeplitzLower (fun k => δ (h k)) N with hT
  set C := toeplitzLower (fun r => convCoeff (recipCoeff D.g) (fun k => δ (D.g k)) r) N with hC
  have hTz : ∀ x y : Fin N, x.val < y.val + ell → T x y = 0 := fun x y hxy =>
    toeplitzLower_zero_of_lag (f := fun k => δ (h k)) (fun r hr => by simp [hs0 r hr]) x y hxy
  have hCz : ∀ x y : Fin N, x.val < y.val + ell → C x y = 0 := fun x y hxy =>
    toeplitzLower_zero_of_lag (f := fun r => convCoeff (recipCoeff D.g) (fun k => δ (D.g k)) r)
      (fun r hr => D.prefix_zero r hr) x y hxy
  have e1 : (Q * T * Q) i A = 0 := by
    simp only [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hb1 : b.val < c1
    · rw [hQc1 b A hb1 hA, mul_zero]
    · by_cases hx : x.val < b.val + ell
      · rw [hTz x b hx, mul_zero, zero_mul]
      · rw [hQc2 i x hi (by omega), zero_mul, zero_mul]
  have e2 : (Q * C) i A = 0 := by
    simp only [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb1 : b.val < A.val + ell
    · rw [hCz b A hb1, mul_zero]
    · rw [hQc2 i b hi (by omega), zero_mul]
  have e3 : (C * Q) i A = 0 := by
    simp only [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : i.val < x.val + ell
    · rw [hCz i x hx, zero_mul]
    · rw [hQc1 x A (by omega) hA, mul_zero]
  simp only [Matrix.add_apply, Matrix.sub_apply, e1, e2, e3]
  ring

/-- Sum of two matrices with a cut has the cut. -/
theorem hasCut_add {M₁ M₂ : Matrix (Fin N) (Fin N) K} {c : ℕ} (h₁ : HasPhysicalInverseCut M₁ c)
    (h₂ : HasPhysicalInverseCut M₂ c) : HasPhysicalInverseCut (M₁ + M₂) c := by
  intro i j hi hj
  rw [Matrix.add_apply, h₁ i j hi hj, h₂ i j hi hj, add_zero]

/-- **The derivative of a column product with a cut, for a column fixed by the derivation.**  For
a matrix `M` with the outer cut whose derivative vanishes in the pivot column `A`, applying `δ` to
`(M v) i` leaves the single term `δ (M i u)`. -/
theorem derivative_column_product (M : Matrix (Fin N) (Fin N) K) {cut : ℕ}
    (hM : HasPhysicalInverseCut M cut) (i u A : Fin N) (π : K) (hi : i.val < cut)
    (hu : u.val < cut) (huA : u ≠ A) (v : Fin N → K)
    (hv : ∀ k : Fin N, k.val < cut → v k = if k = u then 1 else if k = A then π else 0)
    (hπ : δ π = 0) (hMA : δ (M i A) = 0) :
    δ ((M *ᵥ v) i) = δ (M i u) := by
  have hδv : ∀ k : Fin N, k.val < cut → δ (v k) = 0 := by
    intro k hk
    rw [hv k hk]
    split_ifs
    · exact δ.map_one_eq_zero
    · exact hπ
    · exact map_zero δ
  simp only [Matrix.mulVec, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul]
  rw [Finset.sum_add_distrib]
  have h2 : (∑ k : Fin N, M i k * δ (v k)) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k.val < cut
    · rw [hδv k hk, mul_zero]
    · rw [hM i k hi (not_lt.mp hk), zero_mul]
  have h1 : (∑ k : Fin N, v k * δ (M i k)) = δ (M i u) := by
    rw [Finset.sum_eq_single u]
    · rw [hv u hu, if_pos rfl, one_mul]
    · intro k _ hk
      by_cases hkc : k.val < cut
      · rw [hv k hkc, if_neg hk]
        by_cases hkA : k = A
        · rw [if_pos hkA, hkA, hMA, mul_zero]
        · rw [if_neg hkA, zero_mul]
      · rw [hM i k hi (not_lt.mp hkc), map_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ u) h
  rw [h1, h2, zero_add]

/-- **The paired edge derivative from the packed identity on a spectator column.**  For the
spectator column `v` with driver `u` in the first window (unit at `u`, `π` at the pivot column `A`
between the windows, zero elsewhere below the outer cut), fixed entrywise by `δ`, the derivatives of
the paired sums agree on the column `u` in every row below the outer cut. -/
theorem pair_column_derivative
    (D₁ D₂ E₁ E₂ : ReadingData R K δ h N a m ell ha hb) (hs0 : ∀ r < ell, δ (h r) = 0)
    {c1 : ℕ} (hD₁ : HasPhysicalInverseCut D₁.Q c1) (hD₂ : HasPhysicalInverseCut D₂.Q c1)
    (hE₁ : HasPhysicalInverseCut E₁.Q c1) (hE₂ : HasPhysicalInverseCut E₂.Q c1)
    (hD₁' : HasPhysicalInverseCut D₁.Q (c1 + ell)) (hD₂' : HasPhysicalInverseCut D₂.Q (c1 + ell))
    (hE₁' : HasPhysicalInverseCut E₁.Q (c1 + ell)) (hE₂' : HasPhysicalInverseCut E₂.Q (c1 + ell))
    (u A : Fin N) (π : K) (huA : u ≠ A) (hu : u.val < c1) (hA : c1 ≤ A.val)
    (v : Fin N → K) (hv : ∀ k : Fin N, k.val < c1 + ell →
      v k = if k = u then 1 else if k = A then π else 0)
    (hπ : δ π = 0)
    (hP : (D₁.Q + D₂.Q) *ᵥ v = (E₁.Q + E₂.Q) *ᵥ v) :
    ∀ i : Fin N, i.val < c1 + ell →
      matrixDerivative δ D₁.Q i u + matrixDerivative δ D₂.Q i u =
        matrixDerivative δ E₁.Q i u + matrixDerivative δ E₂.Q i u := by
  intro i hi
  have hu' : u.val < c1 + ell := by omega
  have hz₁ := derivative_head_column_zero D₁ hs0 hD₁ hD₁' i A hA hi
  have hz₂ := derivative_head_column_zero D₂ hs0 hD₂ hD₂' i A hA hi
  have hz₃ := derivative_head_column_zero E₁ hs0 hE₁ hE₁' i A hA hi
  have hz₄ := derivative_head_column_zero E₂ hs0 hE₂ hE₂' i A hA hi
  have hL := derivative_column_product (δ := δ) (D₁.Q + D₂.Q) (hasCut_add hD₁' hD₂') i u A π hi hu'
    huA v hv hπ (by
      simp only [Matrix.add_apply, map_add]
      exact by
        have a1 : δ (D₁.Q i A) = 0 := hz₁
        have a2 : δ (D₂.Q i A) = 0 := hz₂
        rw [a1, a2, add_zero])
  have hR := derivative_column_product (δ := δ) (E₁.Q + E₂.Q) (hasCut_add hE₁' hE₂') i u A π hi hu'
    huA v hv hπ (by
      simp only [Matrix.add_apply, map_add]
      have a1 : δ (E₁.Q i A) = 0 := hz₃
      have a2 : δ (E₂.Q i A) = 0 := hz₄
      rw [a1, a2, add_zero])
  have this : δ (((D₁.Q + D₂.Q) *ᵥ v) i) = δ (((E₁.Q + E₂.Q) *ᵥ v) i) := by rw [hP]
  rw [hL, hR] at this
  have e : ∀ D : Matrix (Fin N) (Fin N) K, matrixDerivative δ D i u = δ (D i u) := fun _ => rfl
  rw [e, e, e, e, ← map_add, ← map_add]
  simpa only [Matrix.add_apply] using this

/-- **The paired edge equation from the packed identity on the spectator columns of the first
window.**  The windows are `[a, a+m)` and `[a+ell, a+ell+m)` with the pivot column `a + ell - 1`
between them, `m + 1 ≤ ell`; each reading has its cut at the end `a + m` of the first window and
at the end of the second, and each spectator column `v_j` (driver at the `j`-th position of the
first window, `π_j` at the pivot column) is fixed entrywise by `δ` and satisfies the packed
identity.  The paired path edges of the actual and reference readings then agree. -/
theorem residue_pair_edge_of_pivot
    (D₁ D₂ E₁ E₂ : ReadingData R K δ h N a m ell ha hb) (hs0 : ∀ r < ell, δ (h r) = 0)
    (hml : m + 1 ≤ ell)
    (hD₁ : HasPhysicalInverseCut D₁.Q (a + m)) (hD₂ : HasPhysicalInverseCut D₂.Q (a + m))
    (hE₁ : HasPhysicalInverseCut E₁.Q (a + m)) (hE₂ : HasPhysicalInverseCut E₂.Q (a + m))
    (hD₁' : HasPhysicalInverseCut D₁.Q (a + m + ell)) (hD₂' : HasPhysicalInverseCut D₂.Q (a + m + ell))
    (hE₁' : HasPhysicalInverseCut E₁.Q (a + m + ell)) (hE₂' : HasPhysicalInverseCut E₂.Q (a + m + ell))
    (hcol : ∀ j : Fin m, ∃ (π : K) (v : Fin N → K), δ π = 0 ∧
      (∀ k : Fin N, k.val < a + m + ell → v k =
        if k = strideWindow ha j then 1 else
          if k.val = a + ell - 1 then π else 0) ∧
      (D₁.Q + D₂.Q) *ᵥ v = (E₁.Q + E₂.Q) *ᵥ v) :
    pathEdge (toeplitzLower (fun r => δ (h (ell + r))) m) D₁.conn
        (D₁.Q.submatrix (strideWindow ha) (strideWindow ha))
        (D₁.Q.submatrix (strideWindow hb) (strideWindow hb)) +
      pathEdge (toeplitzLower (fun r => δ (h (ell + r))) m) D₂.conn
        (D₂.Q.submatrix (strideWindow ha) (strideWindow ha))
        (D₂.Q.submatrix (strideWindow hb) (strideWindow hb)) =
    pathEdge (toeplitzLower (fun r => δ (h (ell + r))) m) E₁.conn
        (E₁.Q.submatrix (strideWindow ha) (strideWindow ha))
        (E₁.Q.submatrix (strideWindow hb) (strideWindow hb)) +
      pathEdge (toeplitzLower (fun r => δ (h (ell + r))) m) E₂.conn
        (E₂.Q.submatrix (strideWindow ha) (strideWindow ha))
        (E₂.Q.submatrix (strideWindow hb) (strideWindow hb)) := by
  rw [← D₁.derivative_block hs0, ← D₂.derivative_block hs0, ← E₁.derivative_block hs0,
    ← E₂.derivative_block hs0]
  apply Matrix.ext
  intro i j
  obtain ⟨π, v, hπ, hv, hP⟩ := hcol j
  have hAN : a + ell - 1 < N := by have := i.isLt; omega
  have hjm := j.isLt
  have him := i.isLt
  have := pair_column_derivative D₁ D₂ E₁ E₂ hs0 (c1 := a + m) hD₁ hD₂ hE₁ hE₂ hD₁' hD₂' hE₁' hE₂'
    (strideWindow ha j) ⟨a + ell - 1, hAN⟩ π
    (by
      intro he
      have := congrArg Fin.val he
      change a + j.val = a + ell - 1 at this
      omega)
    (by change a + j.val < a + m; omega) (by change a + m ≤ a + ell - 1; omega) v
    (by
      intro k hk
      rw [hv k hk]
      by_cases hku : k = strideWindow ha j
      · rw [if_pos hku, if_pos hku]
      · rw [if_neg hku, if_neg hku]
        by_cases hkA : k = ⟨a + ell - 1, hAN⟩
        · rw [if_pos hkA, if_pos (by rw [hkA])]
        · rw [if_neg hkA, if_neg (fun hh => hkA (Fin.ext hh))])
    hπ hP (strideWindow hb i) (by change a + ell + i.val < a + m + ell; omega)
  simpa only [Matrix.submatrix_apply, Matrix.add_apply, matrixDerivative, Matrix.map_apply,
    map_add] using this

end Pivot

end SkewRestorationBash
