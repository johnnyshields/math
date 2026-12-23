/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsEnterFinal
import SkewRestorationBash.Exit.CellsFreeHeads
import SkewRestorationBash.Exit.CellsThreeBandAlgebra
import SkewRestorationBash.Exit.CellsSameIndexZero

/-!
# The adjacent equation of a run, with the decaying terms removed

The three-band equation at free grids with the source constant on the run gives the paired equation
`R(X_m, X_t) = 0` with the zero-reference connection `Ω_0 = M_{D_0 t_d}`, after the grid-1 defect and
the deviation of the source's first-grid column from `D_0 t_d`, both of strictly decaying valuation,
are removed: the remaining matrix lies in the field omitting the selected raw.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

section Edge

variable {w : ℕ} (S : ℕ)

theorem matmul_small_left (M N : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hM : ∀ i j, centralInfinity S (M i j) ≤ 1) (hN : ∀ i j, centralInfinity S (N i j) < 1)
    (i j : Fin (w + 1)) : centralInfinity S ((M * N) i j) < 1 := by
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_lt _ one_ne_zero fun k _ => ?_
  rw [map_mul]
  exact (mul_le_mul' (hM i k) le_rfl).trans_lt (by simpa using hN k j)

theorem matmul_small_right (M N : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hM : ∀ i j, centralInfinity S (M i j) < 1) (hN : ∀ i j, centralInfinity S (N i j) ≤ 1)
    (i j : Fin (w + 1)) : centralInfinity S ((M * N) i j) < 1 := by
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_lt _ one_ne_zero fun k _ => ?_
  rw [map_mul]
  exact (mul_le_mul' le_rfl (hN k j)).trans_lt (by simpa using hM i k)

theorem small_add (M N : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hM : ∀ i j, centralInfinity S (M i j) < 1) (hN : ∀ i j, centralInfinity S (N i j) < 1)
    (i j : Fin (w + 1)) : centralInfinity S ((M + N) i j) < 1 :=
  lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (hM i j) (hN i j))

theorem small_sub (M N : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hM : ∀ i j, centralInfinity S (M i j) < 1) (hN : ∀ i j, centralInfinity S (N i j) < 1)
    (i j : Fin (w + 1)) : centralInfinity S ((M - N) i j) < 1 :=
  lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hM i j) (hN i j))

theorem small_two_smul (M : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hM : ∀ i j, centralInfinity S (M i j) < 1) (i j : Fin (w + 1)) :
    centralInfinity S (((2 : ℕ) • M) i j) < 1 := by
  rw [two_nsmul]
  exact small_add S M M hM hM i j

/-- The adjacent equation of a run in the field omitting the selected raw. -/
theorem edge_exact_abstract
    (Xm Xt D0 T' : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (tt Δ e : Fin (w + 1) → CohField)
    (hXm : ∀ i j, Xm i j ∈ centralOtherRaws S) (hXt : ∀ i j, Xt i j ∈ centralOtherRaws S)
    (hD0 : ∀ i j, D0 i j ∈ centralOtherRaws S) (hT : ∀ i j, T' i j ∈ centralOtherRaws S)
    (htt : ∀ j, tt j ∈ centralOtherRaws S)
    (hΔ : ∀ j, centralInfinity S (Δ j) < 1) (he : ∀ j, centralInfinity S (e j) < 1)
    (h2 : ∀ M : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField, 2 • M = 0 → M = 0)
    (hTB : (D0 + 2 • Xm) * T' * (D0 + 2 • Xt) +
        (D0 + 2 • Xm) * (connMat (D0 *ᵥ tt + e) + 2 • connMat Δ) -
        (connMat (D0 *ᵥ tt + e) + 2 • connMat Δ) * (D0 + 2 • Xt) =
      D0 * T' * D0 + D0 * connMat (D0 *ᵥ tt + e) - connMat (D0 *ᵥ tt + e) * D0) :
    pairedRiccati (T' * D0 + connMat (D0 *ᵥ tt)) (D0 * T' - connMat (D0 *ᵥ tt)) T' Xm Xt = 0 := by
  have hc := three_band_to_riccati T' D0 D0 (connMat (D0 *ᵥ tt + e)) Xm Xt (connMat Δ) hTB
  have hh := h2 _ hc
  have K := centralOtherRaws S
  -- membership of the exact part
  have mmul : ∀ (A B : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField),
      (∀ i j, A i j ∈ centralOtherRaws S) → (∀ i j, B i j ∈ centralOtherRaws S) →
      ∀ i j, (A * B) i j ∈ centralOtherRaws S := fun A B hA hB i j => by
    rw [Matrix.mul_apply]
    exact (centralOtherRaws S).sum_mem fun k _ => (centralOtherRaws S).mul_mem (hA i k) (hB k j)
  have madd : ∀ (A B : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField),
      (∀ i j, A i j ∈ centralOtherRaws S) → (∀ i j, B i j ∈ centralOtherRaws S) →
      ∀ i j, (A + B) i j ∈ centralOtherRaws S := fun A B hA hB i j =>
    (centralOtherRaws S).add_mem (hA i j) (hB i j)
  have msub : ∀ (A B : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField),
      (∀ i j, A i j ∈ centralOtherRaws S) → (∀ i j, B i j ∈ centralOtherRaws S) →
      ∀ i j, (A - B) i j ∈ centralOtherRaws S := fun A B hA hB i j =>
    (centralOtherRaws S).sub_mem (hA i j) (hB i j)
  have m2 : ∀ (A : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField),
      (∀ i j, A i j ∈ centralOtherRaws S) → ∀ i j, (((2 : ℕ) • A) i j) ∈ centralOtherRaws S :=
    fun A hA i j => by
      rw [two_nsmul]; exact madd A A hA hA i j
  have hΩ : ∀ i j, connMat (D0 *ᵥ tt) i j ∈ centralOtherRaws S :=
    connMat_mem _ _ (mulVec_mem _ D0 hD0 tt htt)
  have hK0 : ∀ i j, (T' * D0 + connMat (D0 *ᵥ tt)) i j ∈ centralOtherRaws S :=
    madd _ _ (mmul _ _ hT hD0) hΩ
  have hK0' : ∀ i j, (D0 * T' - connMat (D0 *ᵥ tt)) i j ∈ centralOtherRaws S :=
    msub _ _ (mmul _ _ hD0 hT) hΩ
  have hR0 : ∀ i j, (pairedRiccati (T' * D0 + connMat (D0 *ᵥ tt)) (D0 * T' - connMat (D0 *ᵥ tt)) T' Xm Xt)
      i j ∈ centralOtherRaws S := by
    unfold pairedRiccati
    exact madd _ _ (madd _ _ (mmul _ _ hXm hK0) (mmul _ _ hK0' hXt))
      (m2 _ (mmul _ _ (mmul _ _ hXm hT) hXt))
  -- the decaying remainder
  have hreg (M : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
      (hM : ∀ i j, M i j ∈ centralOtherRaws S) : ∀ i j, centralInfinity S (M i j) ≤ 1 :=
    fun i j => central_infinity_other (hM i j)
  have hCΔ := connMat_small S Δ hΔ
  have hCe := connMat_small S e he
  let sm : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField :=
    Xm * connMat e - connMat e * Xt + (D0 * connMat Δ + (2 : ℕ) • (Xm * connMat Δ) -
      connMat Δ * D0 - (2 : ℕ) • (connMat Δ * Xt))
  have hsm : ∀ i j, centralInfinity S (sm i j) < 1 := by
    have a1 := matmul_small_left S Xm (connMat e) (hreg Xm hXm) hCe
    have a2 := matmul_small_right S (connMat e) Xt hCe (hreg Xt hXt)
    have a3 := matmul_small_left S D0 (connMat Δ) (hreg D0 hD0) hCΔ
    have a4 := matmul_small_left S Xm (connMat Δ) (hreg Xm hXm) hCΔ
    have a5 := matmul_small_right S (connMat Δ) D0 hCΔ (hreg D0 hD0)
    have a6 := matmul_small_right S (connMat Δ) Xt hCΔ (hreg Xt hXt)
    exact small_add S _ _ (small_sub S _ _ a1 a2)
      (small_sub S _ _ (small_sub S _ _ (small_add S _ _ a3 (small_two_smul S _ a4)) a5)
        (small_two_smul S _ a6))
  have hsum : pairedRiccati (T' * D0 + connMat (D0 *ᵥ tt)) (D0 * T' - connMat (D0 *ᵥ tt)) T' Xm Xt
      = -sm := by
    rw [connMat_add] at hh
    unfold pairedRiccati at hh ⊢
    simp only [sm]
    rw [← sub_eq_zero]
    rw [← hh]
    noncomm_ring
  ext i j
  have hz := omit_small_zero S (hR0 i j) (by
    rw [hsum, Matrix.neg_apply, Valuation.map_neg]; exact hsm i j)
  simpa using hz

end Edge

end SkewRestorationBash
