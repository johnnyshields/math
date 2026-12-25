/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/Periods/Restrict.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.Periods.Graph
import SkewCoframeRigidity.Periods.StrictRows

/-!
# Strict row replacements on the graph

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «The periods measured by strict row
replacements» (`thm:periodic-gcd`, the identity `R_D(a,u)|_{s=0} = κ [V_D]_a [U_{D*}]_u`).

The two diagrams of a setting have the same occupied weight, so the coefficients of `D_t` are
weighted homogeneous of one weight; the weight is below that of `s` for `t < M`.  On the graph
the strict replacement is `κ [V_D]_a [U_{D*}]_u`, by the signed-cofactor formula and the expansion
of a determinant along the replaced row.

Sorry-free.
-/

namespace SkewCoframeRigidity.Periods

open SkewCofactorIndependence SkewCoframeRigidity.Coframe SkewCoframeRigidity.Exchange
  MvPolynomial Polynomial

variable {n : ℕ}

/-- The two diagrams of a setting have the same ordinary Schur polynomial in `ℚ[h₁, …, h_M]`. -/
theorem ordSchur_eq (S : Setting n) :
    schurOf (ordLetters S.M) S.A = schurOf (ordLetters S.M) S.B := by
  rw [← truncOrd_schur, ← truncOrd_schur, S.schur_eq]

/-- Equal ordinary Schur functions have equal occupied weight. -/
theorem occupiedWeight_eq (S : Setting n) : occupiedWeight S.A = occupiedWeight S.B := by
  have hM : S.A.largestLabel = S.M := by
    have h1 := S.A.largestLabel_pos
    have h2 : S.M = S.A.largestLabel.toNat := rfl
    omega
  have hA := isWeightedHomogeneous_det_jtMatrix S.M S.A.row S.A.col
  have hB := isWeightedHomogeneous_det_jtMatrix S.M S.B.row S.B.col
  have hne : schurOf (ordLetters S.M) S.A ≠ 0 :=
    (schurOf_ordLetters_irreducible S.connected_A hM.le).ne_zero
  have h1 : (fullMatrixOf (ordLetters S.M) S.A).det.IsWeightedHomogeneous (ordWeight S.M)
      (occupiedWeight S.A).toNat := hA
  have h2 : (fullMatrixOf (ordLetters S.M) S.B).det.IsWeightedHomogeneous (ordWeight S.M)
      (occupiedWeight S.B).toNat := hB
  have h3 : schurOf (ordLetters S.M) S.B ≠ 0 := by rw [← ordSchur_eq]; exact hne
  have := IsWeightedHomogeneous.inj_right (φ := schurOf (ordLetters S.M) S.A) hne h1
    (by rw [ordSchur_eq]; exact h2)
  have := occupiedWeight_pos S.A
  have := occupiedWeight_pos S.B
  omega

section Expansion

variable {E : Type*} [Field E]

/-- Expansion of a determinant along a replaced row. -/
theorem det_updateRow_eq_sum_adjugate {m : ℕ} (A : Matrix (Fin m) (Fin m) E) (i : Fin m)
    (b : Fin m → E) : (A.updateRow i b).det = ∑ j, A.adjugate j i * b j := by
  rw [← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec,
    dotProduct, ← Matrix.adjugate_transpose]
  simp [Matrix.transpose_apply]

/-- The sum of the signed cofactors of the row flag `x` against the shifted letters is the
expansion along the row at `x` of the determinant with the row replaced by `(h_{a-y})_y`. -/
theorem sum_cofactorAt_mul_letter {n : ℕ} (h : ℕ → E) (D : BetaDiagram (n + 1)) {M : ℕ}
    (hcolnn : ∀ j, 0 ≤ D.col j) (hcolM : ∀ j, D.col j ≤ M) (x a : ℕ) :
    ∑ y ∈ Finset.range (M + 1), cofactorAt h D x y * letterOf h ((a : ℤ) - y) =
      ∑ i, if D.row i = (x : ℤ) then
        ∑ j, (fullMatrixOf h D).adjugate j i * letterOf h ((a : ℤ) - D.col j) else 0 := by
  unfold cofactorAt
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  by_cases hi : D.row i = (x : ℤ)
  · simp only [hi, true_and, if_true]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (D.col j).toNat]
    · rw [if_pos (by rw [Int.toNat_of_nonneg (hcolnn j)])]
      rw [Int.toNat_of_nonneg (hcolnn j)]
    · intro y _ hy
      rw [if_neg (by intro hc; apply hy; omega)]
      simp
    · intro hnot
      exfalso; apply hnot
      rw [Finset.mem_range]
      have := hcolM j
      omega
  · simp [hi]

end Expansion

section OnGraph

variable {S : Setting n} {E : Type*} [Field E] [CharZero E]

theorem col_nonneg_of_member {D : BetaDiagram (n + 1)} (hD : S.IsMember D) (j : Fin (n + 1)) :
    0 ≤ D.col j := by
  have := D.col_strictAnti.antitone (Fin.le_last j)
  have := hD.normalized
  omega

theorem col_le_of_member {D : BetaDiagram (n + 1)} (hD : S.IsMember D) (j : Fin (n + 1)) :
    D.col j ≤ S.M := by
  have h1 := D.row_nonempty j
  have h2 : D.row j ≤ D.row 0 := D.row_strictAnti.antitone (Fin.zero_le j)
  have h3 := hD.span_eq
  have h4 := hD.normalized
  have h5 := D.largestLabel_pos
  unfold span at h3
  unfold BetaDiagram.largestLabel at h3 h5
  omega

/-- On the graph, the restriction of `R_D(a,u)` is the signed-cofactor sum
`∑_y cof(M-u, y) h_{a-y}`. -/
theorem restrictAt_strictRep (p : Point S E) {D : BetaDiagram (n + 1)} (hD : S.IsMember D)
    {a u : ℕ} (ha : a ≤ S.M) (hu : u ≤ S.M) :
    restrictAt p (strictRep S.M D a u) =
      ∑ y ∈ Finset.range (S.M + 1), cofactorAt p.h D (S.M - u) y * letterOf p.h ((a : ℤ) - y) := by
  rw [sum_cofactorAt_mul_letter p.h D (fun j => col_nonneg_of_member hD j)
    (fun j => col_le_of_member hD j)]
  unfold strictRep
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show ((S.M - u : ℕ) : ℤ) = (S.M : ℤ) - u by omega]
  by_cases hi : D.row i = (S.M : ℤ) - u
  · simp only [hi, if_true]
    rw [show restrictAt p (Matrix.updateRow (fullMatrixOf (ordLetters S.M) D) i
        (fun j => letterOf (ordLetters S.M) ((a : ℤ) - D.col j))).det =
      (restrictAt p : OrdRing S.M →+* E) (Matrix.updateRow (fullMatrixOf (ordLetters S.M) D) i
        (fun j => letterOf (ordLetters S.M) ((a : ℤ) - D.col j))).det from rfl, RingHom.map_det]
    have : (restrictAt p : OrdRing S.M →+* E).mapMatrix
        (Matrix.updateRow (fullMatrixOf (ordLetters S.M) D) i
          (fun j => letterOf (ordLetters S.M) ((a : ℤ) - D.col j))) =
        Matrix.updateRow (fullMatrixOf p.h D) i (fun j => letterOf p.h ((a : ℤ) - D.col j)) := by
      refine Matrix.ext fun i' j => ?_
      by_cases h' : i' = i
      · subst h'
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateRow_self]
        apply restrictAt_letterOf
        have := col_nonneg_of_member hD j
        omega
      · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateRow_ne h',
          fullMatrixOf, Matrix.of_apply]
        apply restrictAt_letterOf
        have := row_sub_col_le_largestLabel D i' j
        have h2 := hD.span_eq
        have h3 := D.largestLabel_pos
        unfold span at h2
        omega
    rw [this, det_updateRow_eq_sum_adjugate]
  · simp [hi]

theorem coeff_V_eq_sum (p : Point S E) (D : BetaDiagram (n + 1)) {a : ℕ} (ha : a ≤ S.M) :
    (p.V D).coeff a =
      ∑ y ∈ Finset.range (S.M + 1), (p.U D).coeff y * letterOf p.h ((a : ℤ) - y) := by
  unfold Point.V
  rw [PowerSeries.coeff_trunc, if_pos (by omega), mul_comm, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hU : ∀ y, PowerSeries.coeff y ((p.U D : E[X]) : PowerSeries E) = (p.U D).coeff y :=
    fun y => Polynomial.coeff_coe _ _
  simp only [hU, PowerSeries.coeff_mk]
  rw [← Finset.sum_subset (Finset.range_subset_range.2 (by omega : a + 1 ≤ S.M + 1))]
  · refine Finset.sum_congr rfl fun y hy => ?_
    have hy' : y ≤ a := by have := Finset.mem_range.1 hy; omega
    rw [letterOf_of_nonneg _ (by omega)]
    congr 2
    omega
  · intro y _ hy
    have : (a : ℤ) - y < 0 := by have := Finset.mem_range.not.1 hy; omega
    rw [letterOf_of_neg _ this, mul_zero]

/-- On the graph, `R_D(a,u) = κ [V_D]_a [U_{D*}]_u`. -/
theorem restrictAt_strictRep_eq (p : Point S E) {D : BetaDiagram (n + 1)} (hD : S.IsMember D)
    {a u : ℕ} (ha : a ≤ S.M) (hu : u ≤ S.M) :
    restrictAt p (strictRep S.M D a u) =
      cornerOf p.h D * (p.V D).coeff a * (p.U D.rotation).coeff u := by
  rw [restrictAt_strictRep p hD ha hu, coeff_V_eq_sum p D ha, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [p.cofactor_eq hD (by omega : S.M - u ≤ S.M), show S.M - (S.M - u) = u by omega]
  ring

end OnGraph

end SkewCoframeRigidity.Periods
