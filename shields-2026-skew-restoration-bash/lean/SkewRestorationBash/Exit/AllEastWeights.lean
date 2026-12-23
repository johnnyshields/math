/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AllEastPinsEqual
import SkewRestorationBash.OrdinaryOneTailCalibration

/-!
# The weight of a board read in its own gauge

The degree-weighted raw matrix is the commutator of the seat degree with the raw matrix, so the
trace of the normalized inverse of a gap board against it is minus the weight of the board: the
sum of the retained row positions minus the sum of the retained column positions.

The paper (`rs:interior-cap-separation`): "The weighted raw degrees of the two actual cap
determinants and of the two actual internal marked determinants are fixed in their paired
products by the local whole log traces."

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- The degree-weighted physical raw matrix. -/
noncomputable def physicalWeightedRaw (n : ℕ) : Matrix (Fin n) (Fin n) CohField :=
  Shields.toeplitzLower (fun k => (k : CohField) * physicalLetters k) n

/-- The weighted raw is the commutator of the seat degree with the raw. -/
theorem physicalWeightedRaw_eq (n : ℕ) :
    physicalWeightedRaw n =
      Matrix.diagonal (fun i : Fin n => (i.val : CohField)) * physicalRawMatrix n -
        physicalRawMatrix n * Matrix.diagonal (fun i : Fin n => (i.val : CohField)) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  unfold physicalWeightedRaw physicalRawMatrix
  by_cases hj : j.val ≤ i.val
  · simp only [Shields.toeplitzLower_apply, ite_eq_left hj]
    rw [Nat.cast_sub hj]
    ring
  · simp only [Shields.toeplitzLower_apply, ite_eq_right hj]
    ring

/-- **The trace of the negative inverse of a board against the weighted raw is minus its
weight.** -/
theorem board_weight_trace {w : ℕ} (B : OrdinaryGapBoard (physicalRawMatrix (w + 1))) :
    Matrix.trace (B.physicalInverse * physicalWeightedRaw (w + 1)) =
      -(((∑ i ∈ B.rows, (i.val : CohField)) - ∑ i ∈ B.cols, (i.val : CohField))) := by
  classical
  have h : B.physicalInverse = embeddedNegativeInverse (Function.Embedding.subtype (· ∈ B.rows))
      (Function.Embedding.subtype (· ∈ B.cols)) B.inverse := rfl
  have e1 : ∀ T D : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField,
      D = Matrix.diagonal (fun i : Fin (w + 1) => (i.val : CohField)) →
      (D * T).submatrix (Function.Embedding.subtype (· ∈ B.rows))
        (Function.Embedding.subtype (· ∈ B.cols)) =
      Matrix.diagonal (fun i : B.rows => ((i : Fin (w + 1)).val : CohField)) *
        T.submatrix (Function.Embedding.subtype (· ∈ B.rows))
          (Function.Embedding.subtype (· ∈ B.cols)) := by
    intro T D hD
    ext i j
    simp [hD, Matrix.diagonal_mul]
  have e2 : ∀ T D : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField,
      D = Matrix.diagonal (fun i : Fin (w + 1) => (i.val : CohField)) →
      (T * D).submatrix (Function.Embedding.subtype (· ∈ B.rows))
        (Function.Embedding.subtype (· ∈ B.cols)) =
      T.submatrix (Function.Embedding.subtype (· ∈ B.rows))
          (Function.Embedding.subtype (· ∈ B.cols)) *
        Matrix.diagonal (fun i : B.cols => ((i : Fin (w + 1)).val : CohField)) := by
    intro T D hD
    ext i j
    simp [hD, Matrix.mul_diagonal]
  have sq : (physicalRawMatrix (w + 1)).submatrix (Function.Embedding.subtype (· ∈ B.rows))
      (Function.Embedding.subtype (· ∈ B.cols)) * B.inverse = 1 := B.square_mul_inverse
  have isq : B.inverse * (physicalRawMatrix (w + 1)).submatrix
      (Function.Embedding.subtype (· ∈ B.rows))
      (Function.Embedding.subtype (· ∈ B.cols)) = 1 := B.inverse_mul_square
  rw [physicalWeightedRaw_eq, h, Matrix.mul_sub, Matrix.trace_sub,
    trace_embeddedNegativeInverse_mul, trace_embeddedNegativeInverse_mul,
    e1 _ _ rfl, e2 _ _ rfl]
  have t1 : Matrix.trace (B.inverse * (Matrix.diagonal
      (fun i : B.rows => ((i : Fin (w + 1)).val : CohField)) *
        (physicalRawMatrix (w + 1)).submatrix (Function.Embedding.subtype (· ∈ B.rows))
          (Function.Embedding.subtype (· ∈ B.cols)))) =
      ∑ i ∈ B.rows, (i.val : CohField) := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, sq, Matrix.mul_one, Matrix.trace_diagonal]
    exact Finset.sum_coe_sort B.rows (fun i : Fin (w + 1) => (i.val : CohField))
  have t2 : Matrix.trace (B.inverse * ((physicalRawMatrix (w + 1)).submatrix
          (Function.Embedding.subtype (· ∈ B.rows))
          (Function.Embedding.subtype (· ∈ B.cols)) *
        Matrix.diagonal (fun i : B.cols => ((i : Fin (w + 1)).val : CohField)))) =
      ∑ i ∈ B.cols, (i.val : CohField) := by
    rw [← Matrix.mul_assoc, isq, Matrix.one_mul, Matrix.trace_diagonal]
    exact Finset.sum_coe_sort B.cols (fun i : Fin (w + 1) => (i.val : CohField))
  rw [t1, t2]
  ring

/-- **The weight of a read window.**  In the own gauge of a read the negative trace against the
weighted raw is the weight of the board. -/
theorem band_weight {D : Diagram} {N p w j : ℕ}
    {hT : (cellProfile D).2.xi 0 = ((N + 1 : ℕ) : ℤ)}
    {hg : wholeCreationCoefficients (cellProfile D).2 hT 0 = 1}
    (B : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (h : oneTailBand (⟨D, hT⟩ : NoTailRead N) p w j =
      normalizedInverse (toeplitzGaugeUnit (w + 1) hg) B.physicalInverse) :
    -Matrix.trace (oneTailBand (⟨D, hT⟩ : NoTailRead N) p w j * physicalWeightedRaw (w + 1)) =
      ((oneTailFlagWeight B.rows B.cols : ℤ) : CohField) := by
  rw [h, trace_normalized_inverse_mul _ _ _
    (SkewRestorationBash.toeplitzLower_commute _ _ _), board_weight_trace, neg_neg]
  simp only [oneTailFlagWeight, Int.cast_sub, Int.cast_sum, Int.cast_natCast]

/-- Reflection exchanges rows and columns and preserves the weight of a square board. -/
theorem flag_weight_reflect {w : ℕ} {R C R' C' : Finset (Fin (w + 1))}
    (hRC : R.card = C.card) (h1 : ∀ x : Fin (w + 1), x ∈ R' ↔ Fin.revPerm x ∈ C)
    (h2 : ∀ x : Fin (w + 1), x ∈ C' ↔ Fin.revPerm x ∈ R) :
    oneTailFlagWeight R' C' = oneTailFlagWeight R C := by
  have key : ∀ S S' : Finset (Fin (w + 1)), (∀ x : Fin (w + 1), x ∈ S' ↔ Fin.revPerm x ∈ S) →
      ∑ i ∈ S', (i.val : ℤ) = (w : ℤ) * S.card - ∑ i ∈ S, (i.val : ℤ) := by
    intro S S' h
    have e : ∑ i ∈ S', (i.val : ℤ) = ∑ i ∈ S, ((w : ℤ) - i.val) := by
      refine Finset.sum_bij (fun x _ => Fin.revPerm x) (fun x hx => (h x).mp hx)
        (fun a _ b _ hab => Fin.revPerm.injective hab) (fun y hy => ?_) (fun x _ => ?_)
      · exact ⟨Fin.revPerm y, (h _).mpr (by simpa using hy), by simp⟩
      · have hx := x.isLt
        simp only [Fin.revPerm_apply, Fin.val_rev]
        omega
    rw [e, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  unfold oneTailFlagWeight
  rw [key C R' h1, key R C' h2]
  have : (C.card : ℤ) = R.card := by exact_mod_cast hRC.symm
  rw [this]
  ring

/-- **The column word of the first pin against the cap.**  Either no column is replaced
(`t = 0`), or one positive cap column `t` is replaced by the column `0`. -/
def PinColReplace (R : Diagram) (p w t : ℕ) : Prop :=
  (t = 0 ∧ Yw R ((1 * p : ℕ) : ℤ) = 0 ∧ ∀ x : ℕ, x ≤ w → 1 ≤ x →
      (Yw R ((1 * p + x : ℕ) : ℤ) = 1 ↔ Yw R (x : ℤ) = 1)) ∨
    (1 ≤ t ∧ t ≤ w ∧ Yw R ((1 * p : ℕ) : ℤ) = 1 ∧ Yw R (t : ℤ) = 1 ∧
      ∀ x : ℕ, x ≤ w → 1 ≤ x →
        (Yw R ((1 * p + x : ℕ) : ℤ) = 1 ↔ Yw R (x : ℤ) = 1 ∧ x ≠ t))

/-- **The weight of the pin columns against the cap columns.**  Replacing the cap column `t` by
the column `0` lowers the column sum by `t`. -/
theorem pin_col_weight {R : Diagram} {p w t : ℕ}
    {B C : OrdinaryGapBoard (physicalRawMatrix (w + 1))}
    (hrows : B.rows = C.rows)
    (hB : ∀ x : Fin (w + 1), x ∈ B.cols ↔ Yw R ((1 * p + x.val : ℕ) : ℤ) = 1)
    (hC : ∀ x : Fin (w + 1), x ∈ C.cols ↔ 1 ≤ x.val ∧ Yw R (x.val : ℤ) = 1)
    (hrep : PinColReplace R p w t) :
    oneTailFlagWeight B.rows B.cols = oneTailFlagWeight C.rows C.cols + t := by
  classical
  unfold oneTailFlagWeight
  rw [hrows]
  rcases hrep with ⟨ht, h0, hx⟩ | ⟨ht1, htw, h0, hYt, hx⟩
  · have : B.cols = C.cols := by
      ext x
      rw [hB, hC]
      by_cases hx0 : x.val = 0
      · have : x = 0 := Fin.ext hx0
        subst this
        have e1 : (1 * p + (0 : Fin (w + 1)).val) = 1 * p := by simp
        rw [e1, h0]
        simp
      · have hx1 : 1 ≤ x.val := by omega
        rw [hx x.val (by have := x.isLt; omega) hx1]
        simp [hx1]
    rw [this, ht]
    simp
  · let tt : Fin (w + 1) := ⟨t, by omega⟩
    have htC : tt ∈ C.cols := (hC tt).mpr ⟨ht1, hYt⟩
    have h0B : (0 : Fin (w + 1)) ∈ B.cols := (hB 0).mpr (by simpa using h0)
    have h0C : (0 : Fin (w + 1)) ∉ C.cols := fun h => by
      have := ((hC 0).mp h).1
      simp at this
    have e : B.cols.erase 0 = C.cols.erase tt := by
      ext x
      simp only [Finset.mem_erase]
      constructor
      · rintro ⟨hx0, hxB⟩
        have hx1 : 1 ≤ x.val := by
          by_contra hlt
          exact hx0 (Fin.ext (by rw [Fin.val_zero]; omega))
        have := (hB x).mp hxB
        rw [hx x.val (by have := x.isLt; omega) hx1] at this
        refine ⟨fun h => this.2 (by rw [h]), (hC x).mpr ⟨hx1, this.1⟩⟩
      · rintro ⟨hxt, hxC⟩
        have h2 := (hC x).mp hxC
        refine ⟨fun h => by have := h2.1; rw [h] at this; simp at this, (hB x).mpr ?_⟩
        rw [hx x.val (by have := x.isLt; omega) h2.1]
        exact ⟨h2.2, fun h => hxt (Fin.ext h)⟩
    have s1 := Finset.sum_erase_add B.cols (fun i : Fin (w + 1) => (i.val : ℤ)) h0B
    have s2 := Finset.sum_erase_add C.cols (fun i : Fin (w + 1) => (i.val : ℤ)) htC
    rw [e] at s1
    simp only [Fin.val_zero, Nat.cast_zero, add_zero] at s1
    have : (tt.val : ℤ) = t := rfl
    omega

end SkewRestorationBash
