/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/PairedObservations.lean (cited tensor)
import SkewRestorationClock.Operators.Edge
import SkewRestorationTensor.CutTransfer

/-!
# Paired proper-square observations

Paired derivatives of any fixed physical block agree on Schur mates. This is the common
observation used for the edge and self traces of `sec:paths`.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words PowerSeries

private theorem properProjectionAt_as_cast {n m : ℕ} (P : Profile n) (hm : Prof.span P = m) :
    properProjectionAt P hm = projOp m (hm ▸ Prof.properPaddedInverse P) jtSeries := by
  cases hm
  rfl

/-- On a common physical board the paired sum agrees before choosing any direction. -/
theorem paired_proper_projection_at_eq {n n' m : ℕ} (P : Profile n) (Q : Profile n')
    (hs : P.schur = Q.schur) (hP : Prof.span P = m) (hQ : Prof.span Q = m) :
    properProjectionAt P hP + properProjectionAt P.rotate ((operator_span_rotate P).trans hP) =
      properProjectionAt Q hQ +
        properProjectionAt Q.rotate ((operator_span_rotate Q).trans hQ) := by
  subst m
  simpa only [properProjectionAt_as_cast] using (schur_eq_actual_paired_proper P Q hs).2

private theorem derivative_block_at {n m : ℕ} (P : Profile n) (hP : Prof.span P = m)
    (D : DerOn LambdaField) (a b ℓ : ℕ) :
    blk (matD D (properProjectionAt P hP)) a b ℓ =
      blk (matD D (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries)) a b ℓ := by
  cases hP
  rfl

/-- Schur-equal proper boards have equal paired block derivatives, with the same derivation
in all four readings. The comparison uses the actual finite boards, extended by zero. -/
theorem paired_proper_derivative_blocks_eq {n n' : ℕ} (P : Profile n) (Q : Profile n')
    (hs : P.schur = Q.schur) (D : DerOn LambdaField) (a b ℓ : ℕ) :
    let read := fun {k : ℕ} (R : Profile k) =>
      blk (matD D (projOp (Prof.span R) (Prof.properPaddedInverse R) jtSeries)) a b ℓ
    read P + read P.rotate = read Q + read Q.rotate := by
  have he := paired_proper_projection_at_eq P Q hs rfl (operator_span_eq_of_schur_eq P Q hs).symm
  have ho := congrArg (fun X => blk (matD D X) a b ℓ) he
  simpa only [matD_add, blk_add, derivative_block_at] using ho

/-- Both gauges have unit diagonal. At an isolated head there is no product term through
another site, so the projection and padded inverse have the same entry there. -/
theorem proper_cut_head_entry {n s : ℕ} (P : Profile n) (hs : 0 < s) (hsm : s < Prof.span P)
    (hleft : heightB P.cells (s - 1) = 1) (hright : heightB P.cells s = 1) :
    let L := Prof.properPaddedInverse P
    let i : Fin (Prof.span P + 1) := ⟨s, by omega⟩
    projOp (Prof.span P) L jtSeries i i = L i i := by
  classical
  let m := Prof.span P
  let L := Prof.properPaddedInverse P
  let i : Fin (m + 1) := ⟨s, by omega⟩
  let U := unitU m L jtSeries
  let V := valueV m L jtSeries
  let A := mulMat m U⁻¹
  let B := mulMat m V
  have hU : constantCoeff U = 1 := constantCoeff_unitU _ _
    ((Prof.isPaddedInverse_properPaddedInverse P).row_eq_zero 0
      (Prof.properPadded_zero_notMem P))
  have hV : constantCoeff V = 1 := by
    change constantCoeff (jtSeries * U) = 1
    rw [map_mul, hU, constantCoeff_jtSeries, one_mul]
  have hA : A i i = 1 := by
    change mulMat m U⁻¹ i i = 1
    rw [mulMat_apply, ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_inv, hU, inv_one]
  have hB : B i i = 1 := by
    change mulMat m V i i = 1
    rw [mulMat_apply, ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply, hV]
  have hAL (j : Fin (m + 1)) (hj : i < j) : (A * L) i j = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k.val ≤ s
    · have hz : L k j = 0 := proper_inverse_crossing P hsm hright k j hk (Fin.lt_def.mp hj)
      rw [hz, mul_zero]
    · have hz : A i k = 0 := by
        change mulMat m U⁻¹ i k = 0
        rw [mulMat_apply, ite_eq_right (by change ¬ k.val ≤ s; exact hk)]
      rw [hz, zero_mul]
  have hdiag : (A * L) i i = L i i := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i, hA, one_mul]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with h | h
      · have hz : L k i = 0 := proper_inverse_crossing P (k := s - 1) (by omega) hleft
          k i (by have := Fin.lt_def.mp h; change k.val < s at this; omega) (by change _ < s; omega)
        rw [hz, mul_zero]
      · have hz : A i k = 0 := by
          have hv := Fin.lt_def.mp h
          change mulMat m U⁻¹ i k = 0
          rw [mulMat_apply, ite_eq_right (by omega)]
        rw [hz, zero_mul]
    · simp
  change projOp m L jtSeries i i = L i i
  rw [projOp_eq]
  change ((A * L) * B) i i = L i i
  rw [Matrix.mul_apply, Finset.sum_eq_single i, hdiag, hB, mul_one]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · have hz : B k i = 0 := by
        have hv := Fin.lt_def.mp h
        change mulMat m V k i = 0
        rw [mulMat_apply, ite_eq_right (by omega)]
      rw [hz, mul_zero]
    · rw [hAL k h, zero_mul]
  · simp

/-- The diagonal of a cut singleton head equals that of its reflected head in the other
reading. In the empty-overlap ribbon argument these are the two head coefficients. -/
theorem proper_cut_head_reflect {n s : ℕ} (P : Profile n) (hs : 0 < s) (hsm : s < Prof.span P)
    (hleft : heightB P.cells (s - 1) = 1) (hright : heightB P.cells s = 1)
    (hleft' : heightB P.rotate.cells (Prof.span P - s - 1) = 1)
    (hright' : heightB P.rotate.cells (Prof.span P - s) = 1) :
    let i : Fin (Prof.span P + 1) := ⟨s, by omega⟩
    let i' : Fin (Prof.span P.rotate + 1) :=
      ⟨Prof.span P - s, by have := operator_span_rotate P; omega⟩
    projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries i i =
      projOp (Prof.span P.rotate) (Prof.properPaddedInverse P.rotate) jtSeries i' i' := by
  let m := Prof.span P
  let hm : Prof.span P.rotate = m := operator_span_rotate P
  let i : Fin (m + 1) := ⟨s, by omega⟩
  let i' : Fin (Prof.span P.rotate + 1) := ⟨m - s, by omega⟩
  have h : 0 < m - s := by omega
  have h' : m - s < Prof.span P.rotate := by omega
  have hf : Fin.cast (congrArg (· + 1) hm) i' = i.rev := Fin.ext (by
    change m - s = i.rev.val
    simp [Fin.val_rev, i, m])
  have he := congrArg (fun X : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField =>
    X (Fin.cast (congrArg (· + 1) hm) i') (Fin.cast (congrArg (· + 1) hm) i'))
    (proper_padded_inverse_rotate P)
  have cast_entry {a b : ℕ} (e : a = b) (X : Matrix (Fin (a + 1)) (Fin (a + 1)) LambdaField)
      (j : Fin (a + 1)) :
      (e ▸ X) (Fin.cast (congrArg (· + 1) e) j) (Fin.cast (congrArg (· + 1) e) j) = X j j := by
    subst b
    rfl
  change (hm ▸ Prof.properPaddedInverse P.rotate) (Fin.cast (congrArg (· + 1) hm) i')
    (Fin.cast (congrArg (· + 1) hm) i') = _ at he
  rw [cast_entry, hf, antiT_apply, Fin.rev_rev] at he
  exact (proper_cut_head_entry P hs hsm hleft hright).trans
    (he.symm.trans (proper_cut_head_entry P.rotate h h' hleft' hright').symm)

end SkewRestorationTensor
