/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/PairedProper.lean (cited tensor)
import SkewGluing.CellSchur
import SkewRestorationClock.Operators.ChiDet
import SkewRestorationClock.Ribbon.Letters
import SkewRestorationClock.Ribbon.Paired
import SkewRestorationTensor.OperatorTurn

/-!
# The common paired proper projection

Formalizes the proper-square comparison in `sec:ends`: the Schur function gives the terminal
monic by differentiation in the top complete letter, hence the paired product and paired projection
of the properly selected Toeplitz inverse are common to Schur-equal profiles.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon PowerSeries
open scoped Matrix

/-- The top-letter derivative is the signed proper determinant. -/
theorem top_derivative_of_schur {n : ℕ} (P : Profile n) {j : ℕ+}
    (hj : (j : ℕ) = Prof.span P) :
    MvPolynomial.pderiv j P.schur =
      (-1) ^ n * (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det := by
  have hspanZ : ((j : ℕ) : ℤ) = P.xi 0 - P.zeta (Fin.last n) := by
    rw [hj, Prof.span, Int.toNat_of_nonneg (P.xi_pos 0).le, P.zeta_last, sub_zero]
  let A := jtMatrix P.xi P.zeta
  let S := MvPolynomial.supported ℚ {k : ℕ+ | k ≠ j}
  have hminor (c : Fin (n + 1)) : (A.submatrix Fin.succ c.succAbove).det ∈ S := by
    apply det_mem_subalgebra
    intro i l
    exact jtMatrix_entry_mem P.xi_strictAnti P.zeta_strictAnti j hspanZ _ _
      (Or.inl (Fin.succ_ne_zero i))
  have hsign (c : Fin (n + 1)) : (-1 : Lambda) ^ (c : ℕ) ∈ S :=
    S.pow_mem (S.neg_mem S.one_mem) _
  have htop : A 0 (Fin.last n) = MvPolynomial.X j := by
    change hh (P.xi 0 - P.zeta (Fin.last n)) = _
    rw [← hspanZ, hh_pnat]
  rw [schur_eq_det_jtMatrix]
  change MvPolynomial.pderiv j A.det = _
  rw [Matrix.det_succ_row_zero, map_sum, Finset.sum_eq_single (Fin.last n)]
  · let proper := (A.submatrix Fin.succ (Fin.last n).succAbove).det
    have term_mem : (-1 : Lambda) ^ n * proper ∈ S := by
      exact S.mul_mem (by simpa using hsign (Fin.last n)) (hminor (Fin.last n))
    have dz := MvPolynomial.pderiv_eq_zero_of_notMem_vars (notMem_vars_of_mem_supported term_mem)
    rw [htop, Fin.val_last, show (-1 : Lambda) ^ n * MvPolynomial.X j * proper =
      ((-1 : Lambda) ^ n * proper) * MvPolynomial.X j by ring, Derivation.leibniz,
      MvPolynomial.pderiv_X_self, dz]
    simp [proper, Fin.succAbove_last, A, jtMatrix_submatrix]
  · intro c _ hc
    apply MvPolynomial.pderiv_eq_zero_of_notMem_vars
    apply notMem_vars_of_mem_supported
    exact S.mul_mem (S.mul_mem (hsign c)
      (jtMatrix_entry_mem P.xi_strictAnti P.zeta_strictAnti j hspanZ _ _ (Or.inr hc))) (hminor c)
  · simp

/-- The terminal signal of the proper square is the Schur function divided by its top-letter
partial derivative (`subsec:proper`). -/
theorem proper_terminal_eq_top_normalization {n : ℕ} (P : Profile n) {j : ℕ+}
    (hj : (j : ℕ) = Prof.span P) :
    coeff (Prof.span P) (valueV (Prof.span P) (Prof.properPaddedInverse P) jtSeries) =
      algebraMap Lambda LambdaField P.schur /
        algebraMap Lambda LambdaField (MvPolynomial.pderiv j P.schur) := by
  have hm : algebraMap Lambda LambdaField
      (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det ≠ 0 := by
    rw [← Prof.det_properSquare]
    exact Prof.det_properSquare_ne_zero P
  rw [top_derivative_of_schur P hj, map_mul, map_pow, map_neg, map_one]
  apply (eq_div_iff (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hm)).2
  rw [mul_comm]
  exact (Prof.det_full_eq P).symm

private theorem padded_profile_data {n m : ℕ} (P : Profile n) (hp : Prof.span P = m) :
    ∃ C I, IsPaddedInverse (mulMat m jtSeries) (hp ▸ Prof.properPaddedInverse P) C I ∧
      0 ∉ C ∧ Fin.last m ∉ I := by
  subst m
  exact ⟨_, _, Prof.isPaddedInverse_properPaddedInverse P,
    Prof.properPadded_zero_notMem P, Prof.properPadded_last_notMem P⟩

/-- Equal Schur functions have equal paired products through the span and equal paired
projections, with the two readings evaluated on the same coordinate range (`eq:gradient`). -/
theorem schur_eq_paired_proper {n n' m : ℕ} (P : Profile n) (Q : Profile n')
    (hp : Prof.span P = m) (hq : Prof.span Q = m) (hs : P.schur = Q.schur) (hm : 0 < m) :
    let LP := hp ▸ Prof.properPaddedInverse P
    let LQ := hq ▸ Prof.properPaddedInverse Q
    (∀ j ≤ m, coeff j (gOf m jtSeries LP) = coeff j (gOf m jtSeries LQ)) ∧
      projOp m LP jtSeries + projOp m (antiT LP) jtSeries =
        projOp m LQ jtSeries + projOp m (antiT LQ) jtSeries := by
  let j : ℕ+ := ⟨m, hm⟩
  have hterm {k : ℕ} (U : Profile k) (hu : Prof.span U = m) :
      coeff m (valueV m (hu ▸ Prof.properPaddedInverse U) jtSeries) =
        algebraMap Lambda LambdaField U.schur /
          algebraMap Lambda LambdaField (MvPolynomial.pderiv j U.schur) := by
    have hj : (j : ℕ) = Prof.span U := hu.symm
    cases hu
    exact proper_terminal_eq_top_normalization U hj
  have hχ : coeff m (valueV m (hp ▸ Prof.properPaddedInverse P) jtSeries) =
      coeff m (valueV m (hq ▸ Prof.properPaddedInverse Q) jtSeries) := by
    rw [hterm P hp, hterm Q hq, hs]
  obtain ⟨CP, IP, hP, hP0, hPm⟩ := padded_profile_data P hp
  obtain ⟨CQ, IQ, hQ, hQ0, hQm⟩ := padded_profile_data Q hq
  have hH0 : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  exact ⟨common_G hP hQ hPm hQm hH0 hχ (exists_letter_derivation m),
    common_P_sum hP hQ hP0 hQ0 hPm hQm hH0 hχ (exists_letter_derivation m) (exists_variation m)⟩

/-- Equal profile Schur functions have equal spans on the operator boards. -/
theorem operator_span_eq_of_schur_eq {n n' : ℕ} (P : Profile n) (Q : Profile n')
    (hs : P.schur = Q.schur) : Prof.span P = Prof.span Q := by
  have he := span_eq_of_cellSchur_eq P.isConnectedSkew_cells Q.isConnectedSkew_cells (by
    rw [cellSchur_cells, cellSchur_cells]; exact hs)
  have he' : P.xi 0 = Q.xi 0 := by rw [← P.span_cells, ← Q.span_cells, he]
  exact congrArg Int.toNat he'

private theorem padded_turn_at_span {n m : ℕ} (P : Profile n) (hp : Prof.span P = m) :
    ((operator_span_rotate P).trans hp) ▸ Prof.properPaddedInverse P.rotate =
      antiT (hp ▸ Prof.properPaddedInverse P) := by
  cases hp
  exact proper_padded_inverse_rotate P

/-- The paired projection sum and product for the two actual readings are determined by the
Schur function, on their common physical span. -/
theorem schur_eq_actual_paired_proper {n n' : ℕ} (P : Profile n) (Q : Profile n')
    (hs : P.schur = Q.schur) :
    let m := Prof.span P
    let hq := (operator_span_eq_of_schur_eq P Q hs).symm
    let LP := Prof.properPaddedInverse P
    let LP' : Matrix (Fin (Prof.span P + 1)) (Fin (Prof.span P + 1)) LambdaField :=
      (operator_span_rotate P) ▸ Prof.properPaddedInverse P.rotate
    let LQ : Matrix (Fin (Prof.span P + 1)) (Fin (Prof.span P + 1)) LambdaField :=
      hq ▸ Prof.properPaddedInverse Q
    let LQ' : Matrix (Fin (Prof.span P + 1)) (Fin (Prof.span P + 1)) LambdaField :=
      ((operator_span_rotate Q).trans hq) ▸ Prof.properPaddedInverse Q.rotate
    (∀ j ≤ m, coeff j (jtSeries * (unitU m LP' jtSeries * unitU m LP jtSeries)) =
      coeff j (jtSeries * (unitU m LQ' jtSeries * unitU m LQ jtSeries))) ∧
      projOp m LP jtSeries + projOp m LP' jtSeries =
        projOp m LQ jtSeries + projOp m LQ' jtSeries := by
  dsimp only
  rw [proper_padded_inverse_rotate P,
    padded_turn_at_span Q (operator_span_eq_of_schur_eq P Q hs).symm]
  have hm : 0 < Prof.span P := by
    have hp := P.xi_pos 0
    unfold Prof.span
    omega
  obtain ⟨hG, hP⟩ := schur_eq_paired_proper P Q rfl
    (operator_span_eq_of_schur_eq P Q hs).symm hs hm
  exact ⟨fun j hj => coeff_mul_congr_right hG hj, hP⟩

private theorem proper_turned_constant_unit {n : ℕ} (P : Profile n) :
    constantCoeff (unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries) = 1 := by
  let m := Prof.span P
  have hturn := (Prof.isPaddedInverse_properPaddedInverse P).antiT
  rw [antiT_mulMat] at hturn
  have h0 : (0 : Fin (m + 1)) ∉
      (Finset.univ.image (Prof.properRow P)).map Fin.revPerm.toEmbedding := by
    rw [Finset.mem_map_equiv]
    simpa using Prof.properPadded_last_notMem P
  exact constantCoeff_unitU _ _ (hturn.row_eq_zero _ h0)

/-- Differentiation of the terminal monic in the top letter gives one. -/
theorem proper_terminal_top_derivative {n : ℕ} (P : Profile n) (hm : 0 < Prof.span P) :
    let m := Prof.span P
    extendDer (letterDer m) (coeff m (valueV m (Prof.properPaddedInverse P) jtSeries)) = 1 := by
  let m := Prof.span P
  let L := Prof.properPaddedInverse P
  have hL := Prof.isPaddedInverse_properPaddedInverse P
  have hχ := partial_chi_monomial (extendDer (letterDer m)) hL (le_refl m)
    (serD_letterDer m hm)
  have hu := proper_turned_constant_unit P
  rw [Nat.sub_self, coeff_zero_eq_constantCoeff_apply, map_mul] at hχ
  have hu' := Prof.unitU_zero P
  change extendDer (letterDer m) (coeff m (valueV m L jtSeries)) = 1
  change _ = constantCoeff (unitU m (antiT L) jtSeries) * constantCoeff (unitU m L jtSeries) at hχ
  rw [hu, hu', mul_one] at hχ
  exact hχ

/-- Two reciprocal terminal monics of the same reach cannot cancel. This is the algebraic
noncancellation step in the paired cut argument. -/
theorem proper_terminal_reciprocals_ne_zero {n n' m : ℕ} (P : Profile n) (Q : Profile n')
    (hp : Prof.span P = m) (hq : Prof.span Q = m) (hm : 0 < m) :
    (coeff (Prof.span P) (valueV (Prof.span P) (Prof.properPaddedInverse P) jtSeries))⁻¹ +
      (coeff (Prof.span Q) (valueV (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries))⁻¹ ≠ 0 := by
  let a := coeff (Prof.span P) (valueV (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
  let b := coeff (Prof.span Q) (valueV (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries)
  change a⁻¹ + b⁻¹ ≠ 0
  have ha : a ≠ 0 := by
    rw [show a = _ from (borderChi_eq_coeff _).symm]
    exact Prof.borderChi_properPaddedInverse_ne_zero P
  have hb : b ≠ 0 := by
    rw [show b = _ from (borderChi_eq_coeff _).symm]
    exact Prof.borderChi_properPaddedInverse_ne_zero Q
  intro h
  have e : a + b = 0 := by
    field_simp [ha, hb] at h
    linear_combination h
  have he := congrArg (extendDer (letterDer m)) e
  have ha' : extendDer (letterDer m) a = 1 :=
    hp ▸ proper_terminal_top_derivative P (hp.symm ▸ hm)
  have hb' : extendDer (letterDer m) b = 1 :=
    hq ▸ proper_terminal_top_derivative Q (hq.symm ▸ hm)
  rw [map_add, ha', hb', map_zero] at he
  exact (show (1 + 1 : LambdaField) ≠ 0 by norm_num) he

/-- The extreme upper corner of the full inverse is the reciprocal of the terminal monic.
The proper part contributes zero at row zero. -/
theorem full_inverse_extreme_entry {n : ℕ} (P : Profile n) :
    Prof.fullPaddedInverse P 0 (Fin.last (Prof.span P)) =
      (coeff (Prof.span P) (valueV (Prof.span P) (Prof.properPaddedInverse P) jtSeries))⁻¹ := by
  have h0 := (Prof.isPaddedInverse_properPaddedInverse P).row_eq_zero 0
    (Prof.properPadded_zero_notMem P) (Fin.last (Prof.span P))
  rw [Prof.fullPaddedInverse_eq_border, h0, zero_add]
  simp [coeffVec, coeff_zero_eq_constantCoeff_apply, Prof.unitU_zero, proper_turned_constant_unit]

/-- Multiplication on both sides by lower unit triangular gauges leaves an extreme crossing
entry unchanged. Only the southeast corner of the left sum and the northwest corner of the right
sum can contribute at that reach. -/
theorem extreme_crossing_under_unit_gauges {R : Type*} [Semiring R] {n : ℕ}
    (A L B : Matrix (Fin n) (Fin n) R) {r c : Fin n}
    (ha : ∀ i, r < i → A r i = 0) (hb : ∀ j, j < c → B j c = 0)
    (ha0 : A r r = 1) (hb0 : B c c = 1)
    (hfar : ∀ i j, i ≤ r → c ≤ j → (i < r ∨ c < j) → L i j = 0) :
    (A * L * B) r c = L r c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single c]
  · rw [hb0, mul_one, Matrix.mul_apply, Finset.sum_eq_single r]
    · rw [ha0, one_mul]
    · intro i _ hir
      rcases lt_or_gt_of_ne hir with hi | hi
      · rw [hfar i c hi.le le_rfl (Or.inl hi), mul_zero]
      · rw [ha i hi, zero_mul]
    · simp
  · intro j _ hjc
    rcases lt_or_gt_of_ne hjc with hj | hj
    · rw [hb j hj, mul_zero]
    · have hz : (A * L) r j = 0 := by
        rw [Matrix.mul_apply]
        apply Finset.sum_eq_zero
        intro i _
        by_cases hi : i ≤ r
        · rw [hfar i j hi hj.le (Or.inr hj), mul_zero]
        · rw [ha i (lt_of_not_ge hi), zero_mul]
      rw [hz, zero_mul]
  · simp

/-- Being the reciprocal of the terminal monic of a connected profile of the stated reach. -/
def IsTerminalCorner (reach : ℕ) (v : LambdaField) : Prop :=
  ∃ (n : ℕ) (P : Profile n), Prof.span P = reach ∧
    v = (coeff (Prof.span P) (valueV (Prof.span P) (Prof.properPaddedInverse P) jtSeries))⁻¹

/-- Once maximal crossings are identified as terminal corners, a zero paired upper crossing
forces each reading's upper crossing block to vanish. The corner producer is only asked about
the largest nonzero crossing reach among the two readings. -/
theorem upper_crossings_zero_of_terminal_corners {n p : ℕ}
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) LambdaField)
    (paired : ∀ r c : Fin (n + 1), (r : ℕ) ≤ p → p < (c : ℕ) → A r c + B r c = 0)
    (corner : ∀ r c : Fin (n + 1), (r : ℕ) ≤ p → p < (c : ℕ) →
      (∀ i j : Fin (n + 1), (i : ℕ) ≤ p → p < (j : ℕ) →
        (A i j ≠ 0 ∨ B i j ≠ 0) → (j : ℕ) - i ≤ (c : ℕ) - r) →
      A r c ≠ 0 → B r c ≠ 0 →
      IsTerminalCorner ((c : ℕ) - r) (A r c) ∧
        IsTerminalCorner ((c : ℕ) - r) (B r c)) :
    ∀ r c : Fin (n + 1), (r : ℕ) ≤ p → p < (c : ℕ) → A r c = 0 ∧ B r c = 0 := by
  classical
  let S := (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter
    (fun rc => (rc.1 : ℕ) ≤ p ∧ p < (rc.2 : ℕ) ∧ (A rc.1 rc.2 ≠ 0 ∨ B rc.1 rc.2 ≠ 0))
  let reach (rc : Fin (n + 1) × Fin (n + 1)) := (rc.2 : ℕ) - rc.1
  have impossible : ¬ S.Nonempty := by
    intro hS
    let d := (S.image reach).max' (hS.image reach)
    have hd : d ∈ S.image reach := Finset.max'_mem _ _
    obtain ⟨⟨r, c⟩, hrc, hrcd⟩ := Finset.mem_image.mp hd
    obtain ⟨hr, hc, hn⟩ := (Finset.mem_filter.mp hrc).2
    have hmax (i j : Fin (n + 1)) (hi : (i : ℕ) ≤ p) (hj : p < (j : ℕ))
        (he : A i j ≠ 0 ∨ B i j ≠ 0) : (j : ℕ) - i ≤ (c : ℕ) - r := by
      have hem : (i, j) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hj, he⟩
      have hs : reach (i, j) ≤ d :=
        Finset.le_max' (S.image reach) _ (Finset.mem_image_of_mem reach hem)
      rw [← hrcd] at hs
      exact hs
    have hp' := paired r c hr hc
    have ha : A r c ≠ 0 := by
      intro he
      rw [he, zero_add] at hp'
      exact hn.elim (fun h => h he) (fun h => h hp')
    have hb : B r c ≠ 0 := by
      intro he
      rw [he, add_zero] at hp'
      exact hn.elim (fun h => h hp') (fun h => h he)
    obtain ⟨⟨k, P, hP, hA⟩, ⟨k', Q, hQ, hB⟩⟩ := corner r c hr hc hmax ha hb
    rw [hA, hB] at hp'
    exact proper_terminal_reciprocals_ne_zero P Q hP hQ
      (Nat.sub_pos_of_lt (lt_of_le_of_lt hr hc)) hp'
  intro r c hr hc
  by_contra! hn
  have he : A r c ≠ 0 ∨ B r c ≠ 0 := by
    by_cases ha : A r c = 0
    · exact Or.inr (hn ha)
    · exact Or.inl ha
  exact impossible ⟨(r, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr, hc, he⟩⟩

end SkewRestorationTensor
