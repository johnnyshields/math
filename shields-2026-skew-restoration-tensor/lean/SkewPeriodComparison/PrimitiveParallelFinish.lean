-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/PrimitiveParallelFinish.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/PrimitiveParallelFinish.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/PrimitiveParallelFinish.lean (dependency closure of the cell admission)
import SkewPeriodComparison.PrimitiveClassCorrelation
import SkewJacobiNegative.Base.MongeMinors
import SkewCornerDescent.DirectedRatioEnergy
import SkewCornerDescent.EmptyColumn
import SkewRibbonPeriod.OuterIndependent
import SkewRibbonPeriod.Reduction.RibbonNatives

/-!
# Literal endpoint recovery for parallel primitive comparisons

The positive-entry endpoint cofactors have their increasing permutation as the unique
least-square term.  This uses strict-Monge minimization on the larger weakly feasible
set: the increasing matching in either endpoint minor is already strictly feasible.

The paired lag identities are evaluated by the first two nonzero series jets, without
forming a formal logarithm.  A repeated literal motif gives an actual divisor root;
in the row case the empty gauge transports the root, not the source-minimality premise.
-/

namespace SkewPeriodComparison.PrimitiveParallelFinish

open Finset Matrix MvPolynomial
open SkewClassInflation (ConnectedProfile)
open SkewJacobiNegative (CompleteRing complete complete_of_pos)
open SkewJacobiNegative.GeneralHessenberg
open SkewJacobiNegative.Base (squareWeight matchingFeasible matchingCost initialForm
  monomialValuation identity_cost_lt_matching monomialValuation_eq_of_homogeneous
  initialForm_sum_unique initialForm_eq_of_homogeneous monomialValuation_zero)
open AtomInventory AtomInventoryWindows PrimitiveClassCorrelation

open PrimitiveParallelClasses (length_copies getD_copies)
private abbrev EndpointField := FractionRing CompleteRing
private noncomputable abbrev fieldMap := algebraMap CompleteRing EndpointField

private noncomputable def positiveTerm {n : ℕ} (A d : Fin n → ℤ)
    (u : ℚ) (σ : Equiv.Perm (Fin n)) : CompleteRing :=
  C (u * (Equiv.Perm.sign σ : ℤ)) * ∏ i, topEntry (d (σ i) - A i)

private theorem positiveTerm_homogeneous {n : ℕ} (A d : Fin n → ℤ)
    (u : ℚ) (σ : Equiv.Perm (Fin n)) (hf : ∀ i, A i < d (σ i)) :
    IsWeightedHomogeneous squareWeight.generatorWeight (positiveTerm A d u σ)
      (matchingCost squareWeight A d σ) := by
  have hgen (i : Fin n) :
      IsWeightedHomogeneous squareWeight.generatorWeight (topEntry (d (σ i) - A i))
        (squareWeight.weight (d (σ i) - A i).toNat) := by
    have hp : 0 < d (σ i) - A i := sub_pos.mpr (hf i)
    rw [topEntry, ite_eq_left hp, complete_of_pos hp]
    exact isWeightedHomogeneous_X ℚ _ _
  unfold positiveTerm matchingCost
  exact (IsWeightedHomogeneous.prod Finset.univ
    (fun i => topEntry (d (σ i) - A i)) (fun i => squareWeight.weight (d (σ i) - A i).toNat)
    (fun i _ => hgen i)).C_mul _

private theorem positiveTerm_ne_zero {n : ℕ} (A d : Fin n → ℤ)
    {u : ℚ} (hu : u ≠ 0) (σ : Equiv.Perm (Fin n)) (hf : ∀ i, A i < d (σ i)) :
    positiveTerm A d u σ ≠ 0 := by
  unfold positiveTerm
  apply mul_ne_zero
  · rw [C_ne_zero]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [hu, h]
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => by
      have hp := sub_pos.mpr (hf i)
      rw [topEntry, ite_eq_left hp, complete_of_pos hp]
      exact X_ne_zero _

private theorem positiveTerm_eq_zero {n : ℕ} (A d : Fin n → ℤ)
    (u : ℚ) (σ : Equiv.Perm (Fin n)) (hf : ¬ ∀ i, A i < d (σ i)) :
    positiveTerm A d u σ = 0 := by
  classical
  obtain ⟨i, hi⟩ := not_forall.mp hf
  unfold positiveTerm
  have hz : topEntry (d (σ i) - A i) = 0 := ite_eq_right fun h => hi (sub_pos.mp h)
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, mul_zero]

/-- Least-square part of the determinant with strictly positive entries only. -/
private theorem positiveMinor_initial {n : ℕ} (A d : Fin n → ℤ)
    (hA : StrictMono A) (hd : StrictMono d) (hf : ∀ i, A i < d i) {u : ℚ} (hu : u ≠ 0) :
    initialForm squareWeight.generatorWeight
        (C u * (Matrix.of fun i j : Fin n => topEntry (d j - A i)).det) =
      C u * ∏ i, complete (d i - A i) := by
  classical
  let e : Equiv.Perm (Fin n) := Equiv.refl _
  have hexp : C u * (Matrix.of fun i j : Fin n => topEntry (d j - A i)).det =
      ∑ σ, positiveTerm A d u σ := by
    rw [AlgebraicCombinatorics.Det.det_eq_sum_sign_prod_textbook, mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    simp only [positiveTerm, Matrix.of_apply, Units.smul_def, zsmul_eq_mul,
      ← map_intCast (C : ℚ →+* CompleteRing), map_mul, mul_assoc]
  have he : ∀ i, A i < d (e i) := hf
  have hne := positiveTerm_ne_zero A d hu e he
  have hval (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, A i < d (σ i)) :
      monomialValuation squareWeight.generatorWeight (positiveTerm A d u σ) =
        (matchingCost squareWeight A d σ : WithTop ℝ) :=
    monomialValuation_eq_of_homogeneous (positiveTerm_ne_zero A d hu σ hσ)
      (positiveTerm_homogeneous A d u σ hσ)
  have hmin (σ : Equiv.Perm (Fin n)) (_ : σ ∈ (univ : Finset (Equiv.Perm (Fin n)))) (hσ : σ ≠ e) :
      monomialValuation squareWeight.generatorWeight (positiveTerm A d u e) <
        monomialValuation squareWeight.generatorWeight (positiveTerm A d u σ) := by
    rw [hval e he]
    by_cases h : ∀ i, A i < d (σ i)
    · rw [hval σ h]
      exact WithTop.coe_lt_coe.mpr (identity_cost_lt_matching squareWeight hA hd
        (fun i => (h i).le : matchingFeasible A d σ) hσ)
    · rw [positiveTerm_eq_zero A d u σ h, monomialValuation_zero]
      exact WithTop.coe_lt_top _
  rw [hexp, (initialForm_sum_unique univ (positiveTerm A d u) (mem_univ e) hne hmin).1,
    initialForm_eq_of_homogeneous hne (positiveTerm_homogeneous A d u e he)]
  simp [positiveTerm, e, topEntry, hf]

private theorem deleted_val {n : ℕ} (i : Fin (n + 1)) (j : Fin n) :
    (i.succAbove j).val = if j.val < i.val then j.val else j.val + 1 := by
  by_cases h : j.val < i.val
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, ite_eq_left h]
    rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (Nat.le_of_not_gt h), ite_eq_right h]
    rfl

private theorem cofactor_eq_minor {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) CompleteRing) (i j : Fin (n + 1)) :
    SkewRibbonPeriod.cof M i j = (-1) ^ (i.val + j.val) *
      (M.submatrix i.succAbove j.succAbove).det := by
  rw [SkewRibbonPeriod.cof_eq_updateRow, ← Matrix.adjugate_apply,
    Matrix.adjugate_fin_succ_eq_det_submatrix]

private noncomputable def leftDiagonal (P : ConnectedProfile) (i : Fin (P.1 + 1))
    (j : Fin P.1) : CompleteRing :=
  if j.val < i.val then complete (P.2.r j.castSucc) else complete (P.2.g j)

private noncomputable def rightDiagonal (P : ConnectedProfile) (i : Fin (P.1 + 1))
    (j : Fin P.1) : CompleteRing :=
  if j.val < i.val then complete (P.2.g j) else complete (P.2.r j.succ)

private theorem left_deleted_difference (P : ConnectedProfile) (i : Fin (P.1 + 1)) (j : Fin P.1) :
    P.2.xi (i.succAbove j) - P.2.zeta ((Fin.last P.1).succAbove j) =
      if j.val < i.val then (P.2.r j.castSucc : ℤ) else P.2.g j := by
  have hr : (Fin.last P.1).succAbove j = j.castSucc := by
    apply Fin.ext
    rw [deleted_val]
    simp [j.isLt]
  rw [hr]
  by_cases h : j.val < i.val
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, ite_eq_left h, P.2.xi_sub_zeta]
  · rw [Fin.succAbove_of_le_castSucc _ _ (Nat.le_of_not_gt h), ite_eq_right h,
      P.2.xi_succ_sub_zeta_castSucc]

private theorem right_deleted_difference (P : ConnectedProfile) (i : Fin (P.1 + 1)) (j : Fin P.1) :
    P.2.xi ((0 : Fin (P.1 + 1)).succAbove j) - P.2.zeta (i.succAbove j) =
      if j.val < i.val then (P.2.g j : ℤ) else P.2.r j.succ := by
  have hr : (0 : Fin (P.1 + 1)).succAbove j = j.succ := by
    apply Fin.ext
    rw [deleted_val]
    simp
  rw [hr]
  by_cases h : j.val < i.val
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, ite_eq_left h, P.2.xi_succ_sub_zeta_castSucc]
  · rw [Fin.succAbove_of_le_castSucc _ _ (Nat.le_of_not_gt h), ite_eq_right h, P.2.xi_sub_zeta]

private theorem initial_endpoint_minor (P : ConnectedProfile) (i j : Fin (P.1 + 1))
    (hp : ∀ k, 0 < P.2.xi (i.succAbove k) - P.2.zeta (j.succAbove k)) :
    initialForm squareWeight.generatorWeight
        ((-1) ^ P.1 * SkewRibbonPeriod.cof (topBoard P) i j) =
      C ((-1 : ℚ) ^ (P.1 + (i.val + j.val))) *
        ∏ k, complete (P.2.xi (i.succAbove k) - P.2.zeta (j.succAbove k)) := by
  let A : Fin P.1 → ℤ := fun k => -P.2.xi (i.succAbove k)
  let d : Fin P.1 → ℤ := fun k => -P.2.zeta (j.succAbove k)
  have hA : StrictMono A := fun _ _ h => neg_lt_neg (P.2.xi_strictAnti (Fin.strictMono_succAbove i h))
  have hd : StrictMono d := fun _ _ h => neg_lt_neg (P.2.zeta_strictAnti (Fin.strictMono_succAbove j h))
  have hf (k : Fin P.1) : A k < d k := by have := hp k; dsimp [A, d]; omega
  have he (k l : Fin P.1) : d l - A k = P.2.xi (i.succAbove k) - P.2.zeta (j.succAbove l) := by
    simp [A, d]; ring
  rw [cofactor_eq_minor, ← mul_assoc, ← pow_add]
  have h := positiveMinor_initial A d hA hd hf
    (pow_ne_zero (P.1 + (i.val + j.val)) (neg_ne_zero.mpr one_ne_zero : (-1 : ℚ) ≠ 0))
  have hmat : (Matrix.of fun k l => topEntry (d l - A k)) =
      (topBoard P).submatrix i.succAbove j.succAbove := by
    ext k l
    simp only [he, topBoard, Matrix.submatrix_apply, Matrix.of_apply]
  rw [hmat] at h
  simpa only [he, map_pow, map_neg, map_one] using h

private theorem left_initial (P : ConnectedProfile) (hP : PositiveBlock P) (i : Fin (P.1 + 1)) :
    initialForm squareWeight.generatorWeight (leftTerm P i) =
      C ((-1 : ℚ) ^ (P.1 + (i.val + P.1))) * ∏ j, leftDiagonal P i j := by
  unfold leftTerm
  rw [initial_endpoint_minor]
  · simp only [Fin.val_last, left_deleted_difference]; congr 1
    apply prod_congr rfl
    intro j _
    simp only [leftDiagonal]
    split_ifs <;> rfl
  · intro j
    rw [left_deleted_difference]
    split_ifs
    · exact_mod_cast P.2.r_pos _
    · exact_mod_cast hP j

private theorem right_initial (P : ConnectedProfile) (hP : PositiveBlock P) (i : Fin (P.1 + 1)) :
    initialForm squareWeight.generatorWeight (rightTerm P i) =
      C ((-1 : ℚ) ^ (P.1 + i.val)) * ∏ j, rightDiagonal P i j := by
  unfold rightTerm
  rw [initial_endpoint_minor]
  · simp only [Fin.val_zero, zero_add, right_deleted_difference]; congr 1
    apply prod_congr rfl
    intro j _
    simp only [rightDiagonal]
    split_ifs <;> rfl
  · intro j
    rw [right_deleted_difference]
    split_ifs
    · exact_mod_cast hP j
    · exact_mod_cast P.2.r_pos _

private def leftOffset (P : ConnectedProfile) (i : Fin (P.1 + 1)) : ℕ :=
  (P.2.xi 0 - P.2.xi i).toNat

private def rightOffset (P : ConnectedProfile) (i : Fin (P.1 + 1)) : ℕ :=
  (P.2.zeta i).toNat

private theorem leftOffset_strictMono (P : ConnectedProfile) : StrictMono (leftOffset P) := by
  intro i j hij
  have hx := P.2.xi_strictAnti hij
  have hi := P.2.xi_strictAnti.antitone (Fin.zero_le i)
  dsimp [leftOffset]
  omega

private theorem rightOffset_strictAnti (P : ConnectedProfile) : StrictAnti (rightOffset P) := by
  intro i j hij
  have hx := P.2.zeta_strictAnti hij
  have hj := P.2.zeta_nonneg j
  dsimp [rightOffset]
  omega

private theorem fieldMap_injective : Function.Injective fieldMap :=
  IsFractionRing.injective CompleteRing EndpointField

private theorem complete_nat_ne_zero {a : ℕ} (ha : 0 < a) : complete (a : ℤ) ≠ 0 := by
  rw [complete_of_pos (by exact_mod_cast ha)]
  exact X_ne_zero _

private theorem leftDiagonal_ne_zero (P : ConnectedProfile) (hP : PositiveBlock P)
    (i : Fin (P.1 + 1)) (j : Fin P.1) : leftDiagonal P i j ≠ 0 := by
  unfold leftDiagonal
  split_ifs
  · exact complete_nat_ne_zero (P.2.r_pos _)
  · exact complete_nat_ne_zero (hP j)

private theorem rightDiagonal_ne_zero (P : ConnectedProfile) (hP : PositiveBlock P)
    (i : Fin (P.1 + 1)) (j : Fin P.1) : rightDiagonal P i j ≠ 0 := by
  unfold rightDiagonal
  split_ifs
  · exact complete_nat_ne_zero (hP j)
  · exact complete_nat_ne_zero (P.2.r_pos _)

private theorem leftTerm_ne_zero (P : ConnectedProfile) (hP : PositiveBlock P)
    (i : Fin (P.1 + 1)) : fieldMap (leftTerm P i) ≠ 0 := by
  intro hz
  have h := left_initial P hP i
  rw [fieldMap_injective (hz.trans (map_zero fieldMap).symm),
    SkewJacobiNegative.Base.initialForm_zero] at h
  exact (mul_ne_zero (by simp) (prod_ne_zero_iff.mpr fun j _ => leftDiagonal_ne_zero P hP i j))
    h.symm

private theorem rightTerm_ne_zero (P : ConnectedProfile) (hP : PositiveBlock P)
    (i : Fin (P.1 + 1)) : fieldMap (rightTerm P i) ≠ 0 := by
  intro hz
  have h := right_initial P hP i
  rw [fieldMap_injective (hz.trans (map_zero fieldMap).symm),
    SkewJacobiNegative.Base.initialForm_zero] at h
  exact (mul_ne_zero (by simp) (prod_ne_zero_iff.mpr fun j _ => rightDiagonal_ne_zero P hP i j))
    h.symm

private theorem coeff_finite_endpoints {n : ℕ} (D : Fin n → ℕ)
    (hD : Function.Injective D) (f : Fin n → EndpointField) (e : ℕ) :
    PowerSeries.coeff e (∑ i, PowerSeries.monomial (D i) (f i)) =
      if h : ∃ i, D i = e then f (Classical.choose h) else 0 := by
  classical
  simp only [map_sum, PowerSeries.coeff_monomial]
  by_cases h : ∃ i, D i = e
  · rw [dite_eq_left h, sum_eq_single (Classical.choose h)]
    · rw [ite_eq_left (Classical.choose_spec h).symm]
    · intro i _ hi
      apply ite_eq_right
      exact fun he => hi (hD (he.symm.trans (Classical.choose_spec h).symm))
    · simp
  · rw [dite_eq_right h]
    exact sum_eq_zero fun i _ => ite_eq_right fun he => h ⟨i, he.symm⟩

private theorem offset_index_eq {n S : ℕ} (D E : Fin n → ℕ)
    (hD : StrictMono D) (hE : StrictMono E)
    (hSupp : ∀ e, 2 * e < S → ((∃ i, D i = e) ↔ (∃ i, E i = e)))
    (i : Fin n) (hi : 2 * D i < S) : D i = E i := by
  have aux (k : ℕ) : ∀ i : Fin n, i.val = k → 2 * D i < S → D i = E i := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro i hik hi
      obtain ⟨j, hj⟩ := (hSupp (D i) hi).mp ⟨i, rfl⟩
      rcases lt_trichotomy j i with hij | rfl | hij
      · have hsmall := ih j.val (by omega) j rfl (by have := hD hij; omega)
        exact False.elim ((hD hij).ne (hsmall.trans hj))
      · exact hj.symm
      · have he := hE hij
        obtain ⟨l, hl⟩ := (hSupp (E i) (by omega)).mpr ⟨i, rfl⟩
        have hli : l < i := hD.lt_iff_lt.mp (by omega)
        have hsmall := ih l.val (by omega) l rfl (by omega)
        exact False.elim ((hE hli).ne (hsmall.symm.trans hl))
  exact aux i.val i rfl hi

private theorem early_endpoint_term {n S : ℕ} (D E : Fin n → ℕ) (hD : StrictMono D)
    (hE : StrictMono E) (f g : Fin n → EndpointField) (hf : ∀ i, f i ≠ 0)
    (hg : ∀ i, g i ≠ 0)
    (h : ∀ e, 2 * e < S →
      PowerSeries.coeff e (∑ i, PowerSeries.monomial (D i) (f i)) =
      PowerSeries.coeff e (∑ i, PowerSeries.monomial (E i) (g i)))
    (i : Fin n) (hi : 2 * D i < S) : f i = g i := by
  classical
  have hSupp (e : ℕ) (he : 2 * e < S) : (∃ i, D i = e) ↔ (∃ i, E i = e) := by
    have hc := h e he
    rw [coeff_finite_endpoints _ hD.injective, coeff_finite_endpoints _ hE.injective] at hc
    by_cases h₁ : ∃ i, D i = e <;> by_cases h₂ : ∃ i, E i = e
    · simp [h₁, h₂]
    · rw [dite_eq_left h₁, dite_eq_right h₂] at hc
      exact False.elim (hf _ hc)
    · rw [dite_eq_right h₁, dite_eq_left h₂] at hc
      exact False.elim (hg _ hc.symm)
    · simp [h₁, h₂]
  have he := offset_index_eq D E hD hE hSupp i hi
  have hc := h (D i) hi
  rw [coeff_finite_endpoints _ hD.injective, coeff_finite_endpoints _ hE.injective] at hc
  have h₁ : ∃ j, D j = D i := ⟨i, rfl⟩
  have h₂ : ∃ j, E j = D i := ⟨i, he.symm⟩
  rw [dite_eq_left h₁, dite_eq_left h₂, hD.injective (Classical.choose_spec h₁),
    hE.injective ((Classical.choose_spec h₂).trans he)] at hc
  exact hc

private theorem early_right_term {n S : ℕ} (D E : Fin n → ℕ) (hD : StrictAnti D)
    (hE : StrictAnti E) (f g : Fin n → EndpointField) (hf : ∀ i, f i ≠ 0)
    (hg : ∀ i, g i ≠ 0)
    (h : ∀ e, 2 * e < S →
      PowerSeries.coeff e (∑ i, PowerSeries.monomial (D i) (f i)) =
      PowerSeries.coeff e (∑ i, PowerSeries.monomial (E i) (g i)))
    (i : Fin n) (hi : 2 * D i < S) : f i = g i := by
  let rev : Equiv.Perm (Fin n) := Fin.revPerm
  have hm (F : Fin n → ℕ) (a : Fin n → EndpointField) :
      (∑ j, PowerSeries.monomial (F (rev j)) (a (rev j))) =
        ∑ j, PowerSeries.monomial (F j) (a j) :=
    Equiv.sum_comp rev (fun j => PowerSeries.monomial (F j) (a j))
  have h' (e : ℕ) (he : 2 * e < S) :
      PowerSeries.coeff e (∑ j, PowerSeries.monomial ((D ∘ rev) j) ((f ∘ rev) j)) =
      PowerSeries.coeff e (∑ j, PowerSeries.monomial ((E ∘ rev) j) ((g ∘ rev) j)) := by
    simpa only [Function.comp_apply, hm] using h e he
  have he (F : Fin n → ℕ) (hF : StrictAnti F) : StrictMono (F ∘ rev) := by
    intro i j hij
    exact hF (Fin.rev_strictAnti hij)
  have hrev : rev (rev i) = i := Fin.rev_rev i
  have hx : 2 * (D ∘ rev) (rev i) < S := by simpa only [Function.comp_apply, hrev] using hi
  simpa only [Function.comp_apply, hrev] using
    early_endpoint_term (D ∘ rev) (E ∘ rev) (he D hD) (he E hE) (f ∘ rev) (g ∘ rev)
      (fun j => hf _) (fun j => hg _) h' (rev i) hx

private theorem diagonal_products_adjacent {n : ℕ}
    (P : SkewJacobiNegative.Gluing.Profile n) (j : Fin n) :
    ((∏ i, leftDiagonal ⟨n, P⟩ j.succ i) * complete (P.g j) =
      (∏ i, leftDiagonal ⟨n, P⟩ j.castSucc i) * complete (P.r j.castSucc)) ∧
    ((∏ i, rightDiagonal ⟨n, P⟩ j.castSucc i) * complete (P.g j) =
      (∏ i, rightDiagonal ⟨n, P⟩ j.succ i) * complete (P.r j.succ)) := by
  classical
  have hcut (i : Fin n) (hi : i ∈ (univ : Finset (Fin n)).erase j) :
      (i.val < j.succ.val) ↔ (i.val < j.castSucc.val) := by
    have hne := Finset.ne_of_mem_erase hi
    have hv : i.val ≠ j.val := fun h => hne (Fin.ext h)
    simp only [Fin.val_succ, Fin.val_castSucc]
    omega
  have hL : (∏ i ∈ (univ : Finset (Fin n)).erase j, leftDiagonal ⟨n, P⟩ j.succ i) =
      ∏ i ∈ (univ : Finset (Fin n)).erase j, leftDiagonal ⟨n, P⟩ j.castSucc i := by
    apply prod_congr rfl
    intro i hi
    simp only [leftDiagonal, hcut i hi]
  have hR : (∏ i ∈ (univ : Finset (Fin n)).erase j, rightDiagonal ⟨n, P⟩ j.castSucc i) =
      ∏ i ∈ (univ : Finset (Fin n)).erase j, rightDiagonal ⟨n, P⟩ j.succ i := by
    apply prod_congr rfl
    intro i hi
    simp only [rightDiagonal, hcut i hi]
  constructor
  · rw [← mul_prod_erase _ (leftDiagonal ⟨n, P⟩ j.succ) (mem_univ j),
      ← mul_prod_erase _ (leftDiagonal ⟨n, P⟩ j.castSucc) (mem_univ j), hL]
    simp only [leftDiagonal, Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_self, lt_self_iff_false,
      ite_true, ite_false]
    ring
  · rw [← mul_prod_erase _ (rightDiagonal ⟨n, P⟩ j.castSucc) (mem_univ j),
      ← mul_prod_erase _ (rightDiagonal ⟨n, P⟩ j.succ) (mem_univ j), hR]
    simp only [rightDiagonal, Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_self, lt_self_iff_false,
      ite_true, ite_false]
    ring

private theorem complete_pair_injective {r s d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (hr : d < r) (hs : e < s)
    (h : complete (r : ℤ) * complete (e : ℤ) = complete (s : ℤ) * complete (d : ℤ)) :
    r = s ∧ d = e := by
  classical
  let a : ℕ+ := ⟨r, by omega⟩
  let b : ℕ+ := ⟨s, by omega⟩
  let c : ℕ+ := ⟨d, hd⟩
  let k : ℕ+ := ⟨e, he⟩
  have hprod : (MvPolynomial.X a : CompleteRing) * MvPolynomial.X k =
      MvPolynomial.X b * MvPolynomial.X c := by
    simpa only [complete_of_pos (show (0 : ℤ) < r by omega),
      complete_of_pos (show (0 : ℤ) < s by omega), complete_of_pos (show (0 : ℤ) < d by omega),
      complete_of_pos (show (0 : ℤ) < e by omega), Int.toNat_natCast] using h
  have hr' : a = b := by
    by_contra hab
    have hac : a ≠ c := fun hh => (Nat.ne_of_gt hr) (congrArg PNat.val hh)
    have hh := congrArg (MvPolynomial.degreeOf a) hprod
    rw [degreeOf_mul_eq (X_ne_zero a) (X_ne_zero k),
      degreeOf_mul_eq (X_ne_zero b) (X_ne_zero c),
      degreeOf_X_self, degreeOf_X_of_ne hab, degreeOf_X_of_ne hac] at hh
    omega
  rw [← hr'] at hprod
  have hX := mul_left_cancel₀ (X_ne_zero a) hprod
  have hck : c = k := by
    by_contra hc
    have hh := congrArg (MvPolynomial.degreeOf c) hX
    rw [degreeOf_X_of_ne hc, degreeOf_X_self] at hh
    omega
  exact ⟨congrArg PNat.val hr', congrArg PNat.val hck⟩

private theorem two_products_recover {A B : CompleteRing} (hA : A ≠ 0)
    {r s d e : ℕ} (hd : 0 < d) (he : 0 < e) (hr : d < r) (hs : e < s)
    (h₁ : B * complete (d : ℤ) = A * complete (r : ℤ))
    (h₂ : B * complete (e : ℤ) = A * complete (s : ℤ)) :
    r = s ∧ d = e := by
  apply complete_pair_injective hd he hr hs
  apply mul_left_cancel₀ hA
  calc
    A * (complete (r : ℤ) * complete (e : ℤ)) =
        (A * complete (r : ℤ)) * complete (e : ℤ) := by ring
    _ = (B * complete (d : ℤ)) * complete (e : ℤ) := by rw [h₁]
    _ = (B * complete (e : ℤ)) * complete (d : ℤ) := by ring
    _ = A * (complete (s : ℤ) * complete (d : ℤ)) := by rw [h₂, mul_assoc]

private theorem left_adjacent_recovers {n : ℕ} (P Q : SkewJacobiNegative.Gluing.Profile n)
    (hP : PositiveBlock ⟨n, P⟩) (hQ : PositiveBlock ⟨n, Q⟩) (j : Fin n)
    (h₀ : leftTerm ⟨n, P⟩ j.castSucc = leftTerm ⟨n, Q⟩ j.castSucc)
    (h₁ : leftTerm ⟨n, P⟩ j.succ = leftTerm ⟨n, Q⟩ j.succ) :
    P.r j.castSucc = Q.r j.castSucc ∧ P.g j = Q.g j := by
  have hprod (i : Fin (n + 1)) (h : leftTerm ⟨n, P⟩ i = leftTerm ⟨n, Q⟩ i) :
      (∏ k, leftDiagonal ⟨n, P⟩ i k) = ∏ k, leftDiagonal ⟨n, Q⟩ i k := by
    have hh := congrArg (initialForm squareWeight.generatorWeight) h
    rw [left_initial _ hP, left_initial _ hQ] at hh
    exact mul_left_cancel₀ (by simp) hh
  obtain ⟨hp, -⟩ := diagonal_products_adjacent P j
  obtain ⟨hq, -⟩ := diagonal_products_adjacent Q j
  rw [← hprod j.castSucc h₀, ← hprod j.succ h₁] at hq
  exact two_products_recover
    (prod_ne_zero_iff.mpr fun k _ => leftDiagonal_ne_zero _ hP _ k)
    (hP j) (hQ j) (P.g_lt_castSucc j) (Q.g_lt_castSucc j) hp hq

private theorem right_adjacent_recovers {n : ℕ} (P Q : SkewJacobiNegative.Gluing.Profile n)
    (hP : PositiveBlock ⟨n, P⟩) (hQ : PositiveBlock ⟨n, Q⟩) (j : Fin n)
    (h₀ : rightTerm ⟨n, P⟩ j.castSucc = rightTerm ⟨n, Q⟩ j.castSucc)
    (h₁ : rightTerm ⟨n, P⟩ j.succ = rightTerm ⟨n, Q⟩ j.succ) :
    P.r j.succ = Q.r j.succ ∧ P.g j = Q.g j := by
  have hprod (i : Fin (n + 1)) (h : rightTerm ⟨n, P⟩ i = rightTerm ⟨n, Q⟩ i) :
      (∏ k, rightDiagonal ⟨n, P⟩ i k) = ∏ k, rightDiagonal ⟨n, Q⟩ i k := by
    have hh := congrArg (initialForm squareWeight.generatorWeight) h
    rw [right_initial _ hP, right_initial _ hQ] at hh
    exact mul_left_cancel₀ (by simp) hh
  obtain ⟨-, hp⟩ := diagonal_products_adjacent P j
  obtain ⟨-, hq⟩ := diagonal_products_adjacent Q j
  rw [← hprod j.castSucc h₀, ← hprod j.succ h₁] at hq
  exact two_products_recover
    (prod_ne_zero_iff.mpr fun k _ => rightDiagonal_ne_zero _ hP _ k)
    (hP j) (hQ j) (P.g_lt_succ j) (Q.g_lt_succ j) hp hq

private theorem coeff_congr_mul_left (A B C : PowerSeries EndpointField) (d : ℕ)
    (h : ∀ e ≤ d, PowerSeries.coeff e A = PowerSeries.coeff e B) :
    PowerSeries.coeff d (A * C) = PowerSeries.coeff d (B * C) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine sum_congr rfl fun ij hij => ?_
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [h ij.1 (by omega)]

private theorem early_right_eq {P Q : ConnectedProfile} (hP : PositiveBlock P)
    (hclass : atomData P = atomData Q)
    (hL : ∀ d, 2 * d < spN P →
      PowerSeries.coeff d (leftEndpoint P) = PowerSeries.coeff d (leftEndpoint Q)) :
    ∀ d, 2 * d < spN P →
      PowerSeries.coeff d (rightEndpoint P) = PowerSeries.coeff d (rightEndpoint Q) := by
  intro d hd
  have hm (e : ℕ) (he : e ≤ d) :
      PowerSeries.coeff e (leftEndpoint P * rightEndpoint P) =
        PowerSeries.coeff e (leftEndpoint P * rightEndpoint Q) := by
    calc
      _ = PowerSeries.coeff e (leftEndpoint Q * rightEndpoint Q) := by
        rw [coeff_endpoint_product, coeff_endpoint_product,
          endpointCross_self_eq_of_class hclass e (by omega)]
      _ = _ := (coeff_congr_mul_left _ _ _ _ (fun f hf => hL f (by omega))).symm
  have hr := coeff_congr_mul_left _ _ ((leftEndpoint P)⁻¹) d hm
  have hu := PowerSeries.mul_inv_cancel _ (left_endpoint_constant_ne_zero P hP)
  simpa only [show leftEndpoint P * rightEndpoint P * (leftEndpoint P)⁻¹ =
      rightEndpoint P by rw [mul_right_comm, hu, one_mul],
    show leftEndpoint P * rightEndpoint Q * (leftEndpoint P)⁻¹ =
      rightEndpoint Q by rw [mul_right_comm, hu, one_mul]] using hr

private theorem offset_pair (P : ConnectedProfile) (j : Fin P.1) :
    leftOffset P j.succ + rightOffset P j.castSucc + P.2.g j = spN P := by
  have hx := P.2.xi_strictAnti.antitone (Fin.zero_le j.succ)
  have hz := P.2.zeta_nonneg j.castSucc
  have hg := P.2.xi_succ_sub_zeta_castSucc j
  have hs := spN_cast P
  dsimp [leftOffset, rightOffset]
  omega

/-- The left endpoint of a positive-gap atom, through strictly less than half its span,
determines its literal profile within its top-polynomial class (`lem:positive-endpoints`). -/
theorem eq_of_early_left {P Q : ConnectedProfile} (hP : PositiveBlock P) (hQ : PositiveBlock Q)
    (hclass : atomData P = atomData Q)
    (hL : ∀ d, 2 * d < spN P →
      PowerSeries.coeff d (leftEndpoint P) = PowerSeries.coeff d (leftEndpoint Q)) : P = Q := by
  classical
  have hR := early_right_eq hP hclass hL
  obtain ⟨n, U⟩ := P
  obtain ⟨m, V⟩ := Q
  have hnm : n = m := Nat.succ.inj (congrArg Prod.fst hclass)
  subst m
  let X : ConnectedProfile := ⟨n, U⟩
  let Y : ConnectedProfile := ⟨n, V⟩
  have hLt (i : Fin (n + 1)) (hi : 2 * leftOffset X i < spN X) :
      leftTerm X i = leftTerm Y i :=
    fieldMap_injective (early_endpoint_term (leftOffset X) (leftOffset Y)
      (leftOffset_strictMono X) (leftOffset_strictMono Y) _ _ (leftTerm_ne_zero X hP)
      (leftTerm_ne_zero Y hQ) hL i hi)
  have hRt (i : Fin (n + 1)) (hi : 2 * rightOffset X i < spN X) :
      rightTerm X i = rightTerm Y i :=
    fieldMap_injective (early_right_term (rightOffset X) (rightOffset Y)
      (rightOffset_strictAnti X) (rightOffset_strictAnti Y) _ _ (rightTerm_ne_zero X hP)
      (rightTerm_ne_zero Y hQ) hR i hi)
  have hLeft (j : Fin n) (hj : 2 * leftOffset X j.succ < spN X) :
      U.r j.castSucc = V.r j.castSucc ∧ U.g j = V.g j := by
    have hlt := leftOffset_strictMono X (Fin.castSucc_lt_succ (i := j))
    exact left_adjacent_recovers U V hP hQ j (hLt _ (by omega)) (hLt _ hj)
  have hRight (j : Fin n) (hj : 2 * rightOffset X j.castSucc < spN X) :
      U.r j.succ = V.r j.succ ∧ U.g j = V.g j := by
    have hlt := rightOffset_strictAnti X (Fin.castSucc_lt_succ (i := j))
    exact right_adjacent_recovers U V hP hQ j (hRt _ hj) (hRt _ (by omega))
  have hcover (j : Fin n) :
      2 * leftOffset X j.succ < spN X ∨ 2 * rightOffset X j.castSucc < spN X := by
    have hh := offset_pair X j
    have hg := hP j
    change 0 < X.2.g j at hg
    omega
  have hgap (j : Fin n) : U.g j = V.g j := by
    rcases hcover j with h | h
    · exact (hLeft j h).2
    · exact (hRight j h).2
  have hrow (i k : Fin (n + 1)) (hik : i < k) (hi : U.r i ≠ V.r i) : U.r k = V.r k := by
    let j : Fin n := ⟨i.val, by omega⟩
    let l : Fin n := ⟨k.val - 1, by omega⟩
    have hj : j.castSucc = i := Fin.ext rfl
    have hl : l.succ = k := Fin.ext (by dsimp [l]; omega)
    have hjl : j.castSucc ≤ l.castSucc := by change i.val ≤ k.val - 1; omega
    rcases hcover j with hh | hh
    · exact (hi (hj ▸ (hLeft j hh).1)).elim
    · have hmono := (rightOffset_strictAnti X).antitone hjl
      exact hl ▸ (hRight l (by omega)).1
  have hs : U.xi 0 = V.xi 0 := congrArg (fun c : AtomClass => c.2.1) hclass
  have hsum : (∑ i, (U.r i : ℤ)) = ∑ i, (V.r i : ℤ) := by
    rw [SkewClassInflation.profile_span_sum, SkewClassInflation.profile_span_sum,
      sum_congr rfl (fun j _ => congrArg (fun x : ℕ => (x : ℤ)) (hgap j))] at hs
    exact sub_left_injective hs
  have hr : U.r = V.r := by
    funext i
    by_contra hi
    have hother : ∀ k ∈ (univ : Finset (Fin (n + 1))).erase i, U.r k = V.r k := by
      intro k hk
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hk) with hh | hh
      · by_contra hn
        exact hi (hrow k i hh hn)
      · exact hrow i k hh hi
    rw [← add_sum_erase _ (fun k => (U.r k : ℤ)) (mem_univ i),
      ← add_sum_erase _ (fun k => (V.r k : ℤ)) (mem_univ i),
      sum_congr rfl (fun k hk => congrArg (fun x : ℕ => (x : ℤ)) (hother k hk))] at hsum
    exact hi (by omega)
  have he : U = V := SkewJacobiNegative.Gluing.Profile.ext hr (funext hgap)
  rw [he]

private theorem left_constant (P : ConnectedProfile) :
    PowerSeries.constantCoeff (leftEndpoint P) = fieldMap ((-1) ^ P.1 * kk P) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  change PowerSeries.coeff 0
    (∑ i, PowerSeries.monomial (leftOffset P i) (fieldMap (leftTerm P i))) = _
  rw [coeff_finite_endpoints (leftOffset P) (leftOffset_strictMono P).injective]
  have h₀ : leftOffset P 0 = 0 := by simp [leftOffset]
  have h : ∃ i, leftOffset P i = 0 := ⟨0, h₀⟩
  rw [dite_eq_left h, (leftOffset_strictMono P).injective ((Classical.choose_spec h).trans h₀.symm)]
  rw [leftTerm, ← kk_eq_top_cof]

private theorem left_constant_eq {P Q : ConnectedProfile} (h : atomData P = atomData Q) :
    PowerSeries.constantCoeff (leftEndpoint P) = PowerSeries.constantCoeff (leftEndpoint Q) := by
  have hr : P.1 = Q.1 := Nat.succ.inj (congrArg Prod.fst h)
  rw [left_constant, left_constant, hr, kk_eq_kkD, kk_eq_kkD, h]

private noncomputable def leftRatio (P Q : ConnectedProfile) : PowerSeries EndpointField :=
  leftEndpoint P * (leftEndpoint Q)⁻¹

private theorem ratio_constant {P Q : ConnectedProfile} (hQ : PositiveBlock Q)
    (h : atomData P = atomData Q) : PowerSeries.constantCoeff (leftRatio P Q) = 1 := by
  simp only [leftRatio, map_mul, PowerSeries.constantCoeff_inv, left_constant_eq h]
  exact mul_inv_cancel₀ (left_endpoint_constant_ne_zero Q hQ)

private theorem ratio_coeff_iff {P Q : ConnectedProfile} (hQ : PositiveBlock Q)
    {B : ℕ} :
    (∀ d < B, PowerSeries.coeff d (leftRatio P Q) = PowerSeries.coeff d 1) ↔
      ∀ d < B, PowerSeries.coeff d (leftEndpoint P) = PowerSeries.coeff d (leftEndpoint Q) := by
  have hQ0 := left_endpoint_constant_ne_zero Q hQ
  constructor
  · intro h d hd
    have he := coeff_congr_mul_left _ _ (leftEndpoint Q) d (fun e he => h e (he.trans_lt hd))
    simpa only [leftRatio, mul_assoc, PowerSeries.inv_mul_cancel _ hQ0, mul_one, one_mul] using he
  · intro h d hd
    have he := coeff_congr_mul_left _ _ ((leftEndpoint Q)⁻¹) d (fun e he => h e (he.trans_lt hd))
    simpa only [leftRatio, PowerSeries.mul_inv_cancel _ hQ0] using he

private theorem self_ratio (P : ConnectedProfile) (hP : PositiveBlock P) :
    leftRatio P P = 1 :=
  PowerSeries.mul_inv_cancel _ (left_endpoint_constant_ne_zero P hP)

private theorem ratio_inverse (P Q : ConnectedProfile) (hP : PositiveBlock P) (hQ : PositiveBlock Q) :
    (leftRatio P Q)⁻¹ = leftRatio Q P := by
  have hc : PowerSeries.constantCoeff (leftRatio P Q) ≠ 0 := by
    rw [leftRatio, map_mul, PowerSeries.constantCoeff_inv]
    exact mul_ne_zero (left_endpoint_constant_ne_zero P hP)
      (inv_ne_zero (left_endpoint_constant_ne_zero Q hQ))
  apply (PowerSeries.inv_eq_iff_mul_eq_one hc).mpr
  unfold leftRatio
  calc
    _ = (leftEndpoint Q * (leftEndpoint Q)⁻¹) * (leftEndpoint P * (leftEndpoint P)⁻¹) := by ac_rfl
    _ = 1 := by
      rw [PowerSeries.mul_inv_cancel _ (left_endpoint_constant_ne_zero P hP),
        PowerSeries.mul_inv_cancel _ (left_endpoint_constant_ne_zero Q hQ), one_mul]

private theorem eq_of_early_ratio {P Q : ConnectedProfile} (hP : PositiveBlock P)
    (hQ : PositiveBlock Q) (h : atomData P = atomData Q)
    (he : ∀ d, 2 * d < spN P → PowerSeries.coeff d (leftRatio P Q) = PowerSeries.coeff d 1) :
    P = Q := by
  apply eq_of_early_left hP hQ h
  intro d hd
  apply (ratio_coeff_iff hQ (B := d + 1)).mp _ d (Nat.lt_succ_self d)
  intro e he'
  exact he e (by omega)

private theorem coeff_gap_mul {F : Type*} [CommRing F] (A B : PowerSeries F) {w k : ℕ}
    (hA : ∀ e < w, PowerSeries.coeff e A = 0)
    (hB : ∀ e < w, PowerSeries.coeff e B = 0) (hk : k < 2 * w) :
    PowerSeries.coeff k (A * B) = 0 := by
  rw [PowerSeries.coeff_mul]
  apply sum_eq_zero
  intro u hu
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hu
  by_cases h : u.1 < w
  · rw [hA _ h, zero_mul]
  · rw [hB _ (by omega), mul_zero]

private theorem coeff_gap_mul_top {F : Type*} [CommRing F] (A B : PowerSeries F) (w : ℕ)
    (hA : ∀ e < w, PowerSeries.coeff e A = 0)
    (hB : ∀ e < w, PowerSeries.coeff e B = 0) :
    PowerSeries.coeff (2 * w) (A * B) = PowerSeries.coeff w A * PowerSeries.coeff w B := by
  classical
  rw [PowerSeries.coeff_mul, sum_eq_single (w, w)]
  · intro u hu hne
    have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hu
    by_cases h : u.1 < w
    · rw [hA _ h, zero_mul]
    · have hh : u.2 < w := by
        by_contra hn
        exact hne (Prod.ext (by omega) (by omega))
      rw [hB _ hh, mul_zero]
  · intro h
    exact (h (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega))).elim

private theorem coeff_first_mul {F : Type*} [CommRing F] (A B : PowerSeries F) (k : ℕ)
    (hA : ∀ e < k, PowerSeries.coeff e A = 0) :
    PowerSeries.coeff k (A * B) = PowerSeries.coeff k A * PowerSeries.constantCoeff B := by
  classical
  rw [PowerSeries.coeff_mul, sum_eq_single (k, 0), PowerSeries.coeff_zero_eq_constantCoeff_apply]
  · intro u hu hne
    have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hu
    have h : u.1 < k := by
      by_contra hn
      exact hne (Prod.ext (by omega) (by omega))
    rw [hA _ h, zero_mul]
  · intro h
    exact (h (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega))).elim

private theorem reciprocal_second_coeff {F : Type*} [Field F] (q : PowerSeries F) {w : ℕ}
    (hw : 0 < w) (h₀ : PowerSeries.constantCoeff q = 1)
    (hlow : ∀ e, 0 < e → e < w → PowerSeries.coeff e q = 0) :
    PowerSeries.coeff (2 * w) q + PowerSeries.coeff (2 * w) q⁻¹ =
      PowerSeries.coeff w q ^ 2 := by
  have hq : ∀ e < w, PowerSeries.coeff e (q - 1) = 0 := by
    intro e he
    rcases Nat.eq_zero_or_pos e with rfl | hp
    · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, h₀]
    · simp [PowerSeries.coeff_one, hp.ne', hlow e hp he]
  have hi := PowerSeries.mul_inv_cancel q (by rw [h₀]; exact one_ne_zero)
  have hi₀ : PowerSeries.constantCoeff q⁻¹ = 1 := by simp [h₀]
  have hfac : q + q⁻¹ - 2 = ((q - 1) * (q - 1)) * q⁻¹ := by
    calc
      _ = (q * q - q - q + 1) * q⁻¹ := by
        rw [add_mul, sub_mul, sub_mul, mul_assoc, hi, mul_one, one_mul]
        ring
      _ = _ := by ring
  have h := congrArg (fun f : PowerSeries F => PowerSeries.coeff (2 * w) f) hfac
  change PowerSeries.coeff (2 * w) (q + q⁻¹ - 2) =
    PowerSeries.coeff (2 * w) (((q - 1) * (q - 1)) * q⁻¹) at h
  rw [coeff_first_mul _ _ _ (fun k hk => coeff_gap_mul _ _ hq hq hk), hi₀, mul_one,
    coeff_gap_mul_top _ _ w hq hq] at h
  have htwo : PowerSeries.coeff (2 * w) (2 : PowerSeries F) = 0 := by
    have hc : (2 : PowerSeries F) = 1 + 1 := one_add_one_eq_two.symm
    rw [hc, map_add, PowerSeries.coeff_one, ite_eq_right (by omega), zero_add]
  simp only [map_sub, map_add, PowerSeries.coeff_one, hw.ne', ite_false, sub_zero, htwo] at h
  simpa only [pow_two] using h

section Energy

variable {F ι : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- A positive sum of reciprocal second coefficients forces every early ratio coefficient
to vanish. Only coefficients strictly below the supplied span are used. -/
theorem reciprocal_early_eq_one (s : Finset ι) (q : ι → PowerSeries F) (S : ℕ)
    (h₀ : ∀ i ∈ s, PowerSeries.constantCoeff (q i) = 1)
    (hbal : ∀ e, 0 < e → e < S →
      ∑ i ∈ s, (PowerSeries.coeff e (q i) + PowerSeries.coeff e (q i)⁻¹) = 0) :
    ∀ d, 2 * d < S → ∀ i ∈ s, PowerSeries.coeff d (q i) = PowerSeries.coeff d 1 := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd i hi
    rcases Nat.eq_zero_or_pos d with rfl | hp
    · simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_one] using h₀ i hi
    · have hlow (j : ι) (hj : j ∈ s) (e : ℕ) (he : 0 < e) (hed : e < d) :
          PowerSeries.coeff e (q j) = 0 := by
        simpa only [PowerSeries.coeff_one, he.ne', ite_false] using ih e hed (by omega) j hj
      have hz := hbal (2 * d) (by omega) hd
      have hs (j : ι) (hj : j ∈ s) :
          PowerSeries.coeff (2 * d) (q j) + PowerSeries.coeff (2 * d) (q j)⁻¹ =
            PowerSeries.coeff d (q j) ^ 2 :=
        reciprocal_second_coeff (q j) hp (h₀ j hj) (hlow j hj)
      rw [sum_congr rfl hs] at hz
      have he := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg
        (PowerSeries.coeff d (q j)))).mp hz i hi
      simp only [PowerSeries.coeff_one, hp.ne', ite_false]
      by_contra hne
      exact (pow_ne_zero 2 hne) he

/-- The directed lag combination has positive square weights when each reverse
occurrence has multiplicity at most one and the number of source copies is at least three. -/
theorem directed_early_eq_one (s : Finset ι) (q : ι → PowerSeries F) (S b : ℕ)
    (n : ι → ℕ) (hb : 3 ≤ b) (hn : ∀ i ∈ s, n i ≤ 1)
    (h₀ : ∀ i ∈ s, PowerSeries.constantCoeff (q i) = 1)
    (hprod : ∏ i ∈ s, q i = 1)
    (hbal : ∀ e, 0 < e → e < S →
      (b : F) * (∑ i ∈ s, PowerSeries.coeff e (q i)) =
        ∑ i ∈ s, (n i : F) * (PowerSeries.coeff e (q i) + PowerSeries.coeff e (q i)⁻¹)) :
    ∀ d, 2 * d < S → ∀ i ∈ s, PowerSeries.coeff d (q i) = PowerSeries.coeff d 1 := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd i hi
    rcases Nat.eq_zero_or_pos d with rfl | hp
    · simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_one] using h₀ i hi
    · have hlow (j : ι) (hj : j ∈ s) (e : ℕ) (he : 0 < e) (hed : e < d) :
          PowerSeries.coeff e (q j) = 0 := by
        simpa only [PowerSeries.coeff_one, he.ne', ite_false] using ih e hed (by omega) j hj
      have henergy := SkewCornerDescent.directed_ratio_product_energy s q d hp h₀ hlow hprod
      have hs (j : ι) (hj : j ∈ s) :
          (n j : F) * (PowerSeries.coeff (2 * d) (q j) + PowerSeries.coeff (2 * d) (q j)⁻¹) =
            (n j : F) * PowerSeries.coeff d (q j) ^ 2 := by
        rw [reciprocal_second_coeff (q j) hp (h₀ j hj) (hlow j hj)]
      have he := hbal (2 * d) (by omega) hd
      rw [henergy, sum_congr rfl hs] at he
      have hz : ∑ j ∈ s, ((b : F) - 2 * (n j : F)) * PowerSeries.coeff d (q j) ^ 2 = 0 := by
        simp only [sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
        linear_combination 2 * he
      have hw (j : ι) (hj : j ∈ s) : 0 < (b : F) - 2 * (n j : F) := by
        have hn' : (n j : F) ≤ 1 := by exact_mod_cast hn j hj
        have hb' : (3 : F) ≤ b := by exact_mod_cast hb
        linarith
      have hh := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j hj => mul_nonneg (hw j hj).le (sq_nonneg (PowerSeries.coeff d (q j))))).mp hz i hi
      have hx : PowerSeries.coeff d (q i) ^ 2 = 0 :=
        (mul_eq_zero.mp hh).resolve_left (hw i hi).ne'
      simp only [PowerSeries.coeff_one, hp.ne', ite_false]
      by_contra hne
      exact (pow_ne_zero 2 hne) hx

end Energy

private theorem add_block_lt {a t r j : ℕ} (hr : r < a) (hj : j < t) :
    j + t * r < a * t := by
  calc
    j + t * r < t + t * r := Nat.add_lt_add_right hj _
    _ = (r + 1) * t := by ring
    _ ≤ a * t := Nat.mul_le_mul_right _ hr

private theorem sum_range_blocks {R : Type*} [AddCommMonoid R] (b t : ℕ) (f : ℕ → R) :
    ∑ i ∈ range (b * t), f i =
      ∑ r ∈ range b, ∑ j ∈ range t, f (j + t * r) := by
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  simp_rw [← Fin.sum_univ_eq_sum_range]
  let e : Fin b × Fin t ≃ Fin (b * t) := finProdFinEquiv
  calc
    (∑ i : Fin (b * t), f i) = ∑ p : Fin b × Fin t, f (e p).val :=
      (Equiv.sum_comp e (fun i => f i.val)).symm
    _ = _ := by rw [Fintype.sum_prod_type]; rfl

private theorem index_mod_block {a t : ℕ} (ha : 0 < a) (r j : ℕ) (hj : j < t) :
    (j + t * r) % (a * t) = j + t * (r % a) := by
  have h : j + t * r = (j + t * (r % a)) + (a * t) * (r / a) := by
    conv_lhs => rw [← Nat.mod_add_div r a]
    ring
  rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (add_block_lt (Nat.mod_lt r ha) hj)]

private noncomputable def phaseAtom (w : List ConnectedProfile) (d : ConnectedProfile)
    (t a r j : ℕ) : ConnectedProfile := w.getD (j + t * (r % a)) d

private theorem phaseAtom_positive (w : List ConnectedProfile) (d : ConnectedProfile) {a t : ℕ}
    (ha : 0 < a) (hw : w.length = a * t) (hpos : ∀ P ∈ w, PositiveBlock P)
    (r j : ℕ) (hj : j < t) : PositiveBlock (phaseAtom w d t a r j) := by
  have hi : j + t * (r % a) < w.length := by rw [hw]; exact add_block_lt (Nat.mod_lt r ha) hj
  apply hpos
  rw [phaseAtom, List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

private theorem phaseAtom_class (w : List ConnectedProfile) (d : ConnectedProfile)
    (u : List AtomClass) {a t : ℕ} (ha : 0 < a) (hu : u.length = t)
    (hw : w.map atomData = (List.replicate a u).flatten) (r j : ℕ) (hj : j < t) :
    atomData (phaseAtom w d t a r j) = u.getD j (atomData d) := by
  have hi : j + t * (r % a) < a * u.length := by
    rw [hu]; exact add_block_lt (Nat.mod_lt r ha) hj
  rw [phaseAtom, ← List.getD_map w d atomData, hw, getD_copies _ _ _ _ hi, hu,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

private theorem phaseAtom_period (w : List ConnectedProfile) (d : ConnectedProfile)
    (a t l r j : ℕ) : phaseAtom w d t a (r + a * l) j = phaseAtom w d t a r j := by
  simp only [phaseAtom, Nat.add_mul_mod_self_left]

private noncomputable def phaseLag (w : List ConnectedProfile) (d : ConnectedProfile)
    (u : List AtomClass) (P : ConnectedProfile) (a t k r : ℕ) : PowerSeries EndpointField :=
  ∑ j ∈ (range t).filter (fun j => u.getD j (atomData d) = atomData P),
    leftRatio (phaseAtom w d t a r j) (phaseAtom w d t a (r + k) j)

private theorem phaseLag_period (w : List ConnectedProfile) (d : ConnectedProfile)
    (u : List AtomClass) (P : ConnectedProfile) (a t k l r : ℕ) :
    phaseLag w d u P a t k (r + a * l) = phaseLag w d u P a t k r := by
  unfold phaseLag
  apply sum_congr rfl
  intro j _
  rw [phaseAtom_period, show r + a * l + k = r + k + a * l by omega, phaseAtom_period]

private theorem corr_copies_by_phase (w : List ConnectedProfile) (d : ConnectedProfile)
    (u : List AtomClass) (P : ConnectedProfile) {a c t k : ℕ}
    (ha : 0 < a) (hu : u.length = t)
    (hw : w.map atomData = (List.replicate a u).flatten) :
    classRatioCorrelation (List.replicate c w).flatten d P (k * t) =
      ∑ r ∈ range (c * a - k), phaseLag w d u P a t k r := by
  classical
  have hLen : w.length = a * t := by
    simpa only [List.length_map, length_copies, hu] using congrArg List.length hw
  unfold classRatioCorrelation
  rw [length_copies, hLen, ← Nat.mul_assoc, ← Nat.mul_sub_right_distrib, sum_range_blocks]
  apply sum_congr rfl
  intro r hr
  have hr' := mem_range.mp hr
  unfold phaseLag
  rw [sum_filter]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  have h₀ : j + t * r < c * w.length := by
    rw [hLen, ← Nat.mul_assoc]
    exact add_block_lt (by omega) hj'
  have h₁ : j + t * r + k * t < c * w.length := by
    rw [hLen, ← Nat.mul_assoc, show j + t * r + k * t = j + t * (r + k) by ring]
    exact add_block_lt (by omega) hj'
  rw [getD_copies w c _ _ h₀, getD_copies w c _ _ h₁, hLen,
    show j + t * r + k * t = j + t * (r + k) by ring,
    index_mod_block ha r j hj', index_mod_block ha (r + k) j hj']
  change (if atomData (phaseAtom w d t a r j) = atomData P then
    leftRatio (phaseAtom w d t a r j) (phaseAtom w d t a (r + k) j) else 0) = _
  rw [phaseAtom_class w d u ha hu hw r j hj']

private theorem sum_range_periodic {R : Type*} [AddCommMonoid R] (a c d : ℕ) (f : ℕ → R)
    (h : ∀ r l, f (r + a * l) = f r) :
    ∑ r ∈ range (c * a + d), f r =
      c • (∑ r ∈ range a, f r) + ∑ r ∈ range d, f r := by
  rw [Finset.sum_range_add, sum_range_blocks]
  simp_rw [h, show c * a = a * c by ac_rfl, add_comm (a * c), h, sum_const, card_range]

private theorem phaseLag_step_period (w : List ConnectedProfile) (d : ConnectedProfile)
    (u : List AtomClass) (P : ConnectedProfile) (a t k l r : ℕ) :
    phaseLag w d u P a t (k + a * l) r = phaseLag w d u P a t k r := by
  unfold phaseLag
  apply sum_congr rfl
  intro j _
  rw [← Nat.add_assoc, phaseAtom_period]

private theorem phaseLag_same_phase_coeff (w : List ConnectedProfile) (d : ConnectedProfile)
    (u : List AtomClass) (P : ConnectedProfile) {a t : ℕ}
    (ha : 0 < a) (hw : w.length = a * t) (hp : ∀ X ∈ w, PositiveBlock X)
    (k r e : ℕ) (he : 0 < e) :
    PowerSeries.coeff e (phaseLag w d u P a t (a * k) r) = 0 := by
  unfold phaseLag
  rw [map_sum]
  apply sum_eq_zero
  intro j hj
  have hj' := mem_range.mp (mem_filter.mp hj).1
  rw [phaseAtom_period, self_ratio _ (phaseAtom_positive _ _ ha hw hp _ _ hj')]
  simp [PowerSeries.coeff_one, he.ne']

private theorem map_copied_word {α β : Type*} (f : α → β) (w : List α) (a : ℕ) :
    (List.replicate a w).flatten.map f = (List.replicate a (w.map f)).flatten := by
  induction a with
  | zero => rfl
  | succ a ih => rw [List.replicate_succ, List.flatten_cons, List.map_append, ih,
      List.replicate_succ, List.flatten_cons]

private theorem copies_copies {α : Type*} (w : List α) (a b : ℕ) :
    (List.replicate b (List.replicate a w).flatten).flatten = (List.replicate (b * a) w).flatten := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, Nat.succ_mul, add_comm (b * a),
      List.replicate_add, List.flatten_append]

private theorem count_copies {α : Type*} [DecidableEq α] (w : List α) (a : ℕ) (c : α) :
    ((List.replicate a w).flatten : Multiset α).count c = a * (w : Multiset α).count c := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.replicate_succ, List.flatten_cons, ← Multiset.coe_add, Multiset.count_add, ih,
      Nat.succ_mul, add_comm]

open FusedAtomBridge (diagramProfile)

private theorem diagramProfile_schur {D : SkewGluing.Diagram} (h : SkewGluing.IsConnectedSkew D) :
    atomSchur (diagramProfile D) = SkewGluing.cellSchur D := by
  rw [SkewGluing.cellSchur_of_isConnectedSkew h]
  exact (SkewClassInflation.gluingProfile_schur (diagramProfile D).2).symm

open SkewGluing in
/-- Parent Schur equality in the parallel column case gives every phase-lag
coefficient identity on the actual inner atom words. -/
theorem column_phase_correlations {ω η : MarkedInner} {D C : Diagram} {a b g : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : a.Coprime b)
    (hω : ω.IsLegalEmpty) (hη : η.IsLegalEmpty)
    (hD : IsConnectedSkew D) (hC : IsConnectedSkew C)
    (hcD : IsColumnDiagram D) (hcC : IsColumnDiagram C) (hDb : span D = b) (hCa : span C = a)
    (hE : span ω.E = a * g) (hU : span η.E = b * g)
    (hSchur : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (X U : ConnectedProfile) (L N : List ConnectedProfile)
    (hX : ∀ Z ∈ X :: L, PositiveBlock Z) (hU' : ∀ Z ∈ U :: N, PositiveBlock Z)
    (hfold : atomFold X L = diagramProfile ω.E) (hfold' : atomFold U N = diagramProfile η.E) :
    ∃ t > 0, ∃ u v : List AtomClass,
      u.length = t ∧ v.length = t ∧ (u : Multiset AtomClass) = (v : Multiset AtomClass) ∧
      (X :: L).map atomData = (List.replicate a u).flatten ∧
      (U :: N).map atomData = (List.replicate b v).flatten ∧
      ∀ P, PositiveBlock P → atomData P ∈ u → ∀ k, 0 < k → k < a * b →
        ∀ e, e < spN P →
          PowerSeries.coeff e (∑ r ∈ range (a * b - k), phaseLag (X :: L) X u P a t k r) =
            PowerSeries.coeff e (∑ r ∈ range (a * b - k), phaseLag (U :: N) U v P b t k r) := by
  classical
  let w := X :: L
  let w' := U :: N
  obtain ⟨t, m, ht, hA, hB, -, hm, hPer, hPer'⟩ :=
    PrimitiveParallelClasses.parallel_class_order ha hb hc hω hη hD hC hcD hcC hDb hCa hE hU
      hSchur X U L N hX hU' hfold hfold'
  let u := (w.map atomData).take t
  let v := (w'.map atomData).take t
  have hM := periodic_classes_copies w X (by omega) ht hA hPer
  have hN := periodic_classes_copies w' U (by omega) ht hB hPer'
  change w.map atomData = (List.replicate a u).flatten at hM
  change w'.map atomData = (List.replicate b v).flatten at hN
  have hu : u.length = t := List.length_take_of_le (by
    rw [List.length_map, hA]; exact Nat.le_mul_of_pos_left t (by omega))
  have hv : v.length = t := List.length_take_of_le (by
    rw [List.length_map, hB]; exact Nat.le_mul_of_pos_left t (by omega))
  have hperm : (u : Multiset AtomClass) = (v : Multiset AtomClass) := by
    apply Multiset.ext'
    intro Z
    obtain ⟨hl, hr⟩ := hm Z
    unfold PrimitiveParallelClasses.classCount at hl hr
    rw [hM, count_copies] at hl
    rw [hN, count_copies] at hr
    exact ((mul_right_injective₀ (show a ≠ 0 by omega)) hl).trans
      (((mul_right_injective₀ (show b ≠ 0 by omega)) hr).symm)
  obtain ⟨A, As, hCopies, hPos, hAf⟩ := PrimitiveParallelClasses.column_atom_word hω hD hcD X L hX hfold
  obtain ⟨B, Bs, hCopies', hPos', hBf⟩ := PrimitiveParallelClasses.column_atom_word hη hC hcC U N hU' hfold'
  rw [hDb] at hCopies
  rw [hCa] at hCopies'
  have he : atomSchur (atomFold A As) = atomSchur (atomFold B Bs) := by
    rw [hAf, hBf, diagramProfile_schur (hω.1.isConnectedSkew_compose hD),
      diagramProfile_schur (hη.1.isConnectedSkew_compose hC), hSchur]
  have hCu : (A :: As).map atomData = (List.replicate (a * b) u).flatten := by
    rw [hCopies, map_copied_word, hM, copies_copies, Nat.mul_comm b a]
  have hCv : (B :: Bs).map atomData = (List.replicate (a * b) v).flatten := by
    rw [hCopies', map_copied_word, hN, copies_copies]
  have hHead : A = X := by
    have h := congrArg List.head? hCopies
    simpa [List.head?_flatten_replicate (show b ≠ 0 by omega)] using h
  have hHead' : B = U := by
    have h := congrArg List.head? hCopies'
    simpa [List.head?_flatten_replicate (show a ≠ 0 by omega)] using h
  refine ⟨t, ht, u, v, hu, hv, hperm, hM, hN, ?_⟩
  intro P hP hPm k hk hkn e he'
  have h := class_correlation_ratios A B As Bs u v hCu hCv hPos hPos' he hperm
    (by omega) hk hkn P hP hPm e he'
  rw [hu, hCopies, hCopies', hHead, hHead',
    corr_copies_by_phase w X u P (by omega) hu hM, corr_copies_by_phase w' U v P (by omega) hv hN,
    Nat.mul_comm b a] at h
  exact h

private theorem two_phase_lag_coefficients {F : Type*} [Field F] [CharZero F]
    {a c : ℕ} (ha : 2 ≤ a) (hodd : a = 2 * c + 1) (L R : ℕ → ℕ → F)
    (hLper : ∀ r l, L 1 (r + a * l) = L 1 r)
    (hRper : ∀ r l, R 1 (r + 2 * l) = R 1 r)
    (hLa : ∀ r, L a r = 0) (hLa1 : ∀ r, L (a + 1) r = L 1 r)
    (hRa : ∀ r, R a r = R 1 r) (hRa1 : ∀ r, R (a + 1) r = 0)
    (hRtop : R (2 * a - 1) 0 = R 1 0)
    (hCorr : ∀ k, 0 < k → k < 2 * a → (∑ r ∈ range (2 * a - k), L k r) =
      ∑ r ∈ range (2 * a - k), R k r) :
    L 1 (a - 1) + L (2 * a - 1) 0 = 0 ∧
      (L 1 (a - 1) = 0 → R 1 0 + R 1 1 = 0) := by
  have hT := hCorr (a + 1) (by omega) (by omega)
  rw [show 2 * a - (a + 1) = a - 1 by omega] at hT
  simp only [hLa1, hRa1, sum_const_zero] at hT
  have h1 := hCorr 1 (by omega) (by omega)
  have hs := sum_range_succ (f := L 1) (a - 1)
  rw [show a - 1 + 1 = a by omega, hT, zero_add] at hs
  have hleft : (∑ r ∈ range (2 * a - 1), L 1 r) = L 1 (a - 1) := by
    rw [show 2 * a - 1 = 1 * a + (a - 1) by omega,
      sum_range_periodic a 1 (a - 1) (L 1) hLper, one_nsmul, hT, add_zero, hs]
  have hright : (∑ r ∈ range (2 * a - 1), R 1 r) =
      (a : F) * R 1 0 + ((a - 1 : ℕ) : F) * R 1 1 := by
    rw [show 2 * a - 1 = (a - 1) * 2 + 1 by omega,
      sum_range_periodic 2 (a - 1) 1 (R 1) hRper]
    simp only [sum_range_succ, sum_range_zero, zero_add, nsmul_eq_mul]
    have ha' : (a : F) = ((a - 1 : ℕ) : F) + 1 := by
      exact_mod_cast (show a = (a - 1) + 1 by omega)
    rw [ha']
    ring
  rw [hleft, hright] at h1
  have hmid := hCorr a (by omega) (by omega)
  rw [show 2 * a - a = a by omega] at hmid
  simp only [hLa, sum_const_zero, hRa] at hmid
  have hmid' : (∑ r ∈ range a, R 1 r) = ((c : F) + 1) * R 1 0 + (c : F) * R 1 1 := by
    calc
      _ = ∑ r ∈ range (c * 2 + 1), R 1 r := by rw [hodd, Nat.mul_comm 2 c]
      _ = _ := by
        rw [sum_range_periodic 2 c 1 (R 1) hRper]
        simp only [sum_range_succ, sum_range_zero, zero_add, nsmul_eq_mul]
        ring
  rw [hmid'] at hmid
  have htop := hCorr (2 * a - 1) (by omega) (by omega)
  rw [show 2 * a - (2 * a - 1) = 1 by omega] at htop
  simp only [sum_range_one, hRtop] at htop
  have hc : (a : F) = 2 * (c : F) + 1 := by exact_mod_cast hodd
  have hc' : ((a - 1 : ℕ) : F) = 2 * (c : F) := by
    exact_mod_cast (show a - 1 = 2 * c by omega)
  rw [hc, hc'] at h1
  have hzero : L 1 (a - 1) + R 1 0 = 0 := by linear_combination h1 - 2 * hmid
  refine ⟨by rwa [htop], ?_⟩
  intro hz
  rw [hz, zero_add] at hzero
  rw [hzero, mul_zero, zero_add] at hmid
  have hc0 : (c : F) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
  rw [hzero, zero_add]
  exact (mul_eq_zero.mp hmid.symm).resolve_left hc0

private theorem class_span_eq {P Q : ConnectedProfile} (h : atomData P = atomData Q) :
    spN P = spN Q := by
  have he := congrArg (fun c : AtomClass => c.2.1) h
  change P.2.xi 0 = Q.2.xi 0 at he
  have hP := spN_cast P
  have hQ := spN_cast Q
  omega

private theorem class_phase_copies_of_fixed (w : List ConnectedProfile) (d : ConnectedProfile)
    {a t : ℕ} (ha : 0 < a) (ht : 0 < t) (hw : w.length = a * t)
    (h : ∀ r j, j < t → phaseAtom w d t a r j = phaseAtom w d t a 0 j) :
    w = (List.replicate a (w.take t)).flatten := by
  have htake : (w.take t).length = t :=
    List.length_take_of_le (hw.symm ▸ Nat.le_mul_of_pos_left t ha)
  apply List.ext_getElem
  · rw [length_copies, htake, hw]
  intro i hi hi'
  rw [← List.getD_eq_getElem _ d hi, ← List.getD_eq_getElem _ d hi',
    getD_copies _ _ _ _ (by rwa [htake, ← hw]), htake]
  have hj := Nat.mod_lt i ht
  have he : i % t < w.length := (Nat.mod_le _ _).trans_lt hi
  have ht' : i % t < (w.take t).length := by rwa [htake]
  rw [List.getD_eq_getElem _ d ht', List.getElem_take, ← List.getD_eq_getElem _ d he]
  have hr : i / t < a := (Nat.div_lt_iff_lt_mul ht).mpr (hi.trans_eq hw)
  have hh := h (i / t) (i % t) hj
  simpa only [phaseAtom, Nat.mod_eq_of_lt hr, Nat.zero_mod, Nat.mul_zero, add_zero,
    Nat.mod_add_div] using hh

private theorem choose_class_in_source {P : ConnectedProfile} {u v : List AtomClass}
    (hperm : (u : Multiset AtomClass) = (v : Multiset AtomClass)) (h : atomData P ∈ v) :
    atomData P ∈ u :=
  Multiset.mem_coe.mp (hperm.symm ▸ Multiset.mem_coe.mpr h)

private theorem two_phase_inner_repeats
    (w w' : List ConnectedProfile) (d d' : ConnectedProfile) (u v : List AtomClass)
    {a t : ℕ} (ha : 2 ≤ a) (hc : a.Coprime 2) (ht : 0 < t)
    (hu : u.length = t) (hv : v.length = t)
    (hperm : (u : Multiset AtomClass) = (v : Multiset AtomClass))
    (hw : w.map atomData = (List.replicate a u).flatten)
    (hw' : w'.map atomData = (List.replicate 2 v).flatten)
    (hp : ∀ X ∈ w, PositiveBlock X) (hp' : ∀ X ∈ w', PositiveBlock X)
    (hCorr : ∀ P, PositiveBlock P → atomData P ∈ u → ∀ k, 0 < k → k < a * 2 →
      ∀ e, e < spN P →
        PowerSeries.coeff e (∑ r ∈ range (a * 2 - k), phaseLag w d u P a t k r) =
          PowerSeries.coeff e (∑ r ∈ range (a * 2 - k), phaseLag w' d' v P 2 t k r)) :
    w' = (List.replicate 2 (w'.take t)).flatten := by
  classical
  let _ : LinearOrder EndpointField := PrimitiveParallelClasses.coeffOrder
  let _ : IsOrderedRing EndpointField := PrimitiveParallelClasses.coeffOrdered
  have hW : w.length = a * t := by
    simpa only [List.length_map, length_copies, hu] using congrArg List.length hw
  have hW' : w'.length = 2 * t := by
    simpa only [List.length_map, length_copies, hv] using congrArg List.length hw'
  have hA j r (hj : j < t) := phaseAtom_positive w d (by omega) hW hp r j hj
  have hB j r (hj : j < t) := phaseAtom_positive w' d' (by omega) hW' hp' r j hj
  have hAc j r (hj : j < t) := phaseAtom_class w d u (by omega) hu hw r j hj
  have hBc j r (hj : j < t) := phaseAtom_class w' d' v (by omega) hv hw' r j hj
  obtain ⟨c, hc'⟩ := Nat.coprime_two_right.mp hc
  have ha' : a = 2 * c + 1 := by omega
  apply class_phase_copies_of_fixed w' d' (by omega) ht hW'
  intro r j hj
  let P := phaseAtom w' d' t 2 0 j
  have hP := hB j 0 hj
  have hPclass : atomData P = v.getD j (atomData d') := hBc j 0 hj
  have hPm : atomData P ∈ u := by
    apply choose_class_in_source hperm
    rw [hPclass, List.getD_eq_getElem _ _ (by rwa [hv])]
    exact List.getElem_mem (by rwa [hv])
  let I := (range t).filter (fun j => u.getD j (atomData d) = atomData P)
  let J := (range t).filter (fun j => v.getD j (atomData d') = atomData P)
  have hI (i : ℕ) (hi : i ∈ I) := mem_range.mp (mem_filter.mp hi).1
  have hJ (i : ℕ) (hi : i ∈ J) := mem_range.mp (mem_filter.mp hi).1
  have hcI (i q : ℕ) (hi : i ∈ I) : atomData (phaseAtom w d t a q i) = atomData P :=
    (hAc i q (hI i hi)).trans (mem_filter.mp hi).2
  have hcJ (i q : ℕ) (hi : i ∈ J) : atomData (phaseAtom w' d' t 2 q i) = atomData P :=
    (hBc i q (hJ i hi)).trans (mem_filter.mp hi).2
  let V := fun i => leftRatio (phaseAtom w d t a (a - 1) i) (phaseAtom w d t a 0 i)
  let Q := fun i => leftRatio (phaseAtom w' d' t 2 0 i) (phaseAtom w' d' t 2 1 i)
  let L := fun e k r => PowerSeries.coeff e (phaseLag w d u P a t k r)
  let R := fun e k r => PowerSeries.coeff e (phaseLag w' d' v P 2 t k r)
  have hlin e (he : 0 < e) (he' : e < spN P) :
      L e 1 (a - 1) + L e (2 * a - 1) 0 = 0 ∧
        (L e 1 (a - 1) = 0 → R e 1 0 + R e 1 1 = 0) := by
    apply two_phase_lag_coefficients ha ha' (L e) (R e)
    · intro r l
      exact congrArg (fun f => PowerSeries.coeff e f) (phaseLag_period w d u P a t 1 l r)
    · intro r l
      exact congrArg (fun f => PowerSeries.coeff e f) (phaseLag_period w' d' v P 2 t 1 l r)
    · intro r
      simpa only [mul_one] using phaseLag_same_phase_coeff w d u P (by omega) hW hp 1 r e he
    · intro r
      dsimp only [L]
      rw [show a + 1 = 1 + a * 1 by omega, phaseLag_step_period]
    · intro r
      dsimp only [R]
      rw [show a = 1 + 2 * c by omega, phaseLag_step_period]
    · intro r
      have h := phaseLag_same_phase_coeff w' d' v P (by omega) hW' hp' (c + 1) r e he
      simpa only [show 2 * (c + 1) = a + 1 by omega] using h
    · dsimp only [R]
      rw [show 2 * a - 1 = 1 + 2 * (a - 1) by omega, phaseLag_step_period]
    · intro k hk hk'
      have hh := hCorr P hP hPm k hk (by omega) e he'
      simpa only [map_sum, Nat.mul_comm a 2, L, R] using hh
  have hV1 (e : ℕ) : L e 1 (a - 1) = ∑ i ∈ I, PowerSeries.coeff e (V i) := by
    dsimp only [L, phaseLag]
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    dsimp only [V]
    rw [show a - 1 + 1 = 0 + a * 1 by omega, phaseAtom_period]
  have hV2 (e : ℕ) : L e (2 * a - 1) 0 = ∑ i ∈ I, PowerSeries.coeff e (V i)⁻¹ := by
    dsimp only [L, phaseLag]
    rw [map_sum]
    apply sum_congr rfl
    intro i hi
    dsimp only [V]
    rw [ratio_inverse _ _ (hA i _ (hI i hi)) (hA i _ (hI i hi)),
      show 0 + (2 * a - 1) = (a - 1) + a * 1 by omega, phaseAtom_period]
  have hQ1 (e : ℕ) : R e 1 0 = ∑ i ∈ J, PowerSeries.coeff e (Q i) := by
    dsimp only [R, phaseLag, Q]
    rw [map_sum]
  have hQ2 (e : ℕ) : R e 1 1 = ∑ i ∈ J, PowerSeries.coeff e (Q i)⁻¹ := by
    dsimp only [R, phaseLag]
    rw [map_sum]
    apply sum_congr rfl
    intro i hi
    dsimp only [Q]
    rw [ratio_inverse _ _ (hB i _ (hJ i hi)) (hB i _ (hJ i hi)),
      show (1 : ℕ) + 1 = 0 + 2 * 1 by decide, phaseAtom_period]
  have hV := reciprocal_early_eq_one I V (spN P)
    (fun i hi => ratio_constant (hA i _ (hI i hi)) ((hcI i _ hi).trans (hcI i _ hi).symm))
    (fun e he he' => by rw [sum_add_distrib, ← hV1, ← hV2]; exact (hlin e he he').1)
  have hVeq (i : ℕ) (hi : i ∈ I) : phaseAtom w d t a (a - 1) i = phaseAtom w d t a 0 i := by
    apply eq_of_early_ratio (hA i _ (hI i hi)) (hA i _ (hI i hi))
      ((hcI i _ hi).trans (hcI i _ hi).symm)
    intro e he
    exact hV e (class_span_eq (hcI i _ hi) ▸ he) i hi
  have hLzero (e : ℕ) (he : 0 < e) : L e 1 (a - 1) = 0 := by
    rw [hV1]
    apply sum_eq_zero
    intro i hi
    unfold V
    rw [hVeq i hi, self_ratio _ (hA i _ (hI i hi))]
    simp [PowerSeries.coeff_one, he.ne']
  have hQ := reciprocal_early_eq_one J Q (spN P)
    (fun i hi => ratio_constant (hB i _ (hJ i hi)) ((hcJ i _ hi).trans (hcJ i _ hi).symm))
    (fun e he he' => by
      rw [sum_add_distrib, ← hQ1, ← hQ2]; exact (hlin e he he').2 (hLzero e he))
  have hjJ : j ∈ J := mem_filter.mpr ⟨mem_range.mpr hj, hPclass.symm⟩
  have hEq : phaseAtom w' d' t 2 0 j = phaseAtom w' d' t 2 1 j :=
    eq_of_early_ratio hP (hB j 1 hj) ((hcJ j _ hjJ).trans (hcJ j _ hjJ).symm)
      (fun e he => hQ e he j hjJ)
  have hmod := Nat.mod_lt r (by decide : 0 < 2)
  have hok : r % 2 = 0 ∨ r % 2 = 1 := by omega
  rcases hok with h | h
  · simp [phaseAtom, h]
  · simpa [phaseAtom, h] using hEq.symm

private theorem directed_phase_lag_coefficients {F : Type*} [Field F] [CharZero F]
    {a b : ℕ} (hb : 2 ≤ b) (hba : b < a) (L R : ℕ → ℕ → F)
    (hPer : ∀ r l, L b (r + a * l) = L b r)
    (hR₁ : ∀ r, R b r = 0) (hR₂ : ∀ r, R (a * b - b) r = 0)
    (hCorr : ∀ k, 0 < k → k < a * b → (∑ r ∈ range (a * b - k), L k r) =
      ∑ r ∈ range (a * b - k), R k r) :
    (b : F) * (∑ r ∈ range a, L b r) =
      ∑ r ∈ range b, (L b (r + (a - b)) + L (a * b - b) r) := by
  have hab : b < a * b := by
    have h := Nat.mul_le_mul_right b (show 2 ≤ a by omega)
    omega
  have h₁ := hCorr b (by omega) hab
  have h₂ := hCorr (a * b - b) (by omega) (by omega)
  simp only [hR₁, sum_const_zero] at h₁
  simp only [hR₂, sum_const_zero, show a * b - (a * b - b) = b by omega] at h₂
  have hsplit : a * b - b = (b - 1) * a + (a - b) := by
    rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm b a]
    have h : a ≤ a * b := Nat.le_mul_of_pos_right a (by omega)
    omega
  rw [hsplit, sum_range_periodic a (b - 1) (a - b) (L b) hPer, nsmul_eq_mul] at h₁
  have hs := sum_range_add (L b) (a - b) b
  rw [show a - b + b = a by omega] at hs
  have hcast : (b : F) = ((b - 1 : ℕ) : F) + 1 := by
    exact_mod_cast (show b = b - 1 + 1 by omega)
  rw [sum_add_distrib, h₂, add_zero, hcast]
  simpa only [add_comm (a - b)] using (show
    ((((b - 1 : ℕ) : F) + 1) * ∑ r ∈ range a, L b r) =
        ∑ r ∈ range b, L b ((a - b) + r) by linear_combination h₁ + hs)

private theorem phaseAtom_eq_of_coprime_step (w : List ConnectedProfile) (d : ConnectedProfile)
    {a b t j : ℕ} (ha : 0 < a) (hcop : a.Coprime b)
    (h : ∀ r < a, phaseAtom w d t a (r + b) j = phaseAtom w d t a r j)
    (r : ℕ) : phaseAtom w d t a r j = phaseAtom w d t a 0 j := by
  let _ : NeZero a := ⟨ha.ne'⟩
  let f : ZMod a → ConnectedProfile := fun x => phaseAtom w d t a x.val j
  have hv (n : ℕ) : f (n : ZMod a) = phaseAtom w d t a n j := by
    simp only [f, ZMod.val_natCast, phaseAtom, Nat.mod_mod]
  have hPer : Function.Periodic f (b : ZMod a) := by
    intro x
    simpa only [← hv, Nat.cast_add, ZMod.natCast_zmod_val] using h x.val (ZMod.val_lt x)
  have hGcd := SkewCornerDescent.CyclicWindows.zmod_periodic_gcd f hPer
  rw [hcop.symm.gcd_eq_one, Nat.cast_one] at hGcd
  have hConst (n : ℕ) : f (n : ZMod a) = f 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, hGcd, ih]
  have h0 : f 0 = phaseAtom w d t a 0 j := by simpa only [Nat.cast_zero] using hv 0
  exact (hv r).symm.trans ((hConst r).trans h0)

private theorem cyclic_atom_ratio_product (w : List ConnectedProfile) (d : ConnectedProfile)
    {a b t j : ℕ} (ha : 0 < a) (hw : w.length = a * t) (hpos : ∀ P ∈ w, PositiveBlock P)
    (hj : j < t) :
    (∏ r ∈ range a, leftRatio (phaseAtom w d t a r j) (phaseAtom w d t a (r + b) j)) = 1 := by
  classical
  let f := fun r => leftEndpoint (phaseAtom w d t a r j)
  have hf (r : ℕ) : PowerSeries.constantCoeff (f r) ≠ 0 :=
    left_endpoint_constant_ne_zero _ (phaseAtom_positive w d ha hw hpos r j hj)
  have hprod (n : ℕ) : (∏ r ∈ range n, f r) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro r _
    exact fun he => hf r (by simp [he])
  have hshift : (∏ r ∈ range a, f (r + b)) = ∏ r ∈ range a, f r := by
    have hA := prod_range_add f a b
    have hB := prod_range_add f b a
    have hper (r : ℕ) : f (a + r) = f r := by
      dsimp only [f]
      rw [show a + r = r + a * 1 by omega, phaseAtom_period]
    rw [show b + a = a + b by omega, hA] at hB
    simp_rw [hper] at hB
    rw [mul_comm (∏ r ∈ range a, f r)] at hB
    simpa only [add_comm b] using (mul_left_cancel₀ (hprod b) hB).symm
  have h :
      (∏ r ∈ range a, leftRatio (phaseAtom w d t a r j) (phaseAtom w d t a (r + b) j)) *
        (∏ r ∈ range a, f (r + b)) = ∏ r ∈ range a, f r := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro r _
    change (f r * (f (r + b))⁻¹) * f (r + b) = f r
    rw [mul_assoc, PowerSeries.inv_mul_cancel _ (hf _), mul_one]
  rw [hshift] at h
  exact mul_right_cancel₀ (hprod a) (h.trans (one_mul _).symm)

private theorem directed_inner_repeats
    (w w' : List ConnectedProfile) (d d' : ConnectedProfile) (u v : List AtomClass)
    {a b t : ℕ} (hb : 3 ≤ b) (hba : b < a) (hc : a.Coprime b) (ht : 0 < t)
    (hu : u.length = t) (hv : v.length = t)
    (hw : w.map atomData = (List.replicate a u).flatten)
    (hw' : w'.map atomData = (List.replicate b v).flatten)
    (hp : ∀ X ∈ w, PositiveBlock X) (hp' : ∀ X ∈ w', PositiveBlock X)
    (hCorr : ∀ P, PositiveBlock P → atomData P ∈ u → ∀ k, 0 < k → k < a * b →
      ∀ e, e < spN P →
        PowerSeries.coeff e (∑ r ∈ range (a * b - k), phaseLag w d u P a t k r) =
          PowerSeries.coeff e (∑ r ∈ range (a * b - k), phaseLag w' d' v P b t k r)) :
    w = (List.replicate a (w.take t)).flatten := by
  classical
  let _ : LinearOrder EndpointField := PrimitiveParallelClasses.coeffOrder
  let _ : IsOrderedRing EndpointField := PrimitiveParallelClasses.coeffOrdered
  have hW : w.length = a * t := by
    simpa only [List.length_map, length_copies, hu] using congrArg List.length hw
  have hW' : w'.length = b * t := by
    simpa only [List.length_map, length_copies, hv] using congrArg List.length hw'
  have hA j r (hj : j < t) := phaseAtom_positive w d (by omega) hW hp r j hj
  have hAc j r (hj : j < t) := phaseAtom_class w d u (by omega) hu hw r j hj
  apply class_phase_copies_of_fixed w d (by omega) ht hW
  intro r j hj
  let P := phaseAtom w d t a 0 j
  have hP := hA j 0 hj
  have hPclass : atomData P = u.getD j (atomData d) := hAc j 0 hj
  have hPm : atomData P ∈ u := by
    rw [hPclass, List.getD_eq_getElem _ _ (by rwa [hu])]
    exact List.getElem_mem (by rwa [hu])
  let I := (range t).filter (fun i => u.getD i (atomData d) = atomData P)
  let S := (range a).product I
  let n : ℕ × ℕ → ℕ := fun p => if a - b ≤ p.1 then 1 else 0
  let q := fun p : ℕ × ℕ =>
    leftRatio (phaseAtom w d t a p.1 p.2) (phaseAtom w d t a (p.1 + b) p.2)
  let L := fun e k r => PowerSeries.coeff e (phaseLag w d u P a t k r)
  let R := fun e k r => PowerSeries.coeff e (phaseLag w' d' v P b t k r)
  have hI (i : ℕ) (hi : i ∈ I) := mem_range.mp (mem_filter.mp hi).1
  have hcI (i p : ℕ) (hi : i ∈ I) : atomData (phaseAtom w d t a p i) = atomData P :=
    (hAc i p (hI i hi)).trans (mem_filter.mp hi).2
  have hq0 (p : ℕ × ℕ) (hp : p ∈ S) : PowerSeries.constantCoeff (q p) = 1 := by
    have hi := (mem_product.mp hp).2
    exact ratio_constant (hA p.2 _ (hI p.2 hi)) ((hcI p.2 _ hi).trans (hcI p.2 _ hi).symm)
  have hprod : ∏ p ∈ S, q p = 1 := by
    unfold S
    rw [product_eq_sprod, prod_product_right]
    apply prod_eq_one
    intro i hi
    exact cyclic_atom_ratio_product w d (by omega) hW hp (hI i hi)
  have hMul : a * b - b = b * (a - 1) := by rw [Nat.mul_sub, Nat.mul_one, Nat.mul_comm b a]
  have hSplit : a * b - b = (a - b) + a * (b - 1) := by
    rw [Nat.mul_sub, Nat.mul_one]
    have hh : a ≤ a * b := Nat.le_mul_of_pos_right a (by omega)
    omega
  have hLin e (he : 0 < e) (he' : e < spN P) :
      (b : EndpointField) * (∑ p ∈ range a, L e b p) =
        ∑ p ∈ range b, (L e b (p + (a - b)) + L e (a * b - b) p) := by
    apply directed_phase_lag_coefficients (by omega) hba (L e) (R e)
    · intro r l
      exact congrArg (fun f => PowerSeries.coeff e f) (phaseLag_period w d u P a t b l r)
    · intro r
      simpa only [mul_one] using phaseLag_same_phase_coeff w' d' v P (by omega) hW' hp' 1 r e he
    · intro r
      simpa only [← hMul] using
        phaseLag_same_phase_coeff w' d' v P (by omega) hW' hp' (a - 1) r e he
    · intro k hk hk'
      simpa only [map_sum, L, R] using hCorr P hP hPm k hk hk' e he'
  have hShort (e p : ℕ) : L e b p = ∑ i ∈ I, PowerSeries.coeff e (q (p, i)) := by
    dsimp only [L, phaseLag, q]
    rw [map_sum]
  have hLong (e p : ℕ) :
      L e (a * b - b) p = ∑ i ∈ I, PowerSeries.coeff e (q (p + (a - b), i))⁻¹ := by
    dsimp only [L, phaseLag]
    rw [map_sum]
    apply sum_congr rfl
    intro i hi
    dsimp only [q]
    rw [ratio_inverse _ _ (hA i _ (hI i hi)) (hA i _ (hI i hi)),
      show p + (a - b) + b = p + a * 1 by omega, phaseAtom_period,
      hSplit, ← Nat.add_assoc, phaseAtom_period]
  have hbal e (he : 0 < e) (he' : e < spN P) :
      (b : EndpointField) * (∑ p ∈ S, PowerSeries.coeff e (q p)) =
        ∑ p ∈ S, (n p : EndpointField) *
          (PowerSeries.coeff e (q p) + PowerSeries.coeff e (q p)⁻¹) := by
    let f := fun p => ∑ i ∈ I, (n (p, i) : EndpointField) *
      (PowerSeries.coeff e (q (p, i)) + PowerSeries.coeff e (q (p, i))⁻¹)
    unfold S
    rw [product_eq_sprod, sum_product, sum_product]
    change (b : EndpointField) * (∑ p ∈ range a, ∑ i ∈ I, PowerSeries.coeff e (q (p, i))) =
      ∑ p ∈ range a, f p
    simp_rw [← hShort]
    rw [hLin e he he']
    have hs := sum_range_add f (a - b) b
    rw [show a - b + b = a by omega] at hs
    rw [hs]
    have h0 : ∑ p ∈ range (a - b), f p = 0 := by
      apply sum_eq_zero
      intro p hp
      have hh : ¬ a - b ≤ p := by have := mem_range.mp hp; omega
      simp only [f, n, ite_eq_right hh, Nat.cast_zero, zero_mul, sum_const_zero]
    rw [h0, zero_add]
    apply sum_congr rfl
    intro p _
    have hh : a - b ≤ (a - b) + p := Nat.le_add_right _ _
    simp only [f, n, hh, ite_true, Nat.cast_one, one_mul, sum_add_distrib]
    rw [add_comm (a - b) p, ← hShort, ← hLong]
  have hq := directed_early_eq_one S q (spN P) b n hb
    (fun p _ => by dsimp only [n]; split_ifs <;> decide) hq0 hprod hbal
  apply phaseAtom_eq_of_coprime_step w d (by omega) hc _ r
  intro p hp
  have hjI : j ∈ I := mem_filter.mpr ⟨mem_range.mpr hj, hPclass.symm⟩
  have hmem : (p, j) ∈ S := mem_product.mpr ⟨mem_range.mpr hp, hjI⟩
  symm
  apply eq_of_early_ratio (hA j _ hj) (hA j _ hj)
    ((hcI j _ hjI).trans (hcI j _ hjI).symm)
  intro e he
  exact hq e (class_span_eq (hcI j _ hjI) ▸ he) (p, j) hmem

private theorem atomFold_repeat (X : ConnectedProfile) (L : List ConnectedProfile) (k : ℕ) :
    atomFold X (L ++ (List.replicate k (X :: L)).flatten) =
      PrimitiveParallelClasses.atomPower (atomFold X L) k := by
  induction k with
  | zero => simp [PrimitiveParallelClasses.atomPower]
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, PrimitiveParallelClasses.atomPower, ← ih]
    exact (PrimitiveParallelClasses.atomJoin_atomFold X X L
      (L ++ (List.replicate k (X :: L)).flatten)).symm

section Geometry

open SkewClassInflation (profileCells profileCells_connected profileCells_translation_injective)
open SkewGluing

private def EmptyDivisorRoot (E : Diagram) : Prop :=
  ∃ A V : Diagram, ∃ x : ℤ × ℤ,
    IsConnectedSkew A ∧ IsConnectedSkew V ∧ 2 ≤ A.card ∧ 2 ≤ span V ∧
      E = translate x ((emptyMarkH A).compose V)

private theorem same_profile_translate {E U : Diagram} (hE : IsConnectedSkew E)
    (hU : IsConnectedSkew U) (h : diagramProfile E = diagramProfile U) :
    ∃ x : ℤ × ℤ, E = translate x U := by
  obtain ⟨x, hx⟩ := hE.exists_translate_cells
  obtain ⟨y, hy⟩ := hU.exists_translate_cells
  rw [← FusedAtomBridge.profileCells_diagramProfile, h] at hx
  rw [← FusedAtomBridge.profileCells_diagramProfile] at hy
  refine ⟨x - y, ?_⟩
  calc
    E = translate x (profileCells (diagramProfile U).2) := hx
    _ = translate (x - y) (translate y (profileCells (diagramProfile U).2)) := by
      rw [translate_translate, sub_add_cancel]
    _ = translate (x - y) U := congrArg (SkewGluing.translate (x - y)) hy.symm

private theorem diagramProfile_profileCells (A : ConnectedProfile) :
    diagramProfile (profileCells A.2) = A := by
  obtain ⟨x, hx⟩ := (profileCells_connected A.2).exists_translate_cells
  rw [← FusedAtomBridge.profileCells_diagramProfile] at hx
  have he : translate 0 (profileCells A.2) =
      translate x (profileCells (diagramProfile (profileCells A.2)).2) := by
    rw [translate_zero]
    exact hx
  exact (profileCells_translation_injective A.2
    (diagramProfile (profileCells A.2)).2 0 x he).symm

private theorem column_composite_of_singleton {A V : Diagram} (hA : A.card = 1)
    (hV : V.Nonempty) (hc : IsColumnDiagram V) : IsColumnDiagram ((emptyMarkH A).compose V) := by
  obtain ⟨x, hx⟩ := card_eq_one.mp hA
  obtain ⟨c, hc⟩ := hc
  have han : A.Nonempty := card_pos.mp (by omega)
  have hSW := sw_mem han
  have hNE := ne_mem han
  simp only [hx, mem_singleton] at hSW hNE
  have hEnds : ne A = sw A := by rw [hx]; exact hNE.trans hSW.symm
  have hv : vH A = (0, 1) := by rw [vH, hEnds, sub_self, zero_add]
  refine ⟨x.2 + c, fun z hz => ?_⟩
  rw [MarkedInner.compose_of_ordinary hV (by simp [emptyMarkH, AttachCase.IsMixed])] at hz
  obtain ⟨d, hd, hz⟩ := hz
  have h0 : ((emptyMarkH A).origin V d).2 = d.2 := by
    simp [MarkedInner.origin, emptyMarkH, hv, content, eCell]
  have hzA : z - (emptyMarkH A).origin V d ∈ A := mem_translate.mp hz
  have hsingle (q : ℤ × ℤ) (hq : q ∈ A) : q = x := mem_singleton.mp (hx ▸ hq)
  have hm := hsingle _ hzA
  have he := congrArg Prod.snd hm
  change z.2 - ((emptyMarkH A).origin V d).2 = x.2 at he
  rw [h0, hc d hd] at he
  omega

private theorem has_empty_divisor_of_repeat {E : Diagram} (hE : IsConnectedSkew E)
    (hnl : ¬ IsColumnDiagram E)
    (X : ConnectedProfile) (L : List ConnectedProfile) {a t : ℕ}
    (ha : 2 ≤ a) (ht : 0 < t) (hF : atomFold X L = diagramProfile E)
    (hrep : X :: L = (List.replicate a ((X :: L).take t)).flatten) :
    EmptyDivisorRoot E := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
  let A := atomFold X (L.take j)
  let E₀ := profileCells A.2
  let V := SkewCornerDescent.verticalColumn (k + 1)
  have hA : IsConnectedSkew E₀ := profileCells_connected A.2
  have hV : IsConnectedSkew V := SkewCornerDescent.verticalColumn_isConnectedSkew (by omega)
  have hcV : IsColumnDiagram V :=
    ⟨0, fun _ hx => (SkewCornerDescent.mem_verticalColumn.mp hx).1⟩
  have heV : span V = k + 1 := (SkewRibbonPeriod.card_eq_span_of_line (Or.inr hcV)).symm.trans
    (SkewCornerDescent.verticalColumn_card _)
  have hMark : (emptyMarkH E₀).IsLegalEmpty := MarkedInner.emptyH_legalEmpty hA
  have hW := List.cons.inj (by
    simpa only [List.take_succ_cons, List.replicate_succ, List.flatten_cons, List.cons_append]
      using hrep : X :: L = X :: (L.take j ++ (List.replicate k (X :: L.take j)).flatten))
  have he : diagramProfile E = PrimitiveParallelClasses.atomPower A k := by
    rw [← hF, hW.2, atomFold_repeat]
  have hf : diagramProfile ((emptyMarkH E₀).compose V) = PrimitiveParallelClasses.atomPower A k := by
    rw [PrimitiveParallelClasses.diagramProfile_column_power hMark hV hcV, heV,
      Nat.add_sub_cancel]
    change PrimitiveParallelClasses.atomPower (diagramProfile (profileCells A.2)) k = _
    rw [diagramProfile_profileCells A]
  obtain ⟨z, hz⟩ := same_profile_translate hE (hMark.1.isConnectedSkew_compose hV) (he.trans hf.symm)
  have hcard : 2 ≤ E₀.card := by
    by_contra h
    have hpos := card_pos.mpr hA.2.1
    have hsingle : E₀.card = 1 := by omega
    exact hnl (hz ▸ SkewRibbonPeriod.isColumnDiagram_translate z
      (column_composite_of_singleton hsingle hV.2.1 hcV))
  exact ⟨E₀, V, z, hA, hV, hcard, by omega, hz⟩

private theorem source_minimal_no_empty_divisor {χ : Chart}
    (hχ : χ.IsSourceMinimal χ.parent) (hω : χ.ω.IsLegalEmpty) (hnl : ¬ LineInner χ.ω) :
    ¬ EmptyDivisorRoot χ.ω.E := by
  rintro ⟨A, V, z, hA, hV, hcard, hspan, hE⟩
  let η := emptyMarkH A
  have hη : η.IsLegalEmpty := MarkedInner.emptyH_legalEmpty hA
  have hVcard : 2 ≤ V.card := hspan.trans Finset.card_image_le
  have hposit := hη.period_pos
  have hEspan : span χ.ω.E = span V * η.period.toNat := by
    rw [hE, span_translate, SkewRibbonPeriod.span_compose_empty hη hV]
  have hper : χ.period = η.period * (span V : ℤ) := by
    change χ.ω.period = _
    rw [← hω.span_eq, hEspan, Nat.cast_mul, hη.1.period_toNat_cast, mul_comm]
  obtain ⟨δ, hδ, hChart, hδp⟩ := hχ.1.lift_inner_root hη.1 hcard hV hVcard hE
    ⟨(span V : ℤ), hper⟩
  have hd := hχ.period_dvd hnl hδ hChart
  have hle := Int.le_of_dvd (hδp.symm ▸ hposit) hd
  have hηlt : η.period < χ.period := by
    rw [hper]
    have hV' : (1 : ℤ) < span V := by exact_mod_cast (show 1 < span V by omega)
    simpa only [mul_one] using mul_lt_mul_of_pos_left hV' hposit
  omega

private theorem empty_divisor_antitranspose {E : Diagram} (h : EmptyDivisorRoot E) :
    EmptyDivisorRoot (antitranspose E) := by
  obtain ⟨A, V, z, hA, hV, hCard, hSpan, hE⟩ := h
  refine ⟨antitranspose A, antitranspose V, atVec z, isConnectedSkew_antitranspose hA,
    isConnectedSkew_antitranspose hV, ?_, ?_, ?_⟩
  · rwa [card_antitranspose]
  · rwa [span_antitranspose]
  · rw [hE, antitranspose_translate, PrimitiveLineOuter.actual_empty_anti
      (MarkedInner.emptyH_legalEmpty hA) hV]
    rfl

private theorem parallel_columns_have_divisor {ω η : MarkedInner} {D C : Diagram} {a b g : ℕ}
    (hω : ω.IsLegalEmpty) (hη : η.IsLegalEmpty)
    (hD : IsConnectedSkew D) (hC : IsConnectedSkew C)
    (hcD : IsColumnDiagram D) (hcC : IsColumnDiagram C)
    (hEcol : ¬ IsColumnDiagram ω.E) (hUcol : ¬ IsColumnDiagram η.E)
    (hb : 2 ≤ b) (hab : b < a) (hcop : a.Coprime b)
    (hDb : span D = b) (hCa : span C = a)
    (hE : span ω.E = a * g) (hU : span η.E = b * g)
    (he : cellSchur (ω.compose D) = cellSchur (η.compose C)) :
    EmptyDivisorRoot ω.E ∨ EmptyDivisorRoot η.E := by
  have ha : 2 ≤ a := by omega
  obtain ⟨X, L, hX, hfold⟩ := exists_atom_word (diagramProfile ω.E)
  obtain ⟨Y, M, hY, hfold'⟩ := exists_atom_word (diagramProfile η.E)
  obtain ⟨t, ht, u, v, hu, hv, hperm, hw, hw', hCorr⟩ :=
    column_phase_correlations ha hb hcop hω hη hD hC hcD hcC hDb hCa hE hU he
      X Y L M hX hY hfold hfold'
  by_cases hb₂ : b = 2
  · subst hb₂
    exact Or.inr (has_empty_divisor_of_repeat hη.1.1.1 hUcol Y M (by omega) ht hfold'
      (two_phase_inner_repeats (X :: L) (Y :: M) X Y u v ha hcop ht hu hv hperm hw hw' hX hY hCorr))
  · exact Or.inl (has_empty_divisor_of_repeat hω.1.1.1 hEcol X L ha ht hfold
      (directed_inner_repeats (X :: L) (Y :: M) X Y u v (by omega) hab hcop ht hu hv hw hw' hX hY hCorr))

/-- `thm:parallel-lcm`. Schur-equal empty compositions over parallel line outers, with
coprime primitive multiplicities, cannot both be source-minimal with nonline inners.
The two-copy case recovers only the candidate's literal motif. The row case transports
the proper empty divisor root back through the empty gauge before using source-minimality. -/
theorem parallel_lcm {χ ψ : Chart} {a b g : ℕ}
    (hχ : χ.IsSourceMinimal χ.parent) (hψ : ψ.IsSourceMinimal ψ.parent)
    (hω : χ.ω.IsLegalEmpty) (hη : ψ.ω.IsLegalEmpty)
    (hnl : ¬ LineInner χ.ω) (hnl' : ¬ LineInner ψ.ω)
    (hline : (IsColumnDiagram χ.D ∧ IsColumnDiagram ψ.D) ∨
      (IsRowDiagram χ.D ∧ IsRowDiagram ψ.D))
    (hb : 2 ≤ b) (hab : b < a) (hcop : a.Coprime b)
    (hDb : span χ.D = b) (hCa : span ψ.D = a)
    (hE : span χ.ω.E = a * g) (hU : span ψ.ω.E = b * g)
    (he : cellSchur χ.parent = cellSchur ψ.parent) : False := by
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hC : IsConnectedSkew ψ.D := hψ.1.1
  change cellSchur (χ.ω.compose χ.D) = cellSchur (ψ.ω.compose ψ.D) at he
  suffices h : EmptyDivisorRoot χ.ω.E ∨ EmptyDivisorRoot ψ.ω.E from
    h.elim (source_minimal_no_empty_divisor hχ hω hnl) (source_minimal_no_empty_divisor hψ hη hnl')
  rcases hline with ⟨hcD, hcC⟩ | ⟨hrD, hrC⟩
  · exact parallel_columns_have_divisor hω hη hD hC hcD hcC
      (fun h => hnl (Or.inr h)) (fun h => hnl' (Or.inr h)) hb hab hcop hDb hCa hE hU he
  · let D := antitranspose χ.D
    let C := antitranspose ψ.D
    let ω := emptyMarkH (antitranspose χ.ω.E)
    let η := emptyMarkH (antitranspose ψ.ω.E)
    have hD' : IsConnectedSkew D := isConnectedSkew_antitranspose hD
    have hC' : IsConnectedSkew C := isConnectedSkew_antitranspose hC
    have hcD : IsColumnDiagram D := (PrimitiveLineOuter.row_iff_anti_column χ.D).mp hrD
    have hcC : IsColumnDiagram C := (PrimitiveLineOuter.row_iff_anti_column ψ.D).mp hrC
    have hω' : ω.IsLegalEmpty := MarkedInner.emptyH_legalEmpty (isConnectedSkew_antitranspose hω.1.1.1)
    have hη' : η.IsLegalEmpty := MarkedInner.emptyH_legalEmpty (isConnectedSkew_antitranspose hη.1.1.1)
    have hωnl : ¬ IsColumnDiagram ω.E := fun h =>
      hnl (Or.inl ((PrimitiveLineOuter.row_iff_anti_column χ.ω.E).mpr h))
    have hηnl : ¬ IsColumnDiagram η.E := fun h =>
      hnl' (Or.inl ((PrimitiveLineOuter.row_iff_anti_column ψ.ω.E).mpr h))
    have he' : cellSchur (ω.compose D) = cellSchur (η.compose C) := by
      have h₁ : antitranspose (χ.ω.compose χ.D) = ω.compose D := PrimitiveLineOuter.actual_empty_anti hω hD
      have h₂ : antitranspose (ψ.ω.compose ψ.D) = η.compose C := PrimitiveLineOuter.actual_empty_anti hη hC
      rw [← h₁, ← h₂, cellSchur_antitranspose, cellSchur_antitranspose, he]
    have hdiv := parallel_columns_have_divisor hω' hη' hD' hC' hcD hcC hωnl hηnl hb hab hcop
      (span_antitranspose.trans hDb) (span_antitranspose.trans hCa)
      (span_antitranspose.trans hE) (span_antitranspose.trans hU) he'
    rcases hdiv with h | h
    · left
      have hh := empty_divisor_antitranspose h
      change EmptyDivisorRoot (antitranspose (antitranspose χ.ω.E)) at hh
      rwa [antitranspose_antitranspose] at hh
    · right
      have hh := empty_divisor_antitranspose h
      change EmptyDivisorRoot (antitranspose (antitranspose ψ.ω.E)) at hh
      rwa [antitranspose_antitranspose] at hh

/-- `thm:primitive-lcm` for actual source-minimal empty charts with ribbon outers.
The manuscript's `1 ≤ g` follows from the positive inner span and needs no binder. -/
theorem primitive_lcm {χ ψ : Chart} {a b g : ℕ}
    (hχ : χ.IsSourceMinimal χ.parent) (hψ : ψ.IsSourceMinimal ψ.parent)
    (hω : χ.ω.IsLegalEmpty) (hη : ψ.ω.IsLegalEmpty)
    (hnl : ¬ LineInner χ.ω) (hnl' : ¬ LineInner ψ.ω)
    (hD : GaugeExample.IsRibbon χ.D) (hC : GaugeExample.IsRibbon ψ.D)
    (hb : 2 ≤ b) (hab : b < a) (hcop : a.Coprime b)
    (hDb : χ.D.card = b) (hCa : ψ.D.card = a)
    (hE : span χ.ω.E = a * g) (hU : span ψ.ω.E = b * g)
    (he : cellSchur χ.parent = cellSchur ψ.parent) : False := by
  have hline := PrimitiveLineOuter.nonparallel_lcm hω hη hD hC hab hb hcop hDb hCa hE hU he
  exact parallel_lcm hχ hψ hω hη hnl hnl' hline hb hab hcop
    ((SkewRibbonPeriod.IsRibbon.card_eq_span hD).symm.trans hDb)
    ((SkewRibbonPeriod.IsRibbon.card_eq_span hC).symm.trans hCa) hE hU he

end Geometry

end SkewPeriodComparison.PrimitiveParallelFinish
