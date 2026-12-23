/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.GroupTheory.Perm.Fin
import CornerGluing.CompositionProductBookkeeping
import CornerGluing.ProfileDiscrete
import CornerGluing.ProfileStatistics
import SkewCornerDescent.Matrix.OriginalEndpointProfiles
import SkewCornerDescent.Matrix.OriginalHessenbergInventory
import SkewCornerDescent.Matrix.OriginalIntervalPivotMask
import SkewCornerDescent.Matrix.OriginalWindowResponseIntervals
import SkewCornerDescent.Matrix.TranslatedResponses

/-!
# Actual retained repeated-prime cap and link profiles

The proper indices of a response are the complete pruned original interval.
Sorting the removed coordinates in their physical order retains the two proper
selected strips, the whole regular records between them, and all genuine units.
The boundary row and column then give the actual connected numerator of
`a22repeat:actual-links`, not a coequal replacement.
-/

open scoped BigOperators Matrix

namespace SkewRestorationBash

open CornerGluing MvPolynomial SkewCornerDescent.Matrix
open SkewCornerDescent.Matrix.SelectedCoordinate

section LiteralInterval

variable {Y : Diagram} {hY : IsConnectedSkew Y} {n : ℕ}

private abbrev Remaining (P : Profile n) := OriginalRemainingIndices (hD := hY) P
private abbrev Selected (P : Profile n) := OriginalSelectedBlocks (hD := hY) P

private noncomputable def rowIndex (P : Profile n) (i : Remaining (hY := hY) P) : Fin n :=
  originalRemovedRow (hD := hY) P i.1 i.2

private noncomputable def colIndex (P : Profile n) (i : Remaining (hY := hY) P) : Fin n :=
  originalRemovedCol (hD := hY) P i.1 i.2

private theorem row_index_injective (P : Profile n) :
    Function.Injective (rowIndex (hY := hY) P) := by
  intro i j h
  have hh : originalRowSplitEquiv (hD := hY) P (.inr i) =
      originalRowSplitEquiv (hD := hY) P (.inr j) := by
    rw [originalRowSplitEquiv_removed, originalRowSplitEquiv_removed]
    exact congrArg Fin.succ h
  exact Sum.inr_injective ((originalRowSplitEquiv (hD := hY) P).injective hh)

private theorem col_index_lt_of_row_index_lt (P : Profile n)
    (i j : Remaining (hY := hY) P) (h : rowIndex P i < rowIndex P j) :
    colIndex P i < colIndex P j := by
  classical
  have hlabel : interiorBlock P i.1.val ≤ interiorBlock P j.1.val := by
    have hle := interiorBlock_mono P h.le
    change interiorBlock P (originalRemovedRow P i.1 i.2) ≤
      interiorBlock P (originalRemovedRow P j.1 j.2) at hle
    simpa only [originalRemovedRow_block] using hle
  by_cases he : i.1 = j.1
  · have hi := originalRemoved_row_col_rank_difference P i
    have hj := originalRemoved_row_col_rank_difference P j
    change (rowIndex P i).val = (colIndex P i).val + _ at hi
    change (rowIndex P j).val = (colIndex P j).val + _ at hj
    change (rowIndex P i).val < (rowIndex P j).val at h
    change (colIndex P i).val < (colIndex P j).val
    by_cases hs : originalBlockSelected (hD := hY) P i.1
    · have ht : originalBlockSelected (hD := hY) P j.1 := by rwa [← he]
      simp only [ite_eq_left hs, ite_eq_left ht] at hi hj
      omega
    · have ht : ¬ originalBlockSelected (hD := hY) P j.1 := by rwa [← he]
      simp only [ite_eq_right hs, ite_eq_right ht] at hi hj
      omega
  · have hs : interiorBlock P i.1.val < interiorBlock P j.1.val :=
      lt_of_le_of_ne hlabel (fun e => he (originalBlocks_label_injective P e))
    by_contra hn
    have hle := interiorBlock_mono P (le_of_not_gt hn)
    change interiorBlock P (originalRemovedCol P j.1 j.2) ≤
      interiorBlock P (originalRemovedCol P i.1 i.2) at hle
    rw [originalRemovedCol_block, originalRemovedCol_block] at hle
    exact (not_le_of_gt hs) hle

private theorem same_block_neighbor_weak (P : Profile n) {i j : Fin n}
    (hij : i < j) (hstep : j.val = i.val + 1)
    (hblock : interiorBlock P i = interiorBlock P j) :
    P.zeta i.castSucc ≤ P.xi j.succ := by
  classical
  by_contra hn
  have hp : previousIndex j = i := Fin.ext (by change j.val - 1 = i.val; omega)
  have hj : j ∈ interiorCuts P := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · omega
    · rw [hp]
      exact lt_of_not_ge hn
  exact (ne_of_lt (interiorBlock_lt_of_cut P hj hij le_rfl)) hblock

/-- Every actual paired removed position is weak: its physical column does
not exceed its physical row, including the selected proper strips and units. -/
theorem original_removed_weak (P : Profile n)
    (i : OriginalRemainingIndices (hD := hY) P) :
    originalResponseCols P i ≤ originalResponseRows P i := by
  classical
  have h := originalRemoved_row_col_rank_difference P i
  change (rowIndex P i).val = (colIndex P i).val + _ at h
  change P.zeta (colIndex P i).castSucc ≤ P.xi (rowIndex P i).succ
  by_cases hs : originalBlockSelected (hD := hY) P i.1
  · rw [ite_eq_left hs] at h
    have hri : colIndex P i < rowIndex P i := by
      change (colIndex P i).val < (rowIndex P i).val
      omega
    have he : interiorBlock P (colIndex P i) = interiorBlock P (rowIndex P i) := by
      change interiorBlock P (originalRemovedCol P i.1 i.2) =
        interiorBlock P (originalRemovedRow P i.1 i.2)
      rw [originalRemovedCol_block, originalRemovedRow_block]
    exact same_block_neighbor_weak P hri h he
  · rw [ite_eq_right hs, add_zero] at h
    rw [Fin.ext h]
    exact P.zeta_le_xi_succ _

private abbrev Interval (P : Profile n) (b d : Option (Selected (hY := hY) P)) :=
  OriginalResponseInterval (hD := hY) P b d

@[instance_reducible]
private noncomputable def intervalRowOrder (P : Profile n)
    (b d : Option (Selected (hY := hY) P)) : LinearOrder (Interval P b d) :=
  LinearOrder.lift' (fun j => rowIndex P j.1.1)
    (fun _ _ h => Subtype.ext (Subtype.ext (row_index_injective P h)))

private noncomputable def orderedInterval (P : Profile n) (b d : Option (Selected (hY := hY) P)) :
    Fin (Fintype.card (Interval P b d)) ≃ Interval P b d :=
  (@Fintype.orderIsoFinOfCardEq (Interval P b d) (intervalRowOrder P b d) _ _ rfl).toEquiv

private theorem ordered_interval_row_mono (P : Profile n)
    (b d : Option (Selected (hY := hY) P)) :
    StrictMono (fun i => rowIndex P (orderedInterval P b d i).1.1) := by
  let e := @Fintype.orderIsoFinOfCardEq (Interval P b d) (intervalRowOrder P b d) _ _ rfl
  intro i j hij
  have h := @OrderIso.strictMono _ _ inferInstance
    (intervalRowOrder P b d).toPreorder e i j hij
  exact h

private noncomputable def responseUpper (P : Profile n) (b : Option (Selected (hY := hY) P)) : ℤ :=
  P.xi (originalRowSplitEquiv (hD := hY) P (.inl b))

private noncomputable def responseLower (P : Profile n) (d : Option (Selected (hY := hY) P)) : ℤ :=
  P.zeta (originalColSplitEquiv (hD := hY) P (.inl d))

private noncomputable def responseCoreRow (P : Profile n)
    (b d : Option (Selected (hY := hY) P)) (i : Fin (Fintype.card (Interval P b d))) : ℤ :=
  originalResponseRows P (orderedInterval P b d i).1.1

private noncomputable def responseCoreCol (P : Profile n)
    (b d : Option (Selected (hY := hY) P)) (i : Fin (Fintype.card (Interval P b d))) : ℤ :=
  originalResponseCols P (orderedInterval P b d i).1.1

private theorem response_core_row_lt (P : Profile n)
    (b d : Option (Selected (hY := hY) P)) (i : Fin (Fintype.card (Interval P b d))) :
    responseCoreRow P b d i < responseUpper P b :=
  originalResponse_row_lt P b (orderedInterval P b d i).1.1 (orderedInterval P b d i).2

private theorem response_core_col_gt (P : Profile n)
    (b d : Option (Selected (hY := hY) P)) (i : Fin (Fintype.card (Interval P b d))) :
    responseLower P d < responseCoreCol P b d i :=
  originalResponse_col_gt P d (orderedInterval P b d i).1.1 (orderedInterval P b d i).1.2

private theorem response_core_row_anti (P : Profile n)
    (b d : Option (Selected (hY := hY) P)) : StrictAnti (responseCoreRow P b d) := by
  intro i j hij
  exact P.xi_strictAnti (by
    change (rowIndex P (orderedInterval P b d i).1.1).val + 1 <
      (rowIndex P (orderedInterval P b d j).1.1).val + 1
    exact Nat.add_lt_add_right (ordered_interval_row_mono P b d hij) 1)

private theorem response_core_col_anti (P : Profile n)
    (b d : Option (Selected (hY := hY) P)) : StrictAnti (responseCoreCol P b d) := by
  intro i j hij
  exact P.zeta_strictAnti (col_index_lt_of_row_index_lt P _ _
    (ordered_interval_row_mono P b d hij))

private theorem strictAnti_cons_int {k : ℕ} (x : ℤ) (f : Fin k → ℤ) (hf : StrictAnti f)
    (hx : ∀ i, f i < x) : StrictAnti (Fin.cons x f) := by
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j _ => ?_) j
    · intro h
      exact (lt_irrefl _ h).elim
    · simpa only [Fin.cons_succ, Fin.cons_zero] using hx j
  · refine Fin.cases ?_ (fun j h => ?_) j
    · intro h
      exact (Fin.not_lt_zero _ h).elim
    · simpa only [Fin.cons_succ] using hf (Fin.succ_lt_succ_iff.mp h)

private theorem strictAnti_snoc_int {k : ℕ} (f : Fin k → ℤ) (x : ℤ) (hf : StrictAnti f)
    (hx : ∀ i, x < f i) : StrictAnti (Fin.snoc f x) := by
  intro i j
  refine Fin.lastCases ?_ (fun i => ?_) i
  · intro h
    exact (not_lt_of_ge (Fin.le_last j) h).elim
  · refine Fin.lastCases ?_ (fun j h => ?_) j
    · intro _
      simpa only [Fin.snoc_last, Fin.snoc_castSucc] using hx i
    · simpa only [Fin.snoc_castSucc] using hf (Fin.castSucc_lt_castSucc_iff.mp h)

private noncomputable def responseBetaPair (P : Profile n)
    (b d : Option (Selected (hY := hY) P)) (hpos : responseLower P d < responseUpper P b) :
    Profile.BetaPair (Fintype.card (Interval P b d)) :=
  {
    xi := Fin.cons (responseUpper P b - responseLower P d)
      (fun i => responseCoreRow P b d i - responseLower P d)
    zeta := Fin.snoc (fun i => responseCoreCol P b d i - responseLower P d) 0
    xi_strictAnti := strictAnti_cons_int _ _ (fun _ _ h =>
      sub_lt_sub_right (response_core_row_anti P b d h) _) (fun i =>
      sub_lt_sub_right (response_core_row_lt P b d i) _)
    zeta_strictAnti := strictAnti_snoc_int _ _ (fun _ _ h =>
      sub_lt_sub_right (response_core_col_anti P b d h) _) (fun i =>
      sub_pos.mpr (response_core_col_gt P b d i))
    zeta_last := Fin.snoc_last _ _
    zeta_le_xi_succ := fun i => by
      rw [Fin.snoc_castSucc, Fin.cons_succ]
      exact sub_le_sub_right (original_removed_weak P (orderedInterval P b d i).1.1) _
    xi_last_pos := by
      let k := Fintype.card (Interval P b d)
      let f : Fin k → ℤ := fun i => responseCoreRow P b d i - responseLower P d
      have hpos' (i : Fin k) : 0 < f i :=
        sub_pos.mpr ((response_core_col_gt P b d i).trans_le
          (original_removed_weak P (orderedInterval P b d i).1.1))
      change 0 < @Fin.cons k (fun _ => ℤ) (responseUpper P b - responseLower P d) f (Fin.last k)
      let u := responseUpper P b - responseLower P d
      have h : ∀ i : Fin (k + 1), 0 < @Fin.cons k (fun _ => ℤ) u f i := by
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa only [Fin.cons_zero, u] using sub_pos.mpr hpos
        · simpa only [Fin.cons_succ] using hpos' j
      exact h (Fin.last k) }

/-- The literal cap/link profile, with the exact retained row and column endpoints.
Its `Fin` rank counts every intervening removed record, even a genuine unit. -/
noncomputable def originalResponseProfile (P : Profile n)
    (b d : Option (Selected (hY := hY) P)) (hpos : responseLower P d < responseUpper P b) :
    Profile (Fintype.card (Interval P b d)) :=
  Profile.ofBetaPair (responseBetaPair P b d hpos)

private theorem response_beta_lists (P : Profile n) (b d : Option (Selected (hY := hY) P))
    (hpos : responseLower P d < responseUpper P b) :
    let Q := originalResponseProfile P b d hpos
    Q.xi = Fin.cons (responseUpper P b - responseLower P d)
        (fun i => responseCoreRow P b d i - responseLower P d) ∧
      Q.zeta = Fin.snoc (fun i => responseCoreCol P b d i - responseLower P d) 0 := by
  let B := responseBetaPair P b d hpos
  have h := Profile.equivBetaPair.apply_symm_apply B
  change (Profile.ofBetaPair B).toBetaPair = B at h
  exact ⟨congrArg Profile.BetaPair.xi h, congrArg Profile.BetaPair.zeta h⟩

/-- Both literal proper flag ranges are translated from the complete original
pruned interval. No unit, regular component, or selected strip is discarded. -/
theorem original_response_profile_flag_ranges (P : Profile n)
    (b d : Option (Selected (hY := hY) P)) (hpos : responseLower P d < responseUpper P b) :
    let Q := originalResponseProfile P b d hpos
    Set.range (fun i : Fin (Fintype.card (Interval P b d)) => Q.xi i.succ + responseLower P d) =
      Set.range (fun j : Interval P b d => originalResponseRows P j.1.1) ∧
    Set.range (fun i : Fin (Fintype.card (Interval P b d)) => Q.zeta i.castSucc + responseLower P d) =
      Set.range (fun j : Interval P b d => originalResponseCols P j.1.1) := by
  intro Q
  let e := orderedInterval P b d
  have hβ := response_beta_lists P b d hpos
  change Q.xi = _ ∧ Q.zeta = _ at hβ
  have hr (i : Fin (Fintype.card (Interval P b d))) :
      Q.xi i.succ + responseLower P d = originalResponseRows P (e i).1.1 := by
    rw [hβ.1, Fin.cons_succ, sub_add_cancel]
    rfl
  have hc (i : Fin (Fintype.card (Interval P b d))) :
      Q.zeta i.castSucc + responseLower P d = originalResponseCols P (e i).1.1 := by
    rw [hβ.2, Fin.snoc_castSucc, sub_add_cancel]
    rfl
  constructor
  · ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e i, (hr i).symm⟩
    · rintro ⟨j, rfl⟩
      exact ⟨e.symm j, (hr (e.symm j)).trans
        (congrArg (fun k : Interval P b d => originalResponseRows P k.1.1) (e.apply_symm_apply j))⟩
  · ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e i, (hc i).symm⟩
    · rintro ⟨j, rfl⟩
      exact ⟨e.symm j, (hc (e.symm j)).trans
        (congrArg (fun k : Interval P b d => originalResponseCols P k.1.1) (e.apply_symm_apply j))⟩

/-- The numerator's greatest physical row minus its least column is the actual
retained response top, before any residue is taken. -/
theorem original_response_profile_top (P : Profile n)
    (b d : Option (Selected (hY := hY) P)) (hpos : responseLower P d < responseUpper P b) :
    ((originalResponseProfile P b d hpos).topVar : ℤ) =
      responseUpper P b - responseLower P d := by
  rw [Profile.topVar_coe, (response_beta_lists P b d hpos).1, Fin.cons_zero]

variable (c : SelectedCoordinate Y hY)

private noncomputable def intervalCore (P : Profile n)
    (b d : Option (Selected (hY := hY) P)) : Matrix (Interval P b d) (Interval P b d) Lambda :=
  fun i j => hh (originalResponseRows P i.1.1 - originalResponseCols P j.1.1)

private theorem interval_core_regular (P : Profile n)
    (b d : Option (Selected (hY := hY) P)) :
    c.residueMap (intervalCore P b d).det ≠ 0 := by
  classical
  let M := (originalRemovedMatrix (hD := hY) P).map c.residueMap
  let := c.originalRemovedResidueInverse P
  have hM : M.BlockTriangular (fun i => (interiorBlock P i.1.val : ℤ)) := by
    intro i j hij
    change (interiorBlock P j.1.val : ℤ) < (interiorBlock P i.1.val : ℤ) at hij
    have h : interiorBlock P j.1.val < interiorBlock P i.1.val := by exact_mod_cast hij
    exact ((originalRemovedMatrix_blockTriangular (hD := hY) P).map c.residueMap) h
  let e := orderedIntervalInverse M _ hM
    (originalResponseLowerCut P b) (originalResponseUpperCut P d)
  have hI : Invertible ((intervalCore P b d).map c.residueMap) := e
  let := hI
  have hu := Matrix.isUnit_det_of_invertible ((intervalCore P b d).map c.residueMap)
  apply isUnit_iff_ne_zero.mp
  rw [RingHom.map_det]
  exact hu

set_option maxHeartbeats 1200000 in
-- The two dependent finite matrices use definitionally equal cardinal indices.
private theorem interval_profile_core_det (P : Profile n)
    (b d : Option (Selected (hY := hY) P)) (hpos : responseLower P d < responseUpper P b) :
    let Q := originalResponseProfile P b d hpos
    (jtMatrix (Q.xi ∘ Fin.succ) (Q.zeta ∘ Fin.castSucc)).det = (intervalCore P b d).det := by
  intro Q
  classical
  have hβ := response_beta_lists P b d hpos
  change Q.xi = _ ∧ Q.zeta = _ at hβ
  have he : jtMatrix (Q.xi ∘ Fin.succ) (Q.zeta ∘ Fin.castSucc) =
      (intervalCore P b d).submatrix (orderedInterval P b d) (orderedInterval P b d) := by
    apply Matrix.ext
    intro i j
    change hh (Q.xi i.succ - Q.zeta j.castSucc) =
      hh (responseCoreRow P b d i - responseCoreCol P b d j)
    rw [hβ.1, hβ.2, Fin.cons_succ, Fin.snoc_castSucc, sub_sub_sub_cancel_right]
  rw [he, Matrix.det_submatrix_equiv_self]

/-- The complete proper cofactor of the actual numerator is regular at the
single selected prime. No assumption on its size or connectedness is added. -/
theorem original_response_profile_cofactor_regular (P : Profile n)
    (b d : Option (Selected (hY := hY) P)) (hpos : responseLower P d < responseUpper P b) :
    let Q := originalResponseProfile P b d hpos
    c.residueMap (pderiv Q.topVar Q.schur) ≠ 0 := by
  intro Q
  rw [Q.pderiv_schur_top, map_mul, map_pow, map_neg, map_one]
  apply mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  change c.residueMap (jtMatrix (Q.xi ∘ Fin.succ) (Q.zeta ∘ Fin.castSucc)).det ≠ 0
  rw [interval_profile_core_det P b d hpos]
  exact interval_core_regular c P b d


/-- The determinant of a block interval of a block-triangular matrix divides its determinant. -/
theorem det_ordered_interval_dvd {ν α : Type*} [Fintype ν] [DecidableEq ν] [LinearOrder α]
    {R : Type*} [CommRing R] (M : Matrix ν ν R) (b : ν → α) (hM : M.BlockTriangular b)
    (lo hi : α) :
    ((M.toBlock (fun i => b i < hi) (fun i => b i < hi)).toBlock
      (fun i => lo < b i.1) (fun i => lo < b i.1)).det ∣ M.det := by
  classical
  have h1 := M.twoBlockTriangular_det (fun i => b i < hi) (fun i hi' j hj => hM (by
    exact lt_of_lt_of_le hj (not_lt.mp hi')))
  have hB : (M.toBlock (fun i => b i < hi) (fun i => b i < hi)).BlockTriangular
      (fun i => b i.1) := hM.submatrix
  have h2 := (M.toBlock (fun i => b i < hi) (fun i => b i < hi)).twoBlockTriangular_det'
    (fun i => lo < b i.1) (fun i hi' j hj => hB (by
      exact lt_of_le_of_lt (not_lt.mp hj) hi'))
  exact (Dvd.intro _ h2.symm).trans (Dvd.intro _ h1.symm)

/-- With every edge component of span at most `N`, the proper cofactor of an actual cap or link
numerator has span at most `N`: it is a block interval of the removed matrix. -/
theorem original_response_profile_cofactor_span_le (P : Profile n)
    (b d : Option (Selected (hY := hY) P)) (hpos : responseLower P d < responseUpper P b) (N : ℕ)
    (hmax : ∀ C ∈ edgeComponents (diagramInterior P.cells), span C ≤ N) :
    let Q := originalResponseProfile P b d hpos
    polynomialSpan (pderiv Q.topVar Q.schur) ≤ N := by
  intro Q
  classical
  have hM := originalRemovedMatrix_det_span_le (hD := hY) P N
    (originalBlock_span_le_of_components P N hmax)
  have hne : (originalRemovedMatrix (hD := hY) P).det ≠ 0 := by
    intro hz
    exact not_dvd_originalRemovedMatrix (hD := hY) P (hz ▸ dvd_zero _)
  have hdvd := det_ordered_interval_dvd (originalRemovedMatrix (hD := hY) P)
    (fun j : OriginalRemainingIndices (hD := hY) P => (interiorBlock P j.1.val : ℤ))
    (by
      intro i j hij
      have hij' : (interiorBlock P j.1.val : ℤ) < (interiorBlock P i.1.val : ℤ) := hij
      have h : interiorBlock P j.1.val < interiorBlock P i.1.val := by exact_mod_cast hij'
      exact originalRemovedMatrix_blockTriangular (hD := hY) P h)
    (originalResponseLowerCut P b) (originalResponseUpperCut P d)
  have hcore : (intervalCore P b d).det ∣ (originalRemovedMatrix (hD := hY) P).det := hdvd
  have hsp := (polynomialSpan_le_of_dvd hne hcore).trans hM
  rw [Q.pderiv_schur_top]
  refine (polynomialSpan_mul_le _ _).trans (max_le ?_ ?_)
  · refine (polynomialSpan_pow_le _ _).trans ?_
    simp [polynomialSpan]
  · have e : (jtMatrix (Q.xi ∘ Fin.succ) (Q.zeta ∘ Fin.castSucc)).det =
        (intervalCore P b d).det := interval_profile_core_det P b d hpos
    change polynomialSpan (jtMatrix (Q.xi ∘ Fin.succ) (Q.zeta ∘ Fin.castSucc)).det ≤ N
    rw [e]
    exact hsp

private theorem intervalResponse_signed_det {k : ℕ} (Q : Profile k)
    [Invertible (intervalMatrix (Q.xi ∘ Fin.succ) (Q.zeta ∘ Fin.castSucc))] :
    originalMap Q.schur =
      (-1 : actualField) ^ k *
        (intervalMatrix (Q.xi ∘ Fin.succ) (Q.zeta ∘ Fin.castSucc)).det *
        intervalResponse (Q.xi 0) 0 (Q.xi ∘ Fin.succ) (Q.zeta ∘ Fin.castSucc) := by
  let P := intervalMatrix (Q.xi ∘ Fin.succ) (Q.zeta ∘ Fin.castSucc)
  let A : Matrix Unit Unit actualField := fun _ _ => originalMap (hh (Q.xi 0 - 0))
  let B := intervalIncoming (Q.xi 0) (Q.zeta ∘ Fin.castSucc)
  let C := intervalOutgoing 0 (Q.xi ∘ Fin.succ)
  let M := Matrix.fromBlocks A B C P
  let e : Fin (k + 1) ≃ Unit ⊕ Fin k :=
    (finSuccEquiv' 0).trans
      ((Equiv.optionEquivSumPUnit.{0, 0} _).trans (Equiv.sumComm _ _))
  have e0 : e 0 = Sum.inl () := by
    simp [e, finSuccEquiv'_at]
  have es (i : Fin k) : e i.succ = Sum.inr i := by
    have h : (finSuccEquiv' (0 : Fin (k + 1))) i.succ = some i := by
      rw [← Fin.succAbove_zero_apply, finSuccEquiv'_succAbove]
    simp [e, h]
  have hM : (jtMatrix Q.xi Q.zeta).map originalMap =
      (M.submatrix e e).submatrix id (finRotate (k + 1)) := by
    ext i j
    change originalMap (hh (Q.xi i - Q.zeta j)) = M (e i) (e (finRotate (k + 1) j))
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [finRotate_last, e0, Q.zeta_last]
      rfl
    · rw [show finRotate (k + 1) j.castSucc = j.succ from finRotate_of_lt j.isLt, e0, es]
      rfl
    · rw [finRotate_last, es, e0, Q.zeta_last]
      rfl
    · rw [show finRotate (k + 1) j.castSucc = j.succ from finRotate_of_lt j.isLt, es, es]
      rfl
  have hdet : M.det = P.det *
      intervalResponse (Q.xi 0) 0 (Q.xi ∘ Fin.succ) (Q.zeta ∘ Fin.castSucc) := by
    change (Matrix.fromBlocks A B C P).det = _
    rw [det_eq_removed_mul_response A B C P]
    have hdet' : (retainedResponse A B C P).det = retainedResponse A B C P () () :=
      Matrix.det_unique _
    rw [hdet']
    rfl
  rw [schur_eq_det_jtMatrix, RingHom.map_det]
  change ((jtMatrix Q.xi Q.zeta).map originalMap).det = _
  rw [hM, Matrix.det_permute', Matrix.det_submatrix_equiv_self, sign_finRotate,
    show k + 1 - 1 = k by omega, hdet]
  simp [P, mul_assoc]

set_option maxHeartbeats 800000 in
-- The response equality carries two distinct, explicitly tracked inverse instances.
private theorem interval_response_profile_identity (P : Profile n)
    (b d : Option (Selected (hY := hY) P)) (hpos : responseLower P d < responseUpper P b) :
    let Q := originalResponseProfile P b d hpos
    originalMap Q.schur =
      originalMap (pderiv Q.topVar Q.schur) * c.regularEmbedding (c.originalLocalResponse P b d) := by
  classical
  let Q := originalResponseProfile P b d hpos
  let e := orderedInterval P b d
  let I := Interval P b d
  let row (i : I) := originalResponseRows P i.1.1
  let col (i : I) := originalResponseCols P i.1.1
  let r := Q.xi ∘ Fin.succ
  let s := Q.zeta ∘ Fin.castSucc
  let shift := responseLower P d
  have hβ := response_beta_lists P b d hpos
  change Q.xi = _ ∧ Q.zeta = _ at hβ
  have hx : Q.xi 0 = responseUpper P b - shift := by rw [hβ.1, Fin.cons_zero]
  have hr (i : Fin (Fintype.card I)) : r i = row (e i) - shift := by
    change Q.xi i.succ = responseCoreRow P b d i - shift
    rw [hβ.1, Fin.cons_succ]
  have hc (i : Fin (Fintype.card I)) : s i = col (e i) - shift := by
    change Q.zeta i.castSucc = responseCoreCol P b d i - shift
    rw [hβ.2, Fin.snoc_castSucc]
  let oldInv : Invertible (intervalMatrix row col) := c.originalResponseIntervalInverse P b d
  have hM : (intervalMatrix row col).submatrix e e = intervalMatrix r s := by
    ext i j
    change originalMap (hh (row (e i) - col (e j))) = originalMap (hh (r i - s j))
    rw [hr, hc, sub_sub_sub_cancel_right]
  have hU := (Matrix.isUnit_submatrix_equiv e e).mpr
    (@isUnit_of_invertible _ _ (intervalMatrix row col) oldInv)
  rw [hM] at hU
  let newInv : Invertible (intervalMatrix r s) := hU.invertible
  have hpruned : c.regularEmbedding (c.originalLocalResponse P b d) =
      @intervalResponse I _ _ (responseUpper P b) shift row col oldInv :=
    c.originalLocalResponse_embedding_pruned P b d
  have hrow (i : I) : r (e.symm i) = row i + -shift := by
    rw [hr, Equiv.apply_symm_apply, sub_eq_add_neg]
  have hcol (i : I) : s (e.symm i) = col i + -shift := by
    rw [hc, Equiv.apply_symm_apply, sub_eq_add_neg]
  have hresponse := @intervalResponse_affine_reindex I (Fin (Fintype.card I))
    _ _ _ _ e.symm (responseUpper P b) shift (Q.xi 0) 0 (-shift) row col r s oldInv newInv
    (hx.trans (sub_eq_add_neg _ _)) (add_neg_cancel shift).symm hrow hcol
  have htop : originalMap (pderiv Q.topVar Q.schur) =
      (-1 : actualField) ^ Fintype.card I * (intervalMatrix r s).det := by
    rw [Q.pderiv_schur_top, map_mul, map_pow, map_neg, map_one]
    change (-1 : actualField) ^ Fintype.card I * originalMap (jtMatrix r s).det = _
    rw [RingHom.map_det]
    rfl
  change originalMap Q.schur =
    originalMap (pderiv Q.topVar Q.schur) * c.regularEmbedding (c.originalLocalResponse P b d)
  rw [htop, hpruned, ← hresponse]
  exact @intervalResponse_signed_det _ Q newInv

/-- The original response is the actual connected profile's whole divided by its
top derivative, before specialization. The quotient retains its full Schur term. -/
theorem original_response_profile_monic (P : Profile n)
    (b d : Option (Selected (hY := hY) P)) (hpos : responseLower P d < responseUpper P b) :
    let Q := originalResponseProfile P b d hpos
    c.regularEmbedding (c.originalLocalResponse P b d) =
      originalMap Q.schur / originalMap (pderiv Q.topVar Q.schur) := by
  intro Q
  have hne : originalMap (pderiv Q.topVar Q.schur) ≠ 0 := by
    intro h
    apply original_response_profile_cofactor_regular c P b d hpos
    rw [(originalMap_eq_zero _).mp h, map_zero]
  apply (eq_div_iff hne).mpr
  rw [mul_comm]
  exact (interval_response_profile_identity c P b d hpos).symm

/-- The same quotient uses the same actual selected residue on numerator and
cofactor. It requires no equality of the individual original wholes. -/
theorem original_response_profile_residue (P : Profile n)
    (b d : Option (Selected (hY := hY) P)) (hpos : responseLower P d < responseUpper P b) :
    let Q := originalResponseProfile P b d hpos
    c.regularResidue (c.originalLocalResponse P b d) =
      c.residueMap Q.schur / c.residueMap (pderiv Q.topVar Q.schur) := by
  intro Q
  have hlocal : algebraMap Lambda c.RegularRing Q.schur =
      algebraMap Lambda c.RegularRing (pderiv Q.topVar Q.schur) *
        c.originalLocalResponse P b d := by
    apply c.regularEmbedding_injective
    rw [map_mul, c.regularEmbedding_polynomial, c.regularEmbedding_polynomial]
    exact interval_response_profile_identity c P b d hpos
  have he := congrArg c.regularResidue hlocal
  rw [map_mul, c.regularResidue_polynomial, c.regularResidue_polynomial] at he
  apply (eq_div_iff (original_response_profile_cofactor_regular c P b d hpos)).mpr
  rw [mul_comm]
  exact he.symm

private theorem profile_area_sum (Q : Profile n) :
    Q.cells.card = (Q.topVar : ℕ) + ∑ i : Fin n, Q.g i := by
  rw [card_eq_span_add_interior Q.isSkew_cells, Q.span_cells_eq_topVar, Q.interior_card_eq_sum_g]

private theorem response_overlap_le_original (P : Profile n)
    (i : Remaining (hY := hY) P) :
    originalResponseRows P i - originalResponseCols P i ≤ (P.g (rowIndex P i) : ℤ) := by
  classical
  have he := originalRemoved_row_col_rank_difference P i
  change (rowIndex P i).val = (colIndex P i).val + _ at he
  change P.xi (rowIndex P i).succ - P.zeta (colIndex P i).castSucc ≤ (P.g (rowIndex P i) : ℤ)
  have hle : (colIndex P i).castSucc ≤ (rowIndex P i).castSucc := by
    change (colIndex P i).val ≤ (rowIndex P i).val
    omega
  have hz := P.zeta_strictAnti.antitone hle
  have hg := P.xi_succ_sub_zeta_castSucc (rowIndex P i)
  omega

/-- A response whose physical top is strictly below the unchanged parent has
strictly smaller occupied area: its complete proper overlaps inject into those
of the parent, and none is larger. -/
theorem original_response_profile_card_lt (P : Profile n)
    (b d : Option (Selected (hY := hY) P)) (hpos : responseLower P d < responseUpper P b)
    (hshort : responseUpper P b - responseLower P d < P.xi 0) :
    (originalResponseProfile P b d hpos).cells.card < P.cells.card := by
  classical
  let Q := originalResponseProfile P b d hpos
  let I := Interval P b d
  let e (i : Fin (Fintype.card I)) := rowIndex P (orderedInterval P b d i).1.1
  have he : Function.Injective e := (ordered_interval_row_mono P b d).injective
  have hβ := response_beta_lists P b d hpos
  change Q.xi = _ ∧ Q.zeta = _ at hβ
  have hg (i : Fin (Fintype.card I)) : Q.g i ≤ P.g (e i) := by
    have hq := Q.xi_succ_sub_zeta_castSucc i
    rw [hβ.1, hβ.2, Fin.cons_succ, Fin.snoc_castSucc, sub_sub_sub_cancel_right] at hq
    have hp := response_overlap_le_original P (orderedInterval P b d i).1.1
    have hle : (Q.g i : ℤ) ≤ (P.g (e i) : ℤ) := hq ▸ hp
    exact_mod_cast hle
  have hsum : (∑ i, Q.g i) ≤ ∑ i, P.g i := by
    calc
      _ ≤ ∑ i, P.g (e i) := Finset.sum_le_sum fun i _ => hg i
      _ = ∑ i ∈ (Finset.univ.image e), P.g i := (Finset.sum_image he.injOn).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => Nat.zero_le _)
  have ht : (Q.topVar : ℕ) < (P.topVar : ℕ) := by
    have hq := original_response_profile_top P b d hpos
    have hp := P.topVar_coe
    exact_mod_cast (show (Q.topVar : ℤ) < (P.topVar : ℤ) by
      change (Q.topVar : ℤ) = _ at hq
      omega)
  change Q.cells.card < P.cells.card
  rw [profile_area_sum Q, profile_area_sum P]
  omega

private abbrev ResponseIndex (P : Profile n) := Fin (originalSelectedCount (hD := hY) P + 1)

private noncomputable abbrev diagonalRow (P : Profile n) (i : ResponseIndex (hY := hY) P) :=
  originalHessenbergRows (hD := hY) P i

private noncomputable abbrev diagonalCol (P : Profile n) (i : ResponseIndex (hY := hY) P) :=
  originalHessenbergCols (hD := hY) P i

include c in
private theorem diagonal_positive (P : Profile n)
    (hpos : 0 < originalSelectedCount (hD := hY) P) (i : ResponseIndex (hY := hY) P) :
    responseLower P (diagonalCol P i) < responseUpper P (diagonalRow P i) := by
  have h := c.originalHessenbergDistance_gt_top P hpos i i le_rfl
  change (c.top : ℤ) < responseUpper P (diagonalRow P i) - responseLower P (diagonalCol P i) at h
  have ht := c.top.pos
  omega

private theorem diagonal_strict_top (P : Profile n)
    (hpos : 0 < originalSelectedCount (hD := hY) P) (i : ResponseIndex (hY := hY) P) :
    responseUpper P (diagonalRow P i) - responseLower P (diagonalCol P i) < P.xi 0 := by
  by_cases hi : i = 0
  · subst i
    let j : Fin (originalSelectedCount (hD := hY) P) := ⟨0, hpos⟩
    let d := originalSelectedEnumeration (hD := hY) P j
    have hj : (0 : ResponseIndex (hY := hY) P) = j.castSucc := rfl
    have hd : diagonalCol P 0 = some d := by
      change originalHessenbergCols P 0 = _
      rw [hj, originalHessenbergCols_castSucc]
    rw [hd]
    have hlow : 0 < responseLower P (some d) := by
      unfold responseLower
      rw [originalColSplitEquiv_selected]
      have hn : P.zeta (Fin.last n) < P.zeta (interiorBlockLast P d.val.val).castSucc :=
        P.zeta_strictAnti (Fin.castSucc_lt_last (interiorBlockLast P d.val.val))
      rwa [P.zeta_last] at hn
    have hu : responseUpper P (diagonalRow (hY := hY) P 0) = P.xi 0 := by
      change P.xi (originalRowSplitEquiv (hD := hY) P
        (.inl (originalHessenbergRows (hD := hY) P 0))) = _
      rw [originalHessenbergRows_zero, originalRowSplitEquiv_corner]
    omega
  · have hu : responseUpper P (diagonalRow P i) < P.xi 0 := by
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
      change P.xi (originalRowSplitEquiv (hD := hY) P
        (.inl (originalHessenbergRows (hD := hY) P j.succ))) < _
      rw [originalHessenbergRows_succ, originalRowSplitEquiv_selected]
      exact P.xi_strictAnti (Fin.succ_pos _)
    have hl : 0 ≤ responseLower P (diagonalCol P i) := P.zeta_nonneg _
    omega

/-- Every original diagonal response supplies its own actual smaller-area
connected numerator. The index is the literal order inside this single parent,
not an order on packet matches (`a22repeat:actual-links`). -/
noncomputable def repeatedResponseNumerator (P : Profile n)
    (hpos : 0 < originalSelectedCount (hD := hY) P) (i : ResponseIndex (hY := hY) P) :
    Profile (Fintype.card (Interval P (diagonalRow P i) (diagonalCol P i))) :=
  originalResponseProfile P _ _ (diagonal_positive c P hpos i)

/-- Exact physical top, proper regularity, and both the original-field and
residue quotients of the actual terminal cap or consecutive link. -/
theorem repeated_response_numerator (P : Profile n)
    (hpos : 0 < originalSelectedCount (hD := hY) P) (i : ResponseIndex (hY := hY) P) :
    let Q := repeatedResponseNumerator c P hpos i
    Q.cells.card < P.cells.card ∧
      (Q.topVar : ℤ) = originalHessenbergDistance (hD := hY) P i i ∧
      c.residueMap (pderiv Q.topVar Q.schur) ≠ 0 ∧
      c.regularEmbedding (c.originalHessenbergResponse P i i) =
        originalMap Q.schur / originalMap (pderiv Q.topVar Q.schur) ∧
      c.regularResidue (c.originalHessenbergResponse P i i) =
        c.residueMap Q.schur / c.residueMap (pderiv Q.topVar Q.schur) := by
  let h := diagonal_positive c P hpos i
  exact ⟨original_response_profile_card_lt P _ _ h (diagonal_strict_top P hpos i),
    original_response_profile_top P _ _ h,
    original_response_profile_cofactor_regular c P _ _ h,
    original_response_profile_monic c P _ _ h,
    original_response_profile_residue c P _ _ h⟩

/-- Under the maximal-prime condition, the proper cofactor of every actual cap and link numerator
has span at most the selected span. -/
theorem repeated_response_numerator_cofactor_span_le (P : Profile n)
    (hpos : 0 < originalSelectedCount (hD := hY) P)
    (hmax : ∀ C ∈ edgeComponents (diagramInterior P.cells), span C ≤ (c.top : ℕ))
    (i : ResponseIndex (hY := hY) P) :
    polynomialSpan (pderiv (repeatedResponseNumerator c P hpos i).topVar
      (repeatedResponseNumerator c P hpos i).schur) ≤ (c.top : ℕ) :=
  original_response_profile_cofactor_span_le P _ _ (diagonal_positive c P hpos i) _ hmax

private noncomputable def selectedLeast (P : Profile n)
    (i : Fin (originalSelectedCount (hD := hY) P)) : ℤ :=
  P.zeta (interiorBlockLast P (originalSelectedEnumeration (hD := hY) P i).val.val).castSucc

/-- The whole incidence formulas for all terminal responses and all consecutive
links. The companion packet reads top-down, so its first index is the physical
right terminal and its last index the physical left terminal. -/
theorem repeated_response_tops (P : Profile n)
    (hpos : 0 < originalSelectedCount (hD := hY) P) :
    let m := originalSelectedCount (hD := hY) P
    (originalHessenbergDistance (hD := hY) P 0 0 =
      P.xi 0 - selectedLeast P ⟨0, hpos⟩) ∧
    (originalHessenbergDistance (hD := hY) P (Fin.last m) (Fin.last m) =
      selectedLeast P ⟨m - 1, by dsimp only [m]; omega⟩ + (c.top : ℤ)) ∧
    (∀ i j : Fin m, i.val + 1 = j.val →
      originalHessenbergDistance (hD := hY) P i.succ i.succ =
        selectedLeast P i - selectedLeast P j + (c.top : ℤ)) := by
  dsimp only
  refine ⟨originalHessenbergDistance_first P hpos, ?_, ?_⟩
  · rw [originalHessenbergDistance_last P hpos, originalLastCapDistance, P.zeta_last, sub_zero]
    have he := c.originalSelected_endpoint_distance P
      (originalSelectedEnumeration (hD := hY) P ⟨originalSelectedCount (hD := hY) P - 1, by omega⟩)
    unfold selectedLeast
    omega
  · exact fun i j hij => c.originalHessenbergDistance_between P i j hij

/-- The proper records of a consecutive link are exactly the two actual selected
proper strips and every complete nonselected block between them. -/
theorem consecutive_link_interval_records (P : Profile n)
    (i j : Fin (originalSelectedCount (hD := hY) P)) (hij : i.val + 1 = j.val) :
    let a := originalSelectedEnumeration (hD := hY) P i
    let b := originalSelectedEnumeration (hD := hY) P j
    ∀ (u : OriginalBlocks P) (k : Fin (originalRemovedSize (hD := hY) P u)),
      (∃ s : Interval P (some a) (some b), s.1.1 = ⟨u, k⟩) ↔
        u = a.val ∨ u = b.val ∨
          (a.val < u ∧ u < b.val ∧ ¬ originalBlockSelected (hD := hY) P u) := by
  intro a b u k
  have hab : a.val < b.val := by
    exact (originalSelectedEnumeration (hD := hY) P).strictMono (by
      change i.val < j.val
      omega)
  constructor
  · rintro ⟨s, hs⟩
    have hcut : originalResponseLowerCut P (some a) < (interiorBlock P u.val : ℤ) ∧
        (interiorBlock P u.val : ℤ) < originalResponseUpperCut P (some b) := by
      have ht := congrArg (fun v : Remaining (hY := hY) P => (interiorBlock P v.1.val : ℤ)) hs
      exact ⟨by rw [← ht]; exact s.2, by rw [← ht]; exact s.1.2⟩
    have hu := (originalResponseInterval_block_bounds P a b u).mp hcut
    rcases original_consecutive_selected_block_cases P i j hij.symm u hu with ha | hb | hn
    · exact Or.inl ha
    · exact Or.inr (Or.inl hb)
    · have hne₁ : a.val ≠ u := by
        intro he
        exact hn (he ▸ a.property)
      have hne₂ : u ≠ b.val := by
        intro he
        exact hn (he.symm ▸ b.property)
      exact Or.inr (Or.inr ⟨lt_of_le_of_ne hu.1 hne₁, lt_of_le_of_ne hu.2 hne₂, hn⟩)
  · intro hu
    have hbounds : a.val ≤ u ∧ u ≤ b.val := by
      rcases hu with h | h | h
      · rw [h]; exact ⟨le_rfl, hab.le⟩
      · rw [h]; exact ⟨hab.le, le_rfl⟩
      · exact ⟨h.1.le, h.2.1.le⟩
    have hcut := (originalResponseInterval_block_bounds P a b u).mpr hbounds
    exact ⟨⟨⟨⟨u, k⟩, hcut.2⟩, hcut.1⟩, rfl⟩

/-- The terminal cut at the greatest physical row retains every proper record
up to and including the first selected strip in top-down order. -/
theorem right_terminal_interval_records (P : Profile n)
    (hpos : 0 < originalSelectedCount (hD := hY) P)
    (u : OriginalBlocks P) (k : Fin (originalRemovedSize (hD := hY) P u)) :
    let b := originalSelectedEnumeration (hD := hY) P ⟨0, hpos⟩
    (∃ s : Interval P none (some b), s.1.1 = ⟨u, k⟩) ↔ u ≤ b.val := by
  intro b
  have hupper : (interiorBlock P u.val : ℤ) < originalResponseUpperCut P (some b) ↔
      u ≤ b.val := by
    change (interiorBlock P u.val : ℤ) < (interiorBlock P b.val.val : ℤ) + 1 ↔ _
    rw [← (originalBlocks_label_strictMono P).le_iff_le (a := u) (b := b.val)]
    omega
  constructor
  · rintro ⟨s, hs⟩
    apply hupper.mp
    have he := congrArg (fun v : Remaining (hY := hY) P => (interiorBlock P v.1.val : ℤ)) hs
    rw [← he]
    exact s.1.2
  · intro hs
    have hlow : originalResponseLowerCut P (hD := hY) none < (interiorBlock P u.val : ℤ) := by
      change -1 < (interiorBlock P u.val : ℤ)
      omega
    exact ⟨⟨⟨⟨u, k⟩, hupper.mpr hs⟩, hlow⟩, rfl⟩

/-- The terminal cut at the least physical column retains every proper record
from and including the last selected strip in top-down order. -/
theorem left_terminal_interval_records (P : Profile n)
    (hpos : 0 < originalSelectedCount (hD := hY) P)
    (u : OriginalBlocks P) (k : Fin (originalRemovedSize (hD := hY) P u)) :
    let b := originalSelectedEnumeration (hD := hY) P
      ⟨originalSelectedCount (hD := hY) P - 1, by omega⟩
    (∃ s : Interval P (some b) none, s.1.1 = ⟨u, k⟩) ↔ b.val ≤ u := by
  intro b
  have hlower : originalResponseLowerCut P (some b) < (interiorBlock P u.val : ℤ) ↔
      b.val ≤ u := by
    change (interiorBlock P b.val.val : ℤ) - 1 < (interiorBlock P u.val : ℤ) ↔ _
    rw [← (originalBlocks_label_strictMono P).le_iff_le (a := b.val) (b := u)]
    omega
  constructor
  · rintro ⟨s, hs⟩
    apply hlower.mp
    have he := congrArg (fun v : Remaining (hY := hY) P => (interiorBlock P v.1.val : ℤ)) hs
    rw [← he]
    exact s.2
  · intro hs
    have hup : (interiorBlock P u.val : ℤ) < originalResponseUpperCut P (hD := hY) none := by
      change (interiorBlock P u.val : ℤ) < n + 1
      have := interiorBlock_le_size P u.val
      omega
    exact ⟨⟨⟨⟨u, k⟩, hup⟩, hlower.mpr hs⟩, rfl⟩

/-- For any pair in the original unordered maximal-packet match, the two actual
strict-area numerators have the same protected top and the same normalized
residue. An equality of their unspecialized wholes is not asserted. -/
theorem matched_repeated_numerator_residue {m : ℕ} (P : Profile n) (Q : Profile m)
    (hP : 0 < originalSelectedCount (hD := hY) P)
    (hQ : 0 < originalSelectedCount (hD := hY) Q)
    (i : ResponseIndex (hY := hY) P) (j : ResponseIndex (hY := hY) Q)
    (hmatch : (originalHessenbergDistance (hD := hY) P i i,
        c.regularResidue (c.originalHessenbergResponse P i i)) =
      (originalHessenbergDistance (hD := hY) Q j j,
        c.regularResidue (c.originalHessenbergResponse Q j j))) :
    let Z := repeatedResponseNumerator c P hP i
    let W := repeatedResponseNumerator c Q hQ j
    Z.topVar = W.topVar ∧
      c.residueMap Z.schur / c.residueMap (pderiv Z.topVar Z.schur) =
        c.residueMap W.schur / c.residueMap (pderiv W.topVar W.schur) := by
  let Z := repeatedResponseNumerator c P hP i
  let W := repeatedResponseNumerator c Q hQ j
  have hZ := repeated_response_numerator c P hP i
  have hW := repeated_response_numerator c Q hQ j
  have htop : (Z.topVar : ℤ) = (W.topVar : ℤ) :=
    hZ.2.1.trans ((congrArg Prod.fst hmatch).trans hW.2.1.symm)
  have ht : Z.topVar = W.topVar := by
    apply PNat.coe_injective
    exact_mod_cast htop
  exact ⟨ht, hZ.2.2.2.2.symm.trans ((congrArg Prod.snd hmatch).trans hW.2.2.2.2)⟩

end LiteralInterval

end SkewRestorationBash
