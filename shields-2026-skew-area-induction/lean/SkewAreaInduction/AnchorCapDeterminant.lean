/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewAreaInduction.HalfBand
import SkewAreaInduction.AnchorCondensation
import SkewCornerDescent.Matrix.TranslatedResponses
import SkewCornerDescent.Matrix.OriginalEndpointProfiles
import SkewCornerDescent.Matrix.OriginalSelectedCoreCoordinates
import SkewCoframeRigidity.Splice
import SkewAreaInduction.SingleAnchorRestorationCaps
import SkewAreaInduction.ModularCaps
import SkewRibbonPeriod.CellCut.BoardMatrix

/-!
# Signed normalization of a physical retained cap

A complete affine reindexing of an original retained interval identifies its original local
response with a connected native cap's whole divided by the signed proper corner.
-/

namespace SkewAreaInduction

open CornerGluing SkewCofactorIndependence SkewCoframeRigidity.Coframe
open SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate
open scoped BigOperators

private theorem physical_cap_interval_matrix {s : ℕ} (B : BetaDiagram (s + 1)) :
    intervalMatrix (fun i : Fin s => B.row i.succ) (fun i => B.col i.castSucc) =
      properMatrixOf physicalCoframeLetters B := by
  ext i j : 1
  exact (letterOf_physical (B.row i.succ - B.col j.castSucc)).symm

private theorem physical_cap_interval_eq_topQuotient {s : ℕ} (B : BetaDiagram (s + 1))
    [Invertible (intervalMatrix (fun i : Fin s => B.row i.succ) (fun j => B.col j.castSucc))] :
    intervalResponse (B.row 0) (B.col (Fin.last s))
      (fun i : Fin s => B.row i.succ) (fun j => B.col j.castSucc) =
        topQuotientOf physicalCoframeLetters B := by
  unfold topQuotientOf
  rw [coframeOf_eq_uniPoly, seriesOf, coeff_span, intervalResponse_eq_sub_inverseContraction]
  simp only [letterOf_physical, ← physical_cap_interval_matrix, coframeVecOf,
    Pi.neg_apply, Matrix.mulVec, dotProduct, topVecOf, sub_eq_add_neg]
  congr 1
  unfold inverseContraction
  simp only [← Finset.sum_neg_distrib, Finset.sum_mul, neg_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  let a := originalMap (hh (B.row 0 - B.col i.castSucc))
  let z := originalMap (hh (B.row j.succ - B.col (Fin.last s)))
  let b := (intervalMatrix (fun i : Fin s => B.row i.succ) (fun i => B.col i.castSucc))⁻¹ i j
  change -(a * b * z) = -(b * z * a)
  ring

/-- If an actual affine enumeration identifies the retained endpoints and the entire proper
board, the original local response is the native cap quotient with its actual sign. -/
theorem original_local_response_eq_physical_cap {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n s : ℕ} (P : Profile n)
    (b d : Option (OriginalSelectedBlocks (hD := hY) P)) (B : BetaDiagram (s + 1))
    (e : Fin s ≃ OriginalResponseInterval (hD := hY) P b d) (τ : ℤ)
    (hx : P.xi (originalRowSplitEquiv (hD := hY) P (.inl b)) = B.row 0 + τ)
    (hy : P.zeta (originalColSplitEquiv (hD := hY) P (.inl d)) = B.col (Fin.last s) + τ)
    (hr : ∀ i, originalResponseRows P (e i).1.1 = B.row i.succ + τ)
    (hc : ∀ i, originalResponseCols P (e i).1.1 = B.col i.castSucc + τ) :
    c.regularEmbedding (c.originalLocalResponse P b d) * cornerOf physicalCoframeLetters B =
      schurOf physicalCoframeLetters B := by
  classical
  let ι := OriginalResponseInterval (hD := hY) P b d
  let r : ι → ℤ := fun i => originalResponseRows P i.1.1
  let k : ι → ℤ := fun i => originalResponseCols P i.1.1
  let u := fun i : Fin s => B.row i.succ
  let v := fun i : Fin s => B.col i.castSucc
  let x := P.xi (originalRowSplitEquiv (hD := hY) P (.inl b))
  let y := P.zeta (originalColSplitEquiv (hD := hY) P (.inl d))
  let : Invertible (intervalMatrix r k) := c.originalResponseIntervalInverse P b d
  have hM := intervalMatrix_affine_reindex e u v r k τ hr hc
  have hd : (intervalMatrix u v).det ≠ 0 := by
    rw [← hM, Matrix.det_submatrix_equiv_self]
    exact (Matrix.isUnit_det_of_invertible (intervalMatrix r k)).ne_zero
  let : Invertible (intervalMatrix u v) := Matrix.invertibleOfIsUnitDet _ hd.isUnit
  have hi : (properMatrixOf physicalCoframeLetters B).det ≠ 0 := by
    rw [← physical_cap_interval_matrix]
    exact (Matrix.isUnit_det_of_invertible (intervalMatrix u v)).ne_zero
  have h := c.originalLocalResponse_embedding_pruned P b d
  change c.regularEmbedding (c.originalLocalResponse P b d) = intervalResponse x y r k at h
  rw [h, intervalResponse_affine_reindex e _ _ _ _ τ u v r k hx hy hr hc,
    physical_cap_interval_eq_topQuotient, mul_comm]
  exact (schurOf_eq_cornerOf_mul_topQuotientOf physicalCoframeLetters B hi).symm

private def lowerExteriorIndex {n : ℕ} (s : Fin n) (i : Fin ((n - (s.val + 1)) + 1)) :
    Fin (n + 1) :=
  ⟨s.val + 1 + i.val, by have := s.isLt; have := i.isLt; omega⟩

private def lowerExteriorRows {n : ℕ} (P : Profile n) (s : Fin n)
    (i : Fin ((n - (s.val + 1)) + 1)) : ℤ :=
  if i = 0 then P.zeta s.castSucc else P.xi (lowerExteriorIndex s i)

/-- Complete the literal lower exterior by its genuine cut row. The parent proper labels
strictly below the cut are retained, including coincident row and column labels. -/
def lowerExteriorBeta {n : ℕ} (P : Profile n) (s : Fin n)
    (hcut : ∀ i : Fin n, s < i → P.xi i.succ < P.zeta s.castSucc) :
    BetaDiagram ((n - (s.val + 1)) + 1) where
  row := lowerExteriorRows P s
  col i := P.zeta (lowerExteriorIndex s i)
  row_strictAnti := by
    intro i j hij
    have hv : i.val < j.val := hij
    have hj : j ≠ 0 := fun h => by
      rw [h] at hv
      change i.val < 0 at hv
      omega
    by_cases hi : i = 0
    · simp only [lowerExteriorRows, hi, ite_eq_left, ite_eq_right hj]
      let k : Fin n := ⟨s.val + j.val, by have := s.isLt; have := j.isLt; omega⟩
      have hkj : k.succ = lowerExteriorIndex s j := by
        apply Fin.ext
        change s.val + j.val + 1 = s.val + 1 + j.val
        omega
      rw [← hkj]
      apply hcut k
      have hjv : j.val ≠ 0 := fun h => hj (Fin.ext h)
      change s.val < s.val + j.val
      omega
    · simp only [lowerExteriorRows, ite_eq_right hi, ite_eq_right hj]
      apply P.xi_strictAnti
      change s.val + 1 + i.val < s.val + 1 + j.val
      omega
  col_strictAnti := by
    intro i j hij
    have hv : i.val < j.val := hij
    apply P.zeta_strictAnti
    change s.val + 1 + i.val < s.val + 1 + j.val
    omega
  row_nonempty := by
    intro i
    by_cases hi : i = 0
    · simp only [lowerExteriorRows, ite_eq_left hi]
      apply P.zeta_strictAnti
      change s.val < s.val + 1 + i.val
      omega
    · simp only [lowerExteriorRows, ite_eq_right hi]
      have h := P.xi_sub_zeta (lowerExteriorIndex s i)
      have hp : (0 : ℤ) < P.r (lowerExteriorIndex s i) := by exact_mod_cast P.r_pos _
      omega

/-- The completed exterior is connected and keeps its actual initial column zero. -/
theorem lowerExteriorBeta_connected_norm {n : ℕ} (P : Profile n) (s : Fin n)
    (hcut : ∀ i : Fin n, s < i → P.xi i.succ < P.zeta s.castSucc) :
    (lowerExteriorBeta P s hcut).Connected ∧
      (lowerExteriorBeta P s hcut).col (Fin.last _) = 0 := by
  constructor
  · refine ⟨Nat.succ_pos _, fun i hi => ?_⟩
    let j : Fin n := ⟨s.val + 1 + i.val, by have := s.isLt; omega⟩
    have hr : lowerExteriorIndex s (⟨i.val + 1, hi⟩ : Fin ((n - (s.val + 1)) + 1)) =
        j.succ := by apply Fin.ext; rfl
    change P.zeta (lowerExteriorIndex s i) ≤ lowerExteriorRows P s ⟨i.val + 1, hi⟩
    rw [lowerExteriorRows, ite_eq_right (by intro e; have := congrArg Fin.val e; simp at this), hr]
    exact P.zeta_le_xi_succ j
  · change P.zeta (lowerExteriorIndex s (Fin.last _)) = 0
    have he : lowerExteriorIndex s (Fin.last _) = Fin.last n := by
      apply Fin.ext
      change s.val + 1 + (n - (s.val + 1)) = n
      have := s.isLt
      omega
    rw [he, P.zeta_last]

/-- The completed lower exterior's top row is its original cut at the selected column. -/
theorem lowerExteriorBeta_row_zero {n : ℕ} (P : Profile n) (s : Fin n)
    (hcut : ∀ i : Fin n, s < i → P.xi i.succ < P.zeta s.castSucc) :
    (lowerExteriorBeta P s hcut).row 0 = P.zeta s.castSucc := by
  change lowerExteriorRows P s 0 = _
  rw [lowerExteriorRows, ite_eq_left rfl]

private def lowerExteriorProperIndex {n : ℕ} (s : Fin n) (i : Fin (n - (s.val + 1))) :
    Fin n :=
  ⟨s.val + 1 + i.val, by have := i.isLt; omega⟩

private theorem below_implies_slot_lt {n : ℕ} (P : Profile n) {s i : Fin n}
    (hi : P.zeta i.castSucc < P.zeta s.castSucc) : s.val < i.val := by
  by_contra! hn
  exact (not_le_of_gt hi) (P.zeta_strictAnti.antitone
    (show i.castSucc ≤ s.castSucc from hn))

/-- Original retained exterior indices are enumerated by the genuinely surviving suffix. -/
def lowerExteriorBelowEquiv {n : ℕ} (P : Profile n) (s : Fin n) :
    Fin (n - (s.val + 1)) ≃ {i : Fin n // P.zeta i.castSucc < P.zeta s.castSucc} where
  toFun i := ⟨lowerExteriorProperIndex s i, P.zeta_strictAnti (by
    change s.val < s.val + 1 + i.val
    omega)⟩
  invFun i := ⟨i.val.val - (s.val + 1), by
    have h' := below_implies_slot_lt P i.property
    have := i.val.isLt
    omega⟩
  left_inv i := by
    apply Fin.ext
    change s.val + 1 + i.val - (s.val + 1) = i.val
    omega
  right_inv i := by
    apply Subtype.ext
    apply Fin.ext
    change s.val + 1 + (i.val.val - (s.val + 1)) = i.val.val
    have h' := below_implies_slot_lt P i.property
    omega

/-- Completing the exterior changes neither proper row nor proper column coordinates. -/
theorem lowerExteriorBeta_proper_slots {n : ℕ} (P : Profile n) (s : Fin n)
    (hcut : ∀ i : Fin n, s < i → P.xi i.succ < P.zeta s.castSucc)
    (i : Fin (n - (s.val + 1))) :
    let j := (lowerExteriorBelowEquiv P s i).val
    (lowerExteriorBeta P s hcut).row i.succ = P.xi j.succ ∧
      (lowerExteriorBeta P s hcut).col i.castSucc = P.zeta j.castSucc := by
  intro j
  have h : lowerExteriorIndex s i.succ = j.succ := by apply Fin.ext; rfl
  refine ⟨?_, rfl⟩
  change lowerExteriorRows P s i.succ = _
  rw [lowerExteriorRows, ite_eq_right (Fin.succ_ne_zero i), h]

/-- At a whole proper component's last column, every subsequent proper row is below
the cut. This is the native lower-exterior completion gate. -/
theorem lowerExterior_cut_of_component {n : ℕ} (P : Profile n) (b i : Fin n)
    (hi : interiorBlockLast P b < i) :
    P.xi i.succ < P.zeta (interiorBlockLast P b).castSucc := by
  apply block_row_lt_earlier_col P
  rw [interiorBlockLast_label]
  have hm := interiorBlock_mono P hi.le
  rw [interiorBlockLast_label] at hm
  apply lt_of_le_of_ne hm
  intro he
  have hb := (mem_interiorBlockFiber P b i).mpr he.symm
  exact hi.not_ge ((mem_interiorBlockFiber_iff P b i).mp hb).2

set_option maxHeartbeats 700000 in
/-- The complete selected lower cap is the native splice of the actual anchor
and the lower exterior. The exterior equivalence comes from the original
block interval, not from a comparison of functions. -/
theorem original_lower_cap_splice {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n : ℕ} (P : Profile n)
    (b : OriginalSelectedBlocks (hD := hY) P)
    (hcut : ∀ i : Fin n, interiorBlockLast P b.val.val < i →
      P.xi i.succ < P.zeta (interiorBlockLast P b.val.val).castSucc)
    (e : {i : OriginalResponseInterval (hD := hY) P (some b) none //
      interiorBlock P b.val.val < interiorBlock P i.1.1.1.val} ≃
      {i : Fin n // P.zeta i.castSucc < P.zeta (interiorBlockLast P b.val.val).castSucc})
    (er : ∀ i, originalResponseRows P i.1.1.1 = P.xi (e i).val.succ)
    (ec : ∀ i, originalResponseCols P i.1.1.1 = P.zeta (e i).val.castSucc) :
    let Q := interiorBlockProfile P b.val.val (originalBlockSelected_nonempty P b.val b.property)
    let K := profileBetaDiagram (⟨Q.r, Q.g, Q.r_pos, Q.g_lt_castSucc, Q.g_lt_succ⟩ :
      SkewGluing.Profile _)
    let B := lowerExteriorBeta P (interiorBlockLast P b.val.val) hcut
    let W := SkewCoframeRigidity.splice K B Q.zeta_last
      (lowerExteriorBeta_connected_norm P _ hcut).2
    c.regularEmbedding (c.originalLocalResponse P (some b) none) *
      cornerOf physicalCoframeLetters W = schurOf physicalCoframeLetters W := by
  classical
  intro Q K B W
  let ν := OriginalResponseInterval (hD := hY) P (some b) none
  let s := interiorBlockLast P b.val.val
  let a := P.zeta s.castSucc
  let k := interiorBlockLength P b.val.val
  let m := n - (s.val + 1)
  let tail : ν → Prop := fun i => interiorBlock P b.val.val < interiorBlock P i.1.1.1.val
  have hupper : (interiorBlock P b.val.val : ℤ) < originalResponseUpperCut (hD := hY) P none := by
    change (interiorBlock P b.val.val : ℤ) < (n : ℤ) + 1
    have := interiorBlock_le_size P b.val.val
    omega
  let eA := (finCongr (originalRemovedSize_selected P b).symm).trans
    (originalLeftStripSourceEquiv P b none hupper)
  let eL : OriginalLeftStripIndex (hD := hY) P b none ≃ {i : ν // ¬ tail i} :=
    Equiv.subtypeEquivRight fun i => by
      change (interiorBlock P i.1.1.1.val : ℤ) < (interiorBlock P b.val.val : ℤ) + 1 ↔
        ¬ interiorBlock P b.val.val < interiorBlock P i.1.1.1.val
      omega
  let eR := (lowerExteriorBelowEquiv P s).trans e.symm
  let eN : {i : ν // tail i} ≃ {i : ν // ¬ ¬ tail i} :=
    Equiv.subtypeEquivRight fun i => not_not.symm
  let f : Fin (k + m) ≃ ν := finSumFinEquiv.symm.trans
    ((Equiv.sumCongr (eA.trans eL) (eR.trans eN)).trans (Equiv.sumCompl (fun i => ¬ tail i)))
  have hfa (j : Fin k) : (f (finSumFinEquiv (.inl j))).1.1 =
      ⟨b.val, Fin.cast (originalRemovedSize_selected P b).symm j⟩ := by
    simp only [f, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.sumCompl_apply_inl]
    rfl
  have hfb (j : Fin m) : (f (finSumFinEquiv (.inr j))).1.1 = (eR j).1.1.1 := by
    simp only [f, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
      Sum.map_inr, Equiv.sumCompl_apply_inr]
    rfl
  have ha : B.row 0 = a := lowerExteriorBeta_row_zero P s hcut
  have hx : P.xi (originalRowSplitEquiv (hD := hY) P (.inl (some b))) = W.row 0 := by
    have h := original_selected_core_retained_row P b
    change _ = Q.xi 0 + a at h
    change _ = SkewCoframeRigidity.spliceRow K B 0
    rw [SkewCoframeRigidity.spliceRow_top K B _ (by change 0 < k + 1; omega), ha]
    exact h.trans (add_comm (Q.xi 0) a)
  have hy : P.zeta (originalColSplitEquiv (hD := hY) P (.inl none)) = W.col (Fin.last _) := by
    rw [originalColSplitEquiv_corner, P.zeta_last]
    exact (SkewCoframeRigidity.splice_norm K B Q.zeta_last
      (lowerExteriorBeta_connected_norm P s hcut).2).symm
  apply original_local_response_eq_physical_cap c P (some b) none W f 0
    (by simpa only [add_zero] using hx) (by simpa only [add_zero] using hy)
  · intro i
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective i
    · have hr := original_selected_core_row_coordinate P b j
      rw [hfa, hr, add_zero]
      change _ = SkewCoframeRigidity.spliceRow K B (finSumFinEquiv (.inl j)).succ
      rw [SkewCoframeRigidity.spliceRow_top K B _ (by change j.val + 1 < k + 1; omega), ha]
      exact add_comm (Q.xi j.succ) a
    · have hr := er (eR j)
      rw [hfb, add_zero, hr]
      have he : e (eR j) = lowerExteriorBelowEquiv P s j := e.apply_symm_apply _
      rw [he, ← (lowerExteriorBeta_proper_slots P s hcut j).1]
      change _ = SkewCoframeRigidity.spliceRow K B (finSumFinEquiv (.inr j)).succ
      rw [SkewCoframeRigidity.spliceRow_bot K B _ (by change ¬ k + j.val + 1 < k + 1; omega)]
      exact congrArg B.row (Fin.ext (by change j.val + 1 = k + j.val + 1 - k; omega))
  · intro i
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective i
    · have hc := original_selected_core_col_coordinate P b j
      rw [hfa, hc, add_zero]
      change _ = SkewCoframeRigidity.spliceCol K B (finSumFinEquiv (.inl j)).castSucc
      rw [SkewCoframeRigidity.spliceCol_top K B _ (by change j.val < k; exact j.isLt), ha]
      exact add_comm (Q.zeta j.castSucc) a
    · have hc := ec (eR j)
      rw [hfb, add_zero, hc]
      have he : e (eR j) = lowerExteriorBelowEquiv P s j := e.apply_symm_apply _
      rw [he, ← (lowerExteriorBeta_proper_slots P s hcut j).2]
      change _ = SkewCoframeRigidity.spliceCol K B (finSumFinEquiv (.inr j)).castSucc
      rw [SkewCoframeRigidity.spliceCol_bot K B _ (by change ¬ k + j.val < k; omega)]
      exact congrArg B.col (Fin.ext (by change j.val = k + j.val - k; omega))

section Reflection

open SkewCoframeRigidity

private theorem splice_rotation_lists {k m : ℕ} (K : BetaDiagram (k + 1))
    (B : BetaDiagram (m + 1)) (hK : IsNorm K) (hB : IsNorm B) :
    let W := splice K B hK hB
    let V := splice B.rotation K.rotation (B.rotation_col_last hB) (K.rotation_col_last hK)
    ∀ i : Fin (k + m + 1), let j := Fin.cast (by omega : k + m + 1 = m + k + 1) i
      W.rotation.row i = V.row j ∧ W.rotation.col i = V.col j := by
  intro W V i j
  have hj : j.val = i.val := rfl
  have hr : i.rev.val = k + m - i.val := by rw [Fin.val_rev]; omega
  have hs : W.largestLabel = B.row 0 + K.row 0 := by
    change W.row 0 - W.col (Fin.last _) = _
    rw [splice_norm K B hK hB, sub_zero]
    exact splice_span K B hK hB
  have hKt : K.largestLabel = K.row 0 := by
    change K.row 0 - K.col (Fin.last _) = _
    rw [hK, sub_zero]
  have hBt : B.largestLabel = B.row 0 := by
    change B.row 0 - B.col (Fin.last _) = _
    rw [hB, sub_zero]
  have hKr : K.rotation.row 0 = K.row 0 := by
    rw [BetaDiagram.rotation_row, Fin.rev_zero, hK, hKt, sub_zero]
  constructor
  · change W.largestLabel - spliceCol K B i.rev = spliceRow B.rotation K.rotation j
    rw [hs]
    by_cases h : i.val ≤ m
    · rw [spliceCol_bot K B _ (by omega),
        spliceRow_top B.rotation K.rotation _ (by omega)]
      have he : (⟨i.rev.val - k, by omega⟩ : Fin (m + 1)) =
          (⟨j.val, by omega⟩ : Fin (m + 1)).rev := by
        apply Fin.ext
        simp only [Fin.val_rev]
        omega
      rw [he, hKr, BetaDiagram.rotation_row, hBt]
      ring
    · rw [spliceCol_top K B _ (by omega),
        spliceRow_bot B.rotation K.rotation _ (by omega)]
      have he : (⟨i.rev.val, by omega⟩ : Fin (k + 1)) =
          (⟨j.val - m, by omega⟩ : Fin (k + 1)).rev := by
        apply Fin.ext
        simp only [Fin.val_rev]
        have := i.isLt
        omega
      rw [he, BetaDiagram.rotation_row, hKt]
      ring
  · change W.largestLabel - spliceRow K B i.rev = spliceCol B.rotation K.rotation j
    rw [hs]
    by_cases h : i.val < m
    · rw [spliceRow_bot K B _ (by omega),
        spliceCol_top B.rotation K.rotation _ (by omega)]
      have he : (⟨i.rev.val - k, by omega⟩ : Fin (m + 1)) =
          (⟨j.val, by omega⟩ : Fin (m + 1)).rev := by
        apply Fin.ext
        simp only [Fin.val_rev]
        omega
      rw [he, BetaDiagram.rotation_col, hKr, hBt]
      ring
    · rw [spliceRow_top K B _ (by omega),
        spliceCol_bot B.rotation K.rotation _ (by omega)]
      have he : (⟨i.rev.val, by omega⟩ : Fin (k + 1)) =
          (⟨j.val - m, by omega⟩ : Fin (k + 1)).rev := by
        apply Fin.ext
        simp only [Fin.val_rev]
        have := i.isLt
        omega
      rw [he, BetaDiagram.rotation_col, hKt]
      ring

/-- Reflecting the whole splice reverses the two profiles, preserving both the whole
determinant and its signed proper corner for the complete alphabet. -/
theorem splice_reversed_whole_and_corner {L : Type*} [CommRing L] (h : ℕ → L)
    {k m : ℕ} (K : BetaDiagram (k + 1)) (B : BetaDiagram (m + 1)) (hK : IsNorm K)
    (hB : IsNorm B) :
    let W := splice K B hK hB
    let V := splice B.rotation K.rotation (B.rotation_col_last hB) (K.rotation_col_last hK)
    schurOf h W = schurOf h V ∧ cornerOf h W = cornerOf h V := by
  intro W V
  let e := finCongr (by omega : k + m = m + k)
  let f := finCongr (by omega : k + m + 1 = m + k + 1)
  have hr (i : Fin (k + m + 1)) : W.rotation.row i = V.row (f i) :=
    (splice_rotation_lists K B hK hB i).1
  have hc (i : Fin (k + m + 1)) : W.rotation.col i = V.col (f i) :=
    (splice_rotation_lists K B hK hB i).2
  constructor
  · have hm : fullMatrixOf h W.rotation = (fullMatrixOf h V).submatrix f f := by
      ext i j : 1
      change letterOf h (W.rotation.row i - W.rotation.col j) =
        letterOf h (V.row (f i) - V.col (f j))
      rw [hr, hc]
    rw [← schurOf_rotation h W, schurOf, hm, Matrix.det_submatrix_equiv_self]
    rfl
  · have hm : properMatrixOf h W.rotation = (properMatrixOf h V).submatrix e e := by
      ext i j : 1
      change letterOf h (W.rotation.row i.succ - W.rotation.col j.castSucc) =
        letterOf h (V.row (e i).succ - V.col (e j).castSucc)
      rw [hr, hc]
      rfl
    rw [← cornerOf_rotation h W, cornerOf, hm, Matrix.det_submatrix_equiv_self]
    exact congrArg (fun n : ℕ => (-1 : L) ^ n * (properMatrixOf h V).det) (Nat.add_comm k m)

end Reflection


private theorem gluing_complete (j : ℤ) : SkewGluing.hh j = complete j := by
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · rw [SkewGluing.hh_of_neg hj, complete_of_neg hj]
  · rw [SkewGluing.hh_zero, complete_zero]
  · let k : ℕ+ := ⟨j.toNat, by omega⟩
    have hk : ((k : ℕ) : ℤ) = j := Int.toNat_of_nonneg hj.le
    rw [← hk, SkewGluing.hh_pnat, complete_nat]

private theorem physical_schurOf_eq_original {s : ℕ} (B : BetaDiagram s) :
    schurOf physicalCoframeLetters B = originalMap B.schur := by
  have hm : fullMatrixOf physicalCoframeLetters B = originalMap.mapMatrix B.matrix := by
    ext i j : 1
    change letterOf physicalCoframeLetters (B.row i - B.col j) =
      originalMap (complete (B.row i - B.col j))
    rw [letterOf_physical]
    change originalMap (SkewGluing.hh _) = _
    rw [gluing_complete]
  rw [schurOf, hm, ← RingHom.map_det]
  rfl

private theorem physical_cornerOf_eq_original {s : ℕ} (B : BetaDiagram (s + 1)) :
    cornerOf physicalCoframeLetters B = originalMap B.cornerCoefficient := by
  have hm : properMatrixOf physicalCoframeLetters B = originalMap.mapMatrix B.cornerBoard := by
    ext i j : 1
    change letterOf physicalCoframeLetters (B.row i.succ - B.col j.castSucc) =
      originalMap (complete (B.row i.succ - B.col j.castSucc))
    rw [letterOf_physical]
    change originalMap (SkewGluing.hh _) = _
    rw [gluing_complete]
  rw [cornerOf, hm, ← RingHom.map_det]
  simp only [BetaDiagram.cornerCoefficient, BetaDiagram.cornerPolynomial, map_mul, map_pow,
    map_neg, map_one]

private def anchorBeta {n : ℕ} (P : Profile n) : BetaDiagram (n + 1) :=
  profileBetaDiagram (⟨P.r, P.g, P.r_pos, P.g_lt_castSucc, P.g_lt_succ⟩ :
    SkewGluing.Profile n)
open SkewCoframeRigidity in
/-- The lower cap's full local response yields its actual spliced numerator after
clearing the two signed proper determinants in the selected local ring. -/
theorem original_lower_cap_splice_local {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n : ℕ} (P : Profile n)
    (b : OriginalSelectedBlocks (hD := hY) P)
    (hcount : originalSelectedCount (hD := hY) P = 1) :
    let Q := interiorBlockProfile P b.val.val (originalBlockSelected_nonempty P b.val b.property)
    let K := anchorBeta Q
    let B := lowerExteriorBeta P (interiorBlockLast P b.val.val)
      (fun i => lowerExterior_cut_of_component P b.val.val i)
    let W := splice K B Q.zeta_last (lowerExteriorBeta_connected_norm P _
      (fun i => lowerExterior_cut_of_component P b.val.val i)).2
    c.originalLocalResponse P (some b) none *
      algebraMap Lambda c.RegularRing (K.cornerCoefficient * B.cornerCoefficient) =
        algebraMap Lambda c.RegularRing W.schur := by
  classical
  intro Q K B W
  obtain ⟨e, er, ec⟩ := exists_lower_exterior_indices_equiv P b hcount
  have h := original_lower_cap_splice c P b (fun i => lowerExterior_cut_of_component P b.val.val i)
    e er ec
  change c.regularEmbedding (c.originalLocalResponse P (some b) none) *
    cornerOf physicalCoframeLetters W = schurOf physicalCoframeLetters W at h
  apply c.regularEmbedding_injective
  rw [map_mul, c.regularEmbedding_polynomial, c.regularEmbedding_polynomial,
    ← cornerCoefficient_splice K B Q.zeta_last
      (lowerExteriorBeta_connected_norm P _ (fun i => lowerExterior_cut_of_component P b.val.val i)).2]
  exact (by
    rw [physical_cornerOf_eq_original, physical_schurOf_eq_original] at h
    exact h)

open SkewCoframeRigidity in
/-- Matching residues of the two actual splices against one literal short exterior
force literal equality of the anchors. The shared own whole is the C54 divisor. -/
theorem anchor_eq_of_short_splice_residue {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {r s m : ℕ}
    (K : BetaDiagram (r + 1)) (L : BetaDiagram (s + 1)) (B : BetaDiagram (m + 1))
    (hK : IsNorm K) (hL : IsNorm L) (hB : IsNorm B)
    (hKc : K.Connected) (hLc : L.Connected) (hBc : B.Connected)
    (hown : K.schur = L.schur) (hYwhole : cellSchur Y hY.1 = K.schur)
    {x y : c.RegularRing} (hres : c.regularResidue x = c.regularResidue y)
    (hx : x * algebraMap Lambda c.RegularRing (K.cornerCoefficient * B.cornerCoefficient) =
      algebraMap Lambda c.RegularRing (splice K B hK hB).schur)
    (hy : y * algebraMap Lambda c.RegularRing (L.cornerCoefficient * B.cornerCoefficient) =
      algebraMap Lambda c.RegularRing (splice L B hL hB).schur) :
    r = s ∧ HEq K L := by
  have he := cornerCoefficient_eq_of_whole_eq hKc hLc hown
  have hres' : c.residueMap (splice K B hK hB).schur =
      c.residueMap (splice L B hL hB).schur := by
    have h₀ := congrArg c.regularResidue hx
    have h₁ := congrArg c.regularResidue hy
    rw [map_mul, c.regularResidue_polynomial, c.regularResidue_polynomial] at h₀ h₁
    rw [← h₀, ← h₁, he, hres]
  have hd : K.schur ∣ (splice K B hK hB).schur - (splice L B hL hB).schur := by
    rw [← hYwhole]
    apply (c.residueMap_eq_zero_iff _).mp
    rw [map_sub, hres', sub_self]
  have hKr := K.rotation_col_last hK
  have hLr := L.rotation_col_last hL
  have hBr := B.rotation_col_last hB
  have hturn {u : ℕ} (A : BetaDiagram (u + 1)) (hA : IsNorm A) :
      (splice A B hA hB).schur =
        (splice B.rotation A.rotation hBr (A.rotation_col_last hA)).schur := by
    apply originalMap_injective
    rw [← physical_schurOf_eq_original, ← physical_schurOf_eq_original]
    exact (splice_reversed_whole_and_corner physicalCoframeLetters A B hA hB).1
  have hown' : K.rotation.schur = L.rotation.schur := by
    simpa only [BetaDiagram.schur_rotation] using hown
  rw [hturn K hK, hturn L hL, ← K.schur_rotation] at hd
  obtain ⟨h, hh⟩ := fixed_cap_rigidity_of_dvd B.rotation K.rotation L.rotation hBr hKr hLr
    hBc.rotation hKc.rotation hLc.rotation hown' hd
  subst s
  have he := congrArg BetaDiagram.rotation (eq_of_heq hh)
  exact ⟨rfl, heq_of_eq (by simpa only [BetaDiagram.rotation_rotation] using he)⟩

private theorem beta_heq_of_native_ranges {r s : ℕ} {U : BetaDiagram (r + 1)}
    {V : BetaDiagram (s + 1)} (hX : Set.range U.row = Set.range V.row)
    (hY : Set.range U.col = Set.range V.col) : r = s ∧ HEq U V := by
  classical
  have hcard := Fintype.card_congr ((Equiv.ofInjective U.col U.col_strictAnti.injective).trans
    ((Equiv.cast (congrArg (fun S : Set ℤ => ↥S) hY)).trans
      (Equiv.ofInjective V.col V.col_strictAnti.injective).symm))
  simp only [Fintype.card_fin] at hcard
  have hs : r = s := by omega
  subst s
  refine ⟨rfl, heq_of_eq ?_⟩
  have hr := strictAnti_eq_of_range_eq U.row_strictAnti V.row_strictAnti hX
  have hc := strictAnti_eq_of_range_eq U.col_strictAnti V.col_strictAnti hY
  cases U
  cases V
  simp only at hr hc
  cases hr
  cases hc
  rfl

private theorem exterior_proper_range {n : ℕ} (P : Profile n) (s : Fin n)
    (hcut : ∀ i : Fin n, s < i → P.xi i.succ < P.zeta s.castSucc)
    (hpos : P.zeta s.castSucc < P.xi s.succ) (z : ℤ) :
    let B := lowerExteriorBeta P s hcut
    let a := P.zeta s.castSucc
    (z ∈ Set.range (fun i : Fin (n - (s.val + 1)) => B.row i.succ) ↔
      z < a ∧ z ∈ Set.range (fun i : Fin n => P.xi i.succ)) ∧
    (z ∈ Set.range (fun i : Fin (n - (s.val + 1)) => B.col i.castSucc) ↔
      z < a ∧ z ∈ Set.range (fun i : Fin n => P.zeta i.castSucc)) := by
  intro B a
  let e := lowerExteriorBelowEquiv P s
  constructor
  · constructor
    · rintro ⟨i, rfl⟩
      change (lowerExteriorBeta P s hcut).row i.succ < a ∧ _
      rw [(lowerExteriorBeta_proper_slots P s hcut i).1]
      exact ⟨hcut (e i).val (below_implies_slot_lt P (e i).property), ⟨(e i).val, rfl⟩⟩
    · rintro ⟨hz, i, rfl⟩
      change P.xi i.succ < P.zeta s.castSucc at hz
      have hi : s < i := by
        by_contra! hh
        have hm := P.xi_strictAnti.antitone (Fin.succ_le_succ_iff.mpr hh)
        omega
      let j : {j : Fin n // P.zeta j.castSucc < P.zeta s.castSucc} :=
        ⟨i, P.zeta_strictAnti (Fin.castSucc_lt_castSucc_iff.mpr hi)⟩
      let u := e.symm j
      have hu : (e u).val = i := congrArg Subtype.val (e.apply_symm_apply j)
      refine ⟨u, ?_⟩
      change (lowerExteriorBeta P s hcut).row u.succ = P.xi i.succ
      rw [(lowerExteriorBeta_proper_slots P s hcut u).1, hu]
  · constructor
    · rintro ⟨i, rfl⟩
      change (lowerExteriorBeta P s hcut).col i.castSucc < a ∧ _
      rw [(lowerExteriorBeta_proper_slots P s hcut i).2]
      exact ⟨(e i).property, ⟨(e i).val, rfl⟩⟩
    · rintro ⟨hz, i, rfl⟩
      let j : {j : Fin n // P.zeta j.castSucc < P.zeta s.castSucc} := ⟨i, hz⟩
      let u := e.symm j
      have hu : (e u).val = i := congrArg Subtype.val (e.apply_symm_apply j)
      refine ⟨u, ?_⟩
      change (lowerExteriorBeta P s hcut).col u.castSucc = P.zeta i.castSucc
      rw [(lowerExteriorBeta_proper_slots P s hcut u).2, hu]

/-- Matching both native flag lists below a genuine equal cut recovers its complete
exterior. The cut row and last column are those of the completed exterior itself. -/
theorem lowerExteriorBeta_eq_of_flags {n m : ℕ} (P : Profile n) (Q : Profile m)
    (s : Fin n) (t : Fin m)
    (hp : P.zeta s.castSucc < P.xi s.succ) (hq : Q.zeta t.castSucc < Q.xi t.succ)
    (hPcut : ∀ i : Fin n, s < i → P.xi i.succ < P.zeta s.castSucc)
    (hQcut : ∀ i : Fin m, t < i → Q.xi i.succ < Q.zeta t.castSucc)
    (ha : P.zeta s.castSucc = Q.zeta t.castSucc)
    (hrow : ∀ z < P.zeta s.castSucc, (∃ i : Fin n, P.xi i.succ = z) ↔
      (∃ i : Fin m, Q.xi i.succ = z))
    (hcol : ∀ z < P.zeta s.castSucc, (∃ i : Fin n, P.zeta i.castSucc = z) ↔
      (∃ i : Fin m, Q.zeta i.castSucc = z)) :
    n - (s.val + 1) = m - (t.val + 1) ∧
      HEq (lowerExteriorBeta P s hPcut) (lowerExteriorBeta Q t hQcut) := by
  let U := lowerExteriorBeta P s hPcut
  let V := lowerExteriorBeta Q t hQcut
  have rU : U.row 0 = P.zeta s.castSucc := lowerExteriorBeta_row_zero P s hPcut
  have rV : V.row 0 = Q.zeta t.castSucc := lowerExteriorBeta_row_zero Q t hQcut
  have cU : U.col (Fin.last _) = 0 := (lowerExteriorBeta_connected_norm P s hPcut).2
  have cV : V.col (Fin.last _) = 0 := (lowerExteriorBeta_connected_norm Q t hQcut).2
  have row_range {r : ℕ} (W : BetaDiagram (r + 1)) (z : ℤ) :
      z ∈ Set.range W.row ↔ W.row 0 = z ∨ z ∈ Set.range (fun i : Fin r => W.row i.succ) := by
    constructor
    · rintro ⟨i, rfl⟩
      refine Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i
    · rintro (h | ⟨i, h⟩)
      · exact ⟨0, h⟩
      · exact ⟨i.succ, h⟩
  have col_range {r : ℕ} (W : BetaDiagram (r + 1)) (z : ℤ) :
      z ∈ Set.range W.col ↔ W.col (Fin.last _) = z ∨
        z ∈ Set.range (fun i : Fin r => W.col i.castSucc) := by
    constructor
    · rintro ⟨i, rfl⟩
      refine Fin.lastCases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i
    · rintro (h | ⟨i, h⟩)
      · exact ⟨Fin.last _, h⟩
      · exact ⟨i.castSucc, h⟩
  apply beta_heq_of_native_ranges
  · change Set.range U.row = Set.range V.row
    ext z
    rw [row_range U, row_range V, rU, rV,
      (exterior_proper_range P s hPcut hp z).1, (exterior_proper_range Q t hQcut hq z).1, ← ha]
    by_cases h : z < P.zeta s.castSucc
    · rw [Set.mem_range, Set.mem_range, hrow z h]
    · simp only [h, false_and]
  · change Set.range U.col = Set.range V.col
    ext z
    rw [col_range U, col_range V, cU, cV,
      (exterior_proper_range P s hPcut hp z).2, (exterior_proper_range Q t hQcut hq z).2, ← ha]
    by_cases h : z < P.zeta s.castSucc
    · rw [Set.mem_range, Set.mem_range, hcol z h]
    · simp only [h, false_and]

set_option maxHeartbeats 900000 in
private theorem original_profile_span_cast {n : ℕ} (P : Profile n) :
    (SkewGluing.span P.cells : ℤ) = P.xi 0 :=
  SkewGluing.Profile.span_cells
    (⟨P.r, P.g, P.r_pos, P.g_lt_castSucc, P.g_lt_succ⟩ : SkewGluing.Profile n)

private theorem proper_flags_of_coframe_band {n m : ℕ} (P : Profile n) (Q : Profile m)
    {a : ℕ} (hp : (a : ℤ) < P.xi 0) (hq : (a : ℤ) < Q.xi 0)
    (hband : ∀ k < a, (cellPhysicalCoframe P.cells).coeff k =
      (cellPhysicalCoframe Q.cells).coeff k) {z : ℤ} (hz : z < (a : ℤ)) :
    ((∃ i : Fin n, P.xi i.succ = z) ↔ (∃ i : Fin m, Q.xi i.succ = z)) ∧
      ((∃ i : Fin n, P.zeta i.castSucc = z) ↔ (∃ i : Fin m, Q.zeta i.castSucc = z)) := by
  have hr {r : ℕ} (R : Profile r) : ∀ i : Fin r, 0 < R.xi i.succ := by
    intro i
    have h := R.xi_sub_zeta i.succ
    have hp := R.r_pos i.succ
    have hc := R.zeta_strictAnti.antitone (Fin.le_last i.succ)
    rw [R.zeta_last] at hc
    omega
  have hc {r : ℕ} (R : Profile r) : ∀ i : Fin r, 0 < R.zeta i.castSucc := by
    intro i
    have h := R.zeta_strictAnti (Fin.castSucc_lt_last i)
    rwa [R.zeta_last] at h
  by_cases hz₀ : 0 < z
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hz₀.le
    have hk : k < a := by exact_mod_cast hz
    have hPc : SkewGluing.IsConnectedSkew P.cells := P.isConnectedSkew_cells
    have hQc : SkewGluing.IsConnectedSkew Q.cells := Q.isConnectedSkew_cells
    have hPs := original_profile_span_cast P
    have hQs := original_profile_span_cast Q
    obtain ⟨hX, hY⟩ := cell_words_eq_of_coframe_prefix hPc hQc (by omega) (by omega)
      (fun i hi => hband i (hi.trans_lt hk))
    have words {r : ℕ} (R : Profile r) (ht : (k : ℤ) < R.xi 0) :
        ((∃ i : Fin r, R.xi i.succ = (k : ℤ)) ↔ SkewGluing.Xw R.cells k = 1) ∧
        ((∃ i : Fin r, R.zeta i.castSucc = (k : ℤ)) ↔ SkewGluing.Yw R.cells k = 1) := by
      classical
      have hRc : SkewGluing.IsConnectedSkew R.cells := R.isConnectedSkew_cells
      have hs := original_profile_span_cast R
      obtain ⟨hRx, hRy⟩ := native_beta_words hRc hz₀.le (by omega)
      let S : SkewGluing.Profile r := ⟨R.r, R.g, R.r_pos, R.g_lt_castSucc, R.g_lt_succ⟩
      have hx := SkewRibbonPeriod.betaX_cells S
      have hy := SkewRibbonPeriod.betaY_cells S
      change SkewRibbonPeriod.betaX R.cells = Finset.univ.image R.xi at hx
      change SkewRibbonPeriod.betaY R.cells = Finset.univ.image R.zeta at hy
      rw [hx] at hRx
      rw [hy] at hRy
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hRx hRy
      constructor
      · refine Iff.trans ⟨fun ⟨i, hi⟩ => ⟨i.succ, hi⟩, ?_⟩ hRx
        rintro ⟨i, hi⟩
        have hn : i ≠ 0 := fun he => by rw [he] at hi; omega
        exact ⟨i.pred hn, (congrArg R.xi (Fin.succ_pred i hn)).trans hi⟩
      · refine Iff.trans ⟨fun ⟨i, hi⟩ => ⟨i.castSucc, hi⟩, ?_⟩ hRy
        rintro ⟨i, hi⟩
        have hn : i ≠ Fin.last r := fun he => by rw [he, R.zeta_last] at hi; omega
        exact ⟨i.castPred hn, (congrArg R.zeta (Fin.castSucc_castPred i hn)).trans hi⟩
    obtain ⟨hPr, hPc⟩ := words P (by omega)
    obtain ⟨hQr, hQc⟩ := words Q (by omega)
    exact ⟨hPr.trans (by rw [hX]; exact hQr.symm), hPc.trans (by rw [hY]; exact hQc.symm)⟩
  · exact ⟨iff_of_false (fun ⟨i, hi⟩ => hz₀ (hi ▸ hr P i))
      (fun ⟨i, hi⟩ => hz₀ (hi ▸ hr Q i)),
      iff_of_false (fun ⟨i, hi⟩ => hz₀ (hi ▸ hc P i))
        (fun ⟨i, hi⟩ => hz₀ (hi ▸ hc Q i))⟩

set_option maxHeartbeats 2600000 in
/-- The ordered short-cap residue and the anchor's opposite band return
the common outgoing band on the two original boards. -/
theorem original_lower_band_of_native_cap {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n m : ℕ} (P : Profile n) (Q : Profile m)
    (b : OriginalSelectedBlocks (hD := hY) P) (d : OriginalSelectedBlocks (hD := hY) Q)
    (hP : originalSelectedCount (hD := hY) P = 1)
    (hQ : originalSelectedCount (hD := hY) Q = 1)
    (hcap : c.regularResidue (c.originalLocalResponse P (some b) none) =
      c.regularResidue (c.originalLocalResponse Q (some d) none))
    {p : ℕ} (hp : p ≤ (c.top : ℕ))
    (ha : P.zeta (interiorBlockLast P b.val.val).castSucc = (p : ℤ))
    (hb : Q.zeta (interiorBlockLast Q d.val.val).castSucc = (p : ℤ)) :
    let A := interiorBlockProfile P b.val.val (originalBlockSelected_nonempty P b.val b.property)
    let B := interiorBlockProfile Q d.val.val (originalBlockSelected_nonempty Q d.val d.property)
    (∀ k < p, (cellPhysicalCoframe (SkewGluing.rotate A.cells)).coeff k =
        (cellPhysicalCoframe (SkewGluing.rotate B.cells)).coeff k) →
    ∀ k < p, (cellPhysicalCoframe P.cells).coeff k = (cellPhysicalCoframe Q.cells).coeff k := by
  intro A B hband
  have hAp : cellSchur Y hY.1 = A.schur := (originalSelectedProfile_schur P b).symm
  have hBp : cellSchur Y hY.1 = B.schur := (originalSelectedProfile_schur Q d).symm
  obtain ⟨UA, _, hUA, _, hUAr, _⟩ := selected_core_physical_lifts c A hAp
  obtain ⟨UB, _, hUB, _, hUBr, _⟩ := selected_core_physical_lifts c B hBp
  have hcore (k : ℕ) (hk : k < p) :
      (c.selectedCoreLeftPolynomial A hAp).coeff k = (c.selectedCoreLeftPolynomial B hBp).coeff k := by
    rw [← hUAr, ← hUBr, Polynomial.coeff_map, Polynomial.coeff_map]
    apply congrArg c.regularResidue
    apply c.regularEmbedding_injective
    rw [← Polynomial.coeff_map, ← Polynomial.coeff_map, hUA, hUB]
    exact hband k hk
  have he := lower_cap_outgoing_coframe_eq_of_same_native c P Q b d hP hQ
    (by rwa [one_anchor_lower_cap_response c P b hP, one_anchor_lower_cap_response c Q d hQ])
    ha hb hp hcore
  intro k hk
  rw [cellPhysicalCoframe_profile, cellPhysicalCoframe_profile]
  exact he k hk

set_option maxHeartbeats 6500000 in
private theorem lowerExterior_eq_of_matched_cap {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n m : ℕ} (P : Profile n) (Q : Profile m)
    (b : OriginalSelectedBlocks (hD := hY) P) (d : OriginalSelectedBlocks (hD := hY) Q)
    (hP : originalSelectedCount (hD := hY) P = 1)
    (hQ : originalSelectedCount (hD := hY) Q = 1)
    (hcap : c.regularResidue (c.originalLocalResponse P (some b) none) =
      c.regularResidue (c.originalLocalResponse Q (some d) none))
    {p : ℕ} (hp : p ≤ (c.top : ℕ))
    (ha : P.zeta (interiorBlockLast P b.val.val).castSucc = (p : ℤ))
    (hb : Q.zeta (interiorBlockLast Q d.val.val).castSucc = (p : ℤ)) :
    let A := interiorBlockProfile P b.val.val (originalBlockSelected_nonempty P b.val b.property)
    let B := interiorBlockProfile Q d.val.val (originalBlockSelected_nonempty Q d.val d.property)
    (∀ k < p, (cellPhysicalCoframe (SkewGluing.rotate A.cells)).coeff k =
        (cellPhysicalCoframe (SkewGluing.rotate B.cells)).coeff k) →
    let s := interiorBlockLast P b.val.val
    let t := interiorBlockLast Q d.val.val
    n - (s.val + 1) = m - (t.val + 1) ∧
      HEq (lowerExteriorBeta P s (fun i => lowerExterior_cut_of_component P b.val.val i))
        (lowerExteriorBeta Q t (fun i => lowerExterior_cut_of_component Q d.val.val i)) := by
  intro A B hband s t
  have hPd : P.zeta s.castSucc < P.xi s.succ := by
    apply interior_block_row_nonempty P (originalBlockSelected_nonempty P b.val b.property)
    exact interiorBlockLast_label P b.val.val
  have hQd : Q.zeta t.castSucc < Q.xi t.succ := by
    apply interior_block_row_nonempty Q (originalBlockSelected_nonempty Q d.val d.property)
    exact interiorBlockLast_label Q d.val.val
  have he := original_lower_band_of_native_cap c P Q b d hP hQ hcap hp ha hb hband
  have hpN : (p : ℤ) < P.xi 0 := by
    have h := P.xi_strictAnti (Fin.succ_pos s)
    change P.zeta s.castSucc = (p : ℤ) at ha
    omega
  have hqN : (p : ℤ) < Q.xi 0 := by
    have h := Q.xi_strictAnti (Fin.succ_pos t)
    change Q.zeta t.castSucc = (p : ℤ) at hb
    omega
  let cutP := fun i => lowerExterior_cut_of_component P b.val.val i
  let cutQ := fun i => lowerExterior_cut_of_component Q d.val.val i
  have hflags (z : ℤ) (hz : z < P.zeta s.castSucc) :=
    proper_flags_of_coframe_band P Q hpN hqN he (show z < (p : ℤ) by rwa [← ha])
  exact lowerExteriorBeta_eq_of_flags P Q s t hPd hQd cutP cutQ
    (ha.trans hb.symm) (fun z hz => (hflags z hz).1) (fun z hz => (hflags z hz).2)

section MatchedExterior

open SkewCoframeRigidity


private theorem anchorBeta_schur {n : ℕ} (P : Profile n) : (anchorBeta P).schur = P.schur := by
  unfold BetaDiagram.schur Profile.schur
  congr 1
  ext i j : 1
  change complete (P.xi i - P.zeta j) = hh (P.xi i - P.zeta j)
  exact (gluing_complete _).symm

private theorem anchor_cells_of_matched_exterior {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {r s u v : ℕ} (A : Profile r) (B : Profile s)
    (hA : cellSchur Y hY.1 = A.schur) (hB : cellSchur Y hY.1 = B.schur)
    {U : BetaDiagram (u + 1)} {V : BetaDiagram (v + 1)}
    (hr : u = v) (he : HEq U V) (hnU : IsNorm U) (hnV : IsNorm V) (hc : U.Connected)
    {x y : c.RegularRing} (hres : c.regularResidue x = c.regularResidue y)
    (hx : x * algebraMap Lambda c.RegularRing ((anchorBeta A).cornerCoefficient * U.cornerCoefficient) =
      algebraMap Lambda c.RegularRing (splice (anchorBeta A) U A.zeta_last hnU).schur)
    (hy : y * algebraMap Lambda c.RegularRing ((anchorBeta B).cornerCoefficient * V.cornerCoefficient) =
      algebraMap Lambda c.RegularRing (splice (anchorBeta B) V B.zeta_last hnV).schur) :
    A.cells = B.cells := by
  subst v
  have hUV := eq_of_heq he
  subst V
  have hAc : (anchorBeta A).Connected := profileBetaDiagram_connected _
  have hBc : (anchorBeta B).Connected := profileBetaDiagram_connected _
  obtain ⟨h, hb⟩ := anchor_eq_of_short_splice_residue c (anchorBeta A) (anchorBeta B) U
    A.zeta_last B.zeta_last hnU hAc hBc hc
    ((anchorBeta_schur A).trans (hA.symm.trans (hB.trans (anchorBeta_schur B).symm)))
    (hA.trans (anchorBeta_schur A).symm) hres hx hy
  subst s
  have hAB := eq_of_heq hb
  have ex : A.xi = B.xi := congrArg BetaDiagram.row hAB
  have ey : A.zeta = B.zeta := congrArg BetaDiagram.col hAB
  ext ⟨i, j⟩
  rw [Profile.mem_cells, Profile.mem_cells]
  simp only [ex, ey]

end MatchedExterior

-- The checked exterior equivalence is consumed at two different original prefix ranks.
set_option maxHeartbeats 8000000 in
/-- Ordered shorter cap equality and the common native anchor band recover the
normalized selected component itself, with no bound on the opposite exterior. -/
theorem literal_anchor_of_native_lower_cap {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n m : ℕ} (P : Profile n) (Q : Profile m)
    (b : OriginalSelectedBlocks (hD := hY) P) (d : OriginalSelectedBlocks (hD := hY) Q)
    (hP : originalSelectedCount (hD := hY) P = 1)
    (hQ : originalSelectedCount (hD := hY) Q = 1)
    (hcap : c.regularResidue (c.originalLocalResponse P (some b) none) =
      c.regularResidue (c.originalLocalResponse Q (some d) none))
    {p : ℕ} (hp : p ≤ (c.top : ℕ))
    (ha : P.zeta (interiorBlockLast P b.val.val).castSucc = (p : ℤ))
    (hb : Q.zeta (interiorBlockLast Q d.val.val).castSucc = (p : ℤ)) :
    let A := interiorBlockProfile P b.val.val (originalBlockSelected_nonempty P b.val b.property)
    let B := interiorBlockProfile Q d.val.val (originalBlockSelected_nonempty Q d.val d.property)
    (∀ k < p, (cellPhysicalCoframe (SkewGluing.rotate A.cells)).coeff k =
        (cellPhysicalCoframe (SkewGluing.rotate B.cells)).coeff k) →
    A.cells = B.cells := by
  intro A B hband
  let s := interiorBlockLast P b.val.val
  let t := interiorBlockLast Q d.val.val
  let cutP := fun i => lowerExterior_cut_of_component P b.val.val i
  let cutQ := fun i => lowerExterior_cut_of_component Q d.val.val i
  have hAp : cellSchur Y hY.1 = A.schur := (originalSelectedProfile_schur P b).symm
  have hBp : cellSchur Y hY.1 = B.schur := (originalSelectedProfile_schur Q d).symm
  obtain ⟨hsize, hExt⟩ := lowerExterior_eq_of_matched_cap c P Q b d hP hQ hcap hp ha hb hband
  let U := lowerExteriorBeta P s cutP
  let V := lowerExteriorBeta Q t cutQ
  have hx := original_lower_cap_splice_local c P b hP
  have hy := original_lower_cap_splice_local c Q d hQ
  exact anchor_cells_of_matched_exterior c A B hAp hBp (U := U) (V := V) hsize hExt
    (lowerExteriorBeta_connected_norm P s cutP).2 (lowerExteriorBeta_connected_norm Q t cutQ).2
    (lowerExteriorBeta_connected_norm P s cutP).1 hcap hx hy

/-- If the lower cap top is the common shorter top, the residue correspondence cannot
swap it with the longer cap. The label comparison is on the two original boards. -/
theorem one_anchor_ordered_lower_residue {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n m : ℕ} (P : Profile n) (Q : Profile m)
    (b : OriginalSelectedBlocks (hD := hY) P) (d : OriginalSelectedBlocks (hD := hY) Q)
    (hP : originalSelectedCount (hD := hY) P = 1)
    (hQ : originalSelectedCount (hD := hY) Q = 1)
    (hPmax : ∀ C ∈ edgeComponents (diagramInterior P.cells), span C ≤ (c.top : ℕ))
    (hQmax : ∀ C ∈ edgeComponents (diagramInterior Q.cells), span C ≤ (c.top : ℕ))
    (hwhole : P.schur = Q.schur)
    (he : originalLastCapDistance P b = originalLastCapDistance Q d)
    (hlt : originalLastCapDistance Q d < originalFirstCapDistance Q d) :
    c.regularResidue (c.originalLocalResponse P (some b) none) =
      c.regularResidue (c.originalLocalResponse Q (some d) none) := by
  classical
  have uniq {r : ℕ} (R : Profile r) (i : OriginalSelectedBlocks (hD := hY) R)
      (hi : originalSelectedCount (hD := hY) R = 1) :
      Subsingleton (OriginalSelectedBlocks (hD := hY) R) := by
    apply Fintype.card_le_one_iff_subsingleton.mp
    change originalSelectedCount (hD := hY) R ≤ 1
    omega
  have hb := uniq P b hP
  have hd := uniq Q d hQ
  rcases one_anchor_cap_residue_pair c P Q hP hQ hPmax hQmax hwhole with h | h
  · exact (by
      have hh := congrArg Prod.snd h.2
      simpa only [one_anchor_lower_cap_response c P b hP, one_anchor_lower_cap_response c Q d hQ]
        using hh)
  · have hh : originalHessenbergDistance (hD := hY) P (Fin.last _) (Fin.last _) =
        originalHessenbergDistance (hD := hY) Q 0 0 := congrArg Prod.fst h.2
    rw [originalHessenbergDistance_last P (by omega), originalHessenbergDistance_first Q (by omega),
      hb.allEq (originalSelectedEnumeration P _) b, hd.allEq (originalSelectedEnumeration Q _) d] at hh
    exact (hlt.ne (he.symm.trans hh)).elim

set_option maxHeartbeats 2000000 in
/-- A common shorter lower margin orders the cap residues on the two originals. -/
theorem ordered_lower_cap_residue_of_margin {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n m : ℕ} (P : Profile n) (Q : Profile m)
    (b : OriginalSelectedBlocks (hD := hY) P) (d : OriginalSelectedBlocks (hD := hY) Q)
    (hP : originalSelectedCount (hD := hY) P = 1)
    (hQ : originalSelectedCount (hD := hY) Q = 1)
    (hPmax : ∀ C ∈ edgeComponents (diagramInterior P.cells), span C ≤ (c.top : ℕ))
    (hQmax : ∀ C ∈ edgeComponents (diagramInterior Q.cells), span C ≤ (c.top : ℕ))
    (hwhole : P.schur = Q.schur)
    {p : ℕ}
    (ha : P.zeta (interiorBlockLast P b.val.val).castSucc = (p : ℤ))
    (hb : Q.zeta (interiorBlockLast Q d.val.val).castSucc = (p : ℤ))
    (hshort : (p : ℤ) < Q.xi 0 - Q.xi d.val.val.succ) :
    c.regularResidue (c.originalLocalResponse P (some b) none) =
      c.regularResidue (c.originalLocalResponse Q (some d) none) := by
  have hspanP := c.originalSelected_endpoint_distance P b
  have hspanQ := c.originalSelected_endpoint_distance Q d
  have he : originalLastCapDistance P b = originalLastCapDistance Q d := by
    unfold originalLastCapDistance
    rw [P.zeta_last, Q.zeta_last]
    omega
  have hl : originalLastCapDistance Q d < originalFirstCapDistance Q d := by
    unfold originalLastCapDistance originalFirstCapDistance
    rw [Q.zeta_last]
    omega
  exact one_anchor_ordered_lower_residue c P Q b d hP hQ hPmax hQmax hwhole he hl

/-- Every outgoing coefficient before a genuine selected cut is regular at the
actual anchor, even when this exterior is arbitrarily long. -/
theorem original_parent_band_regular {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n : ℕ} (P : Profile n)
    (b : OriginalSelectedBlocks (hD := hY) P)
    (hc : originalSelectedCount (hD := hY) P = 1)
    {F : Diagram} {v : ℤ × ℤ} (hF : F = SkewGluing.translate v P.cells)
    {k : ℕ} (hk : (k : ℤ) < P.zeta (interiorBlockLast P b.val.val).castSucc) :
    ∃ x : c.RegularRing, c.regularEmbedding x = (cellPhysicalCoframe F).coeff k := by
  obtain ⟨R, _, hR, _⟩ := lower_cap_exterior_regular_lift c P b hc
  refine ⟨R.coeff k, ?_⟩
  rw [hF, cellPhysicalCoframe_translate
    (show SkewGluing.IsConnectedSkew P.cells from P.isConnectedSkew_cells),
    cellPhysicalCoframe_profile, ← Polynomial.coeff_map]
  exact hR k hk

end SkewAreaInduction
