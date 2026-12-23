-- TODO-COPIED: skew-area-induction/lean/SkewAreaInduction/AnchorCondensation.lean (imported by the absorbed window-exit modules)
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewAreaInduction.StrictSingleton
import SkewCornerDescent.Matrix.OriginalHorizontalSplice
import SkewAreaInduction.MarkedFlagCalibration

/-!
# Condensation at a positioned proper component

The terminal and initial deletions are the true ends of the parent. The other two
positions are the selected component's ends. The Hall placements retain all
exterior blocks, including scalar blocks; cancellation takes place only after
ordered condensation on the complete board.
-/

namespace SkewAreaInduction

open SkewGluing

/-- The proper component, its one-sided caps, and its both-end deletion enter one
condensation identity. The four Hall placements identify the relevant minors in
physical order. The selected component need not be simple in the parent corner. -/
theorem positioned_anchor_condensation_of_hall {n l a r k p q : ℕ}
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) Lambda) (i j : Fin (n + 1))
    (L : Matrix (Fin l) (Fin l) Lambda) (A : Matrix (Fin a) (Fin a) Lambda)
    (R : Matrix (Fin r) (Fin r) Lambda) (K : Matrix (Fin k) (Fin k) Lambda)
    (P : Matrix (Fin p) (Fin p) Lambda) (Q : Matrix (Fin q) (Fin q) Lambda)
    {tail inner : ℕ} (T : Matrix (Fin tail) (Fin tail) Lambda)
    (I : Matrix (Fin inner) (Fin inner) Lambda)
    (hTL : OrderedHallSplit 1 T A L) (hIL : OrderedHallSplit 1 I K L)
    (hA : OrderedHallSplit 1 (M.submatrix Fin.succ Fin.castSucc) R T)
    (hK : OrderedHallSplit 1
      ((M.submatrix Fin.succ Fin.castSucc).submatrix i.succAbove j.succAbove) R I)
    (hP : OrderedHallSplit 1 (M.submatrix Fin.succ j.castSucc.succAbove) R P)
    (hQ : OrderedHallSplit 1 (M.submatrix i.succ.succAbove Fin.castSucc) Q L)
    (hL : L.det ≠ 0) (hR : R.det ≠ 0) :
    M.det * K.det + A.det * (M.submatrix i.succ.succAbove j.castSucc.succAbove).det =
      P.det * Q.det := by
  have h := ordered_terminal_condensation M i j
  rw [hA.determinant, hTL.determinant, hK.determinant, hIL.determinant,
    hP.determinant, hQ.determinant] at h
  simp only [Units.val_one, one_mul] at h
  apply mul_left_cancel₀ (mul_ne_zero hR hL)
  linear_combination h

open SkewCornerDescent.Matrix

/-- The row of a later Hall block lies strictly below every earlier block column. -/
theorem block_row_lt_earlier_col {n : ℕ} (P : CornerGluing.Profile n)
    {i j : Fin n} (h : interiorBlock P j < interiorBlock P i) :
    P.xi i.succ < P.zeta j.castSucc := by
  obtain ⟨k, hk, hjk, hki⟩ := exists_interiorCut_of_block_lt P i j h
  have hcut := (Finset.mem_filter.mp hk).2.2
  have hr := P.xi_strictAnti.antitone (show k.succ ≤ i.succ by
    exact Fin.le_def.mpr (Nat.succ_le_succ (Fin.le_def.mp hki)))
  have hc := P.zeta_strictAnti.antitone (show j.castSucc ≤ (previousIndex k).castSucc by
    have ht : j.val < k.val := hjk
    change j.val ≤ k.val - 1
    omega)
  exact lt_of_le_of_lt hr (hcut.trans_le hc)

set_option maxHeartbeats 600000 in
/-- An original interior block inherits the two parent beta lists on its entire
closed interval. The component's initial column and terminal row are included. -/
theorem interior_component_closed_flags {n : ℕ} (P : Profile n) (i : Fin n)
    (hi : P.zeta i.castSucc < P.xi i.succ) :
    let P' := SkewRibbonPeriod.toCornerProfile P
    let Y := interiorBlockCells P' i
    let lo := P.zeta (interiorBlockLast P' i).castSucc
    let up := P.xi (interiorBlockFirst P' i).succ
    (span Y : ℤ) = up - lo ∧
      ∀ z : ℤ, lo ≤ z → z ≤ up →
        (z ∈ SkewRibbonPeriod.betaX P.cells ↔ z - lo ∈ SkewRibbonPeriod.betaX Y) ∧
        (z ∈ SkewRibbonPeriod.betaY P.cells ↔ z - lo ∈ SkewRibbonPeriod.betaY Y) := by
  classical
  intro P' Y lo up
  let a := interiorBlockFirst P' i
  let b := interiorBlockLast P' i
  let m := interiorBlockLength P' i
  let j := interiorSliceIndex a.val m (interiorBlock_interval_bound P' i)
  let Q := interiorBlockProfile P' i hi
  let Q' : Profile m := ⟨Q.r, Q.g, Q.r_pos, Q.g_lt_castSucc, Q.g_lt_succ⟩
  obtain ⟨hx, hy⟩ := interiorSliceProfile_beta P' a.val m (interiorBlock_interval_bound P' i)
    (interiorBlock_slice_same P' i) (interiorBlock_first_nonempty P' i hi)
  have hxa (k : Fin (m + 1)) : Q'.xi k = P.xi (j k).succ - lo := by
    have he := congrFun hx k
    change Q.xi k = _ at he
    change Q.xi k = _
    rw [he]
    change P.xi (j k).succ - P.zeta (j (Fin.last m)).castSucc = P.xi (j k).succ - lo
    exact congrArg (fun u : Fin n => P.xi (j k).succ - P.zeta u.castSucc)
      (originalBlockInterval_last P' i)
  have hya (k : Fin (m + 1)) : Q'.zeta k = P.zeta (j k).castSucc - lo := by
    have he := congrFun hy k
    change Q.zeta k = _ at he
    change Q.zeta k = _
    rw [he]
    change P.zeta (j k).castSucc - P.zeta (j (Fin.last m)).castSucc = P.zeta (j k).castSucc - lo
    exact congrArg (fun u : Fin n => P.zeta (j k).castSucc - P.zeta u.castSucc)
      (originalBlockInterval_last P' i)
  have ht : Y = translate ((a.val : ℤ), lo + a.val) Q'.cells := by
    have he := interiorSliceCells_eq_translate P' a.val m (interiorBlock_interval_bound P' i)
      (interiorBlock_slice_same P' i) (interiorBlock_first_nonempty P' i hi)
    rw [originalBlockInterval_last P' i] at he
    exact he
  have hsp : (span Y : ℤ) = up - lo := by
    rw [ht, span_translate, Q'.span_cells, hxa]
    exact congrArg (fun u : Fin n => P.xi u.succ - lo) (originalBlockInterval_first P' i)
  refine ⟨hsp, ?_⟩
  intro z hz₀ hzN
  have hfirst : interiorBlock P' a = interiorBlock P' i :=
    (mem_interiorBlockFiber P' i a).mp (interiorBlockFirst_mem P' i)
  have hlast : interiorBlock P' b = interiorBlock P' i :=
    (mem_interiorBlockFiber P' i b).mp (interiorBlockLast_mem P' i)
  have lo_pos : 0 < lo := by
    have h := P.zeta_strictAnti (Fin.castSucc_lt_last b)
    rwa [P.zeta_last] at h
  have index_in (k : Fin n) (ha : a ≤ k) (hb : k ≤ b) : ∃ w, j w = k := by
    have ha' : a.val ≤ k.val := ha
    have hb' : k.val ≤ b.val := hb
    refine ⟨⟨k.val - a.val, by dsimp [m, interiorBlockLength, b, a] at *; omega⟩, ?_⟩
    apply Fin.ext
    change a.val + (k.val - a.val) = k.val
    omega
  have label_lt {k : Fin n} (hk : k < a) : interiorBlock P' k < interiorBlock P' a := by
    apply lt_of_le_of_ne (interiorBlock_mono P' hk.le)
    intro he
    have hm := (mem_interiorBlockFiber P' i k).mpr (he.trans hfirst)
    exact (not_le_of_gt hk) ((mem_interiorBlockFiber_iff P' i k).mp hm).1
  have label_gt {k : Fin n} (hk : b < k) : interiorBlock P' b < interiorBlock P' k := by
    apply lt_of_le_of_ne (interiorBlock_mono P' hk.le)
    intro he
    have hm := (mem_interiorBlockFiber P' i k).mpr (he.symm.trans hlast)
    exact (not_le_of_gt hk) ((mem_interiorBlockFiber_iff P' i k).mp hm).2
  rw [ht, SkewRibbonPeriod.mem_betaX_translate Q'.isConnectedSkew_cells,
    SkewRibbonPeriod.mem_betaY_translate Q'.isConnectedSkew_cells]
  simp only [SkewRibbonPeriod.betaX_cells, SkewRibbonPeriod.betaY_cells,
    Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · constructor
    · rintro ⟨k, rfl⟩
      have hk₀ : k ≠ 0 := fun e => by
        have h := P.xi_strictAnti (show (0 : Fin (n + 1)) < a.succ by exact Fin.succ_pos _)
        have hm : P.xi k ≤ P.xi a.succ := hzN
        rw [e] at hm
        exact (not_le_of_gt h) hm
      let u := k.pred hk₀
      have hu : u.succ = k := Fin.succ_pred _ _
      have ha : a ≤ u := by
        by_contra! h
        have h' := P.xi_strictAnti (Fin.succ_lt_succ_iff.mpr h)
        rw [hu] at h'
        exact (not_le_of_gt h') hzN
      have hb : u ≤ b := by
        by_contra! h
        have h' : P.xi u.succ < lo := block_row_lt_earlier_col P' (label_gt h)
        rw [hu] at h'
        exact (not_le_of_gt h') hz₀
      obtain ⟨w, hw⟩ := index_in u ha hb
      exact ⟨w, by rw [hxa, hw, hu]⟩
    · rintro ⟨w, hw⟩
      refine ⟨(j w).succ, ?_⟩
      rw [hxa] at hw
      omega
  · constructor
    · rintro ⟨k, rfl⟩
      have hkN : k ≠ Fin.last n := fun e => by
        have hm : lo ≤ P.zeta k := hz₀
        rw [e, P.zeta_last] at hm
        omega
      let u := k.castPred hkN
      have hu : u.castSucc = k := Fin.castSucc_castPred _ _
      have ha : a ≤ u := by
        by_contra! h
        have h' : up < P.zeta u.castSucc := block_row_lt_earlier_col P' (label_lt h)
        rw [hu] at h'
        exact (not_le_of_gt h') hzN
      have hb : u ≤ b := by
        by_contra! h
        have h' := P.zeta_strictAnti (Fin.castSucc_lt_castSucc_iff.mpr h)
        rw [hu] at h'
        exact (not_le_of_gt h') hz₀
      obtain ⟨w, hw⟩ := index_in u ha hb
      exact ⟨w, by rw [hya, hw, hu]⟩
    · rintro ⟨w, hw⟩
      refine ⟨(j w).castSucc, ?_⟩
      rw [hya] at hw
      omega

end SkewAreaInduction
