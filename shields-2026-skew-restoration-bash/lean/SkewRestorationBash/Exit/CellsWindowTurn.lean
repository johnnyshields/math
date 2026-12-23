/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailGridDuality
import SkewRestorationBash.Exit.OneTailPaddedBridge
import SkewRestorationBash.Exit.PaddedStrideEdge
import SkewRestorationBash.Exit.CellsThreeBandStatement

/-!
# The frame turn of a head window at one grid

For a read `D` with `n + 1 = M p + w`, the head window at grid `j`, `1 ≤ j ≤ M - 1`, turns under
the frame of the two cap gauges into the head window of the half-turned read at grid `M - j`, from
the four strict cuts at the window ends alone.  The range `1 ≤ j ≤ M - 1` is exactly where both
windows end at or before `n`, so that the padded and unpadded wholes agree
(`padded_window_eq_unpadded`).  No cut of any other grid is used, so the statement applies at a grid
where the read is free and says nothing about an occupied one.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section WindowTurn

variable {n : ℕ}

theorem wt_cut_forward {D : Diagram} (L : ℕ)
    (hD : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (h : HasPhysicalSquareCutBefore D L) :
    HasSquareCutBefore (fun i => (wholeProperRows (cellProfile D).2 hD i).val)
      (fun j => (wholeProperCols (cellProfile D).2 hD j).val) L := by
  let S := (cellProfile D).2
  let B := SkewAreaInduction.profileBetaDiagram S
  have hc : HasSquareCutBefore (SkewCoframeRigidity.Coframe.rowPos B)
      (SkewCoframeRigidity.Coframe.colPos B) L := h
  intro i
  have hr := SkewCoframeRigidity.Coframe.rowPos_cast B i
  have hk := SkewCoframeRigidity.Coframe.colPos_cast B i
  change (SkewCoframeRigidity.Coframe.rowPos B i : ℤ) =
    wholeProperRowFlags S i - S.zeta (Fin.last _) at hr
  change (SkewCoframeRigidity.Coframe.colPos B i : ℤ) =
    wholeProperColFlags S i - S.zeta (Fin.last _) at hk
  rw [S.zeta_last, sub_zero] at hr hk
  have hri : (wholeProperRows S hD i).val = SkewCoframeRigidity.Coframe.rowPos B i := by
    exact_mod_cast (whole_proper_row_int S hD i).trans hr.symm
  have hci : (wholeProperCols S hD i).val = SkewCoframeRigidity.Coframe.colPos B i := by
    exact_mod_cast (whole_proper_col_int S hD i).trans hk.symm
  change (wholeProperRows S hD i).val < L ↔ (wholeProperCols S hD i).val < L
  rw [hri, hci]
  exact hc i

theorem wt_cut_back {D : Diagram} (hD : IsConnectedSkew D) (L : ℕ)
    (q : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (h : HasPhysicalSquareCutBefore (rotate D) L) :
    HasSquareCutBefore
      (fun i => (wholeProperRows (cellProfile D).2.rotate
        ((profile_rotate_top (cellProfile D).2).trans q) i).val)
      (fun i => (wholeProperCols (cellProfile D).2.rotate
        ((profile_rotate_top (cellProfile D).2).trans q) i).val) L := by
  let A := (cellProfile D).2
  let q' := (profile_rotate_top A).trans q
  have e := cellProfile_rotate hD
  let B := SkewAreaInduction.profileBetaDiagram A.rotate
  have hB : HasSquareCutBefore (SkewCoframeRigidity.Coframe.rowPos B)
      (SkewCoframeRigidity.Coframe.colPos B) L := by
    let cut (P : Σ k, Profile k) :=
      HasSquareCutBefore (SkewCoframeRigidity.Coframe.rowPos
        (SkewAreaInduction.profileBetaDiagram P.2))
        (SkewCoframeRigidity.Coframe.colPos (SkewAreaInduction.profileBetaDiagram P.2)) L
    change cut (cellProfile (rotate D)) at h
    rw [e] at h
    exact h
  have hr (i : Fin (cellProfile D).1) :
      (wholeProperRows A.rotate q' i).val = SkewCoframeRigidity.Coframe.rowPos B i := by
    have h := SkewCoframeRigidity.Coframe.rowPos_cast B i
    change (SkewCoframeRigidity.Coframe.rowPos B i : ℤ) =
      wholeProperRowFlags A.rotate i - A.rotate.zeta (Fin.last _) at h
    rw [A.rotate.zeta_last, sub_zero] at h
    exact_mod_cast (whole_proper_row_int A.rotate q' i).trans h.symm
  have hc (i : Fin (cellProfile D).1) :
      (wholeProperCols A.rotate q' i).val = SkewCoframeRigidity.Coframe.colPos B i := by
    have h := SkewCoframeRigidity.Coframe.colPos_cast B i
    change (SkewCoframeRigidity.Coframe.colPos B i : ℤ) =
      wholeProperColFlags A.rotate i - A.rotate.zeta (Fin.last _) at h
    rw [A.rotate.zeta_last, sub_zero] at h
    exact_mod_cast (whole_proper_col_int A.rotate q' i).trans h.symm
  intro i
  change (wholeProperRows A.rotate q' i).val < L ↔ (wholeProperCols A.rotate q' i).val < L
  rw [hr, hc]
  exact hB i

theorem wt_normalized_rotate {D : Diagram} (hD : IsConnectedSkew D)
    (h : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hr : (cellProfile (rotate D)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    (wholePhysicalCoframeCap (cellProfile (rotate D)).2 hr).normalized =
      (wholePhysicalCoframeCap (cellProfile D).2.rotate
        ((profile_rotate_top (cellProfile D).2).trans h)).normalized := by
  have hP := cellProfile_rotate hD
  generalize cellProfile (rotate D) = P at hP hr ⊢
  subst P
  rfl

/-- **The frame turn of a head window.**  For `1 ≤ j ≤ M - 1`, the four strict cuts at the ends of the
window at `j p` of the read and of the window at `(M - j) p` of its half-turn give
`ψ (headWin D j) = headWin (rotate D) (M - j)` for any two units whose coefficients are those of the
two own gauges through degree `w`. -/
theorem head_window_turn {D : Diagram} (hD : IsConnectedSkew D) {M p w j : ℕ}
    (hSpan : n + 1 = M * p + w) (hp : 0 < p) (hj1 : 1 ≤ j) (hjM : j < M)
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hrT : (cellProfile (rotate D)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (cA : HasPhysicalSquareCutBefore D (j * p))
    (cB : HasPhysicalSquareCutBefore D (j * p + (w + 1)))
    (cA' : HasPhysicalSquareCutBefore (rotate D) ((M - j) * p))
    (cB' : HasPhysicalSquareCutBefore (rotate D) ((M - j) * p + (w + 1)))
    (g g' : (PowerSeries CohField)ˣ)
    (hg : ∀ i ≤ w, (paddedWholeCoframeCap (cellProfile D).2 hT).coefficients i =
      PowerSeries.coeff i (g : PowerSeries CohField))
    (hh : ∀ i ≤ w, (paddedWholeCoframeCap (cellProfile D).2.rotate
      ((profile_rotate_top (cellProfile D).2).trans hT)).coefficients i =
      PowerSeries.coeff i (g' : PowerSeries CohField)) :
    ordinaryCapFrameTurn g' g (headWin hT p w j) = headWin hrT p w (M - j) := by
  have hjp : j * p + p ≤ M * p := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right p hjM
  have hMjp : (M - j) * p + p ≤ M * p := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right p (by omega)
  have hA : j * p + (w + 1) ≤ n + 1 + 1 := by omega
  have hB : (M - j) * p + (w + 1) ≤ n + 1 + 1 := by omega
  have hA0 : j * p + 0 + (w + 1) ≤ n + 1 := by omega
  have hB0 : (M - j) * p + 0 + (w + 1) ≤ n + 1 := by omega
  have hab : j * p + (M - j) * p + w = n + 1 := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' hjM.le]; omega
  have key := padded_whole_window_duality (cellProfile D).2 hT hA hB hab g g' hg hh
    (padded_negativeInverse_cut _ _ _ (wt_cut_forward _ hT cA))
    (padded_negativeInverse_cut _ _ _ (wt_cut_forward _ hT cB))
    (padded_negativeInverse_cut _ _ _ (wt_cut_back hD _ hT cA'))
    (padded_negativeInverse_cut _ _ _ (wt_cut_back hD _ hT cB'))
  have e1 := padded_window_eq_unpadded (cellProfile D).2 hT hA (by omega : j * p + (w + 1) ≤ n + 1)
  have e2 := padded_window_eq_unpadded (cellProfile D).2.rotate
    ((profile_rotate_top (cellProfile D).2).trans hT) hB
    (by omega : (M - j) * p + (w + 1) ≤ n + 1)
  rw [e1, e2] at key
  unfold headWin cellsWin
  simp only [hA0, hB0, ↓reduceDIte]
  rw [wt_normalized_rotate hD hT hrT]
  exact key

end WindowTurn

end SkewRestorationBash
