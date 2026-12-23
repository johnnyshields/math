/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryOneTailEntrance

/-!
# The local read of an original window at a width below the span of its grid

`ordinary_one_tail_actual_local_read` states the two local square boards of an original read
under `N + 1 = M * p + w`, but uses that equality only for the bound `j * p + (w + 1) ≤ N + 1`.
The same read holds at any width `w < p` once `M * p ≤ N + 1`, so a window of width `B` below the
width of the whole grid is a local square board of its own.

Sorry-free.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField colPos colPos_cast rowPos rowPos_cast)

section Window

variable {N M p w : ℕ}

/-- The three square cuts a pin window of width `w` at pin `j` uses: before its own width, before
the pin, and after the pin window. -/
def TtsPinCuts (D : Diagram) (p w j : ℕ) : Prop :=
  HasPhysicalSquareCutBefore D (w + 1) ∧ HasPhysicalSquareCutBefore D (j * p) ∧
    HasPhysicalSquareCutBefore D (j * p + w + 1)

theorem tts_band_bound (hN : M * p ≤ N + 1)
    (hp : w < p) {j : ℕ} (hj : j < M) : j * p + (w + 1) ≤ N + 1 := by
  have hle := Nat.mul_le_mul_right p (show j + 1 ≤ M by omega)
  rw [Nat.add_mul, one_mul] at hle
  omega

theorem tts_band_eq (D : NoTailRead N) {j : ℕ}
    (hh : j * p + (w + 1) ≤ N + 1) :
    oneTailBand D p w j = D.Q.submatrix (strideWindow hh) (strideWindow hh) :=
  dite_eq_left hh

theorem tts_profile_flag_cut {r a : ℕ} (P : Profile r)
    (hP : P.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hc : HasSquareCutBefore (rowPos (profileBetaDiagram P)) (colPos (profileBetaDiagram P)) a) :
    HasSquareCutBefore (fun i => (wholeProperRows P hP i).val)
      (fun i => (wholeProperCols P hP i).val) a := by
  intro i
  have hr := rowPos_cast (profileBetaDiagram P) i
  have hcol := colPos_cast (profileBetaDiagram P) i
  change (rowPos (profileBetaDiagram P) i : ℤ) =
    wholeProperRowFlags P i - P.zeta (Fin.last r) at hr
  change (colPos (profileBetaDiagram P) i : ℤ) =
    wholeProperColFlags P i - P.zeta (Fin.last r) at hcol
  rw [P.zeta_last, sub_zero] at hr hcol
  have hR : (wholeProperRows P hP i).val = rowPos (profileBetaDiagram P) i :=
    Int.ofNat_inj.mp ((whole_proper_row_int P hP i).trans hr.symm)
  have hC : (wholeProperCols P hP i).val = colPos (profileBetaDiagram P) i :=
    Int.ofNat_inj.mp ((whole_proper_col_int P hP i).trans hcol.symm)
  change (wholeProperRows P hP i).val < a ↔ (wholeProperCols P hP i).val < a
  rw [hR, hC]
  exact hc i

theorem tts_one_tail_local_read (D : NoTailRead N)
    (hN : M * p ≤ N + 1) (hp : w < p)
    {j : ℕ} (hj : 0 < j) (hjM : j < M) (hc : TtsPinCuts D.diagram p w j) :
    let h₀ : 0 + (w + 1) ≤ N + 1 := by
      simpa only [Nat.zero_mul] using tts_band_bound hN hp (j := 0) (by omega)
    let hj' := tts_band_bound hN hp hjM
    let P := (cellProfile D.diagram).2
    ∃ (m n : ℕ) (L : BiasLocalRead w m n),
      (∀ x : Fin (w + 1),
        (strideWindow h₀ x ∈ Set.range (wholeProperRows P D.top) ↔ x ∈ Set.range L.cap.rows) ∧
        (strideWindow h₀ x ∈ Set.range (wholeProperCols P D.top) ↔ x ∈ Set.range L.cap.cols)) ∧
      (∀ x : Fin (w + 1),
        (strideWindow hj' x ∈ Set.range (wholeProperRows P D.top) ↔ x ∈ Set.range L.head.rows) ∧
        (strideWindow hj' x ∈ Set.range (wholeProperCols P D.top) ↔ x ∈ Set.range L.head.cols)) ∧
      oneTailBand D p w j = L.normalizedHead ordinaryPhysicalBiasEval := by
  intro h₀ hj' P
  let r := wholeProperRows P D.top
  let c := wholeProperCols P D.top
  have hR : StrictAnti r := by
    intro i k hi
    have hr := P.xi_strictAnti (show i.succ < k.succ from by
      have h := Fin.lt_def.mp hi
      exact Fin.lt_def.mpr (by simpa only [Fin.val_succ] using Nat.add_lt_add_right h 1))
    have hri := whole_proper_row_int P D.top i
    have hrk := whole_proper_row_int P D.top k
    change ((r i).val : ℤ) = P.xi i.succ at hri
    change ((r k).val : ℤ) = P.xi k.succ at hrk
    exact Fin.lt_def.mpr (by omega)
  have hC : StrictAnti c := by
    intro i k hi
    have hr := P.zeta_strictAnti (show i.castSucc < k.castSucc from Fin.lt_def.mpr
      (Fin.lt_def.mp hi))
    have hci := whole_proper_col_int P D.top i
    have hck := whole_proper_col_int P D.top k
    change ((c i).val : ℤ) = P.zeta i.castSucc at hci
    change ((c k).val : ℤ) = P.zeta k.castSucc at hck
    exact Fin.lt_def.mpr (by omega)
  have hfeas (i) : c i ≤ r i := by
    have h := P.zeta_le_xi_succ i
    have hr := whole_proper_row_int P D.top i
    have hcol := whole_proper_col_int P D.top i
    change ((r i).val : ℤ) = P.xi i.succ at hr
    change ((c i).val : ℤ) = P.zeta i.castSucc at hcol
    exact Fin.le_def.mpr (by omega)
  have hzero : HasSquareCutBefore (fun i => (r i).val) (fun i => (c i).val) 0 := by
    intro i
    simp
  have hR₀ : HasSquareCutBefore (fun i => (r i).val) (fun i => (c i).val) (w + 1) := by
    apply tts_profile_flag_cut P D.top
    change HasPhysicalSquareCutBefore D.diagram (w + 1)
    exact hc.1
  have hLj := tts_profile_flag_cut P D.top hc.2.1
  have hRj : HasSquareCutBefore (fun i => (r i).val) (fun i => (c i).val)
      (j * p + (w + 1)) := by
    apply tts_profile_flag_cut P D.top
    change HasPhysicalSquareCutBefore D.diagram (j * p + (w + 1))
    simpa only [Nat.add_assoc] using hc.2.2
  obtain ⟨m, A, hA⟩ := one_tail_matched_weak_window r c hR hC hfeas h₀ hzero
    (by simpa only [Nat.zero_add] using hR₀)
  obtain ⟨n, B, hB⟩ := one_tail_matched_weak_window r c hR hC hfeas hj' hLj hRj
  have ha : ∀ i, A.cols i ≠ 0 := by
    intro i hi
    obtain ⟨k, hk⟩ := (hA 0).2.mpr ⟨i, hi⟩
    exact whole_proper_cols_ne_zero P D.top k (hk.trans (Fin.ext rfl))
  let L : BiasLocalRead w m n := ⟨A, B, ha⟩
  refine ⟨m, n, L, hA, hB, ?_⟩
  rw [tts_band_eq D hj']
  exact ordinary_driver_window_of_whole_flags r c (wholeProperInverse P)
    (whole_proper_cols_ne_zero P D.top) (j * p)
    (whole_proper_inverse_laws P D.top).1 (whole_proper_inverse_laws P D.top).2
    h₀ hj' hR₀ hLj hRj L (fun x => (hA x).1) (fun x => (hA x).2)
    (fun x => (hB x).1) (fun x => (hB x).2)

end Window

end SkewRestorationBash
