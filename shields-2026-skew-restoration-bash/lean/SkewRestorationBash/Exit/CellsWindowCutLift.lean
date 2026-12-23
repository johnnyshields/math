/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsWindowCut
import SkewRestorationBash.Exit.CellsWindowTurn
import SkewRestorationBash.Exit.MultipleCutCount
import SkewRestorationBash.Exit.RibbonOrdinaryAsymFlagWords

/-!
# From a window prefix count to a cut of the whole

A strict cut of the whole at `g p` and equally many rows and columns of the window board below `s`
give a strict cut at `g p + s` (`square_cut_extend`): the proper flags of the whole that lie in
`[g p, g p + s)` are the words of the window.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section Lift

variable {n : ℕ}

/-- **A physical cut is a cut of the proper flags of the whole, and conversely.** -/
theorem physical_cut_iff_proper {D : Diagram} (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (L : ℕ) :
    HasPhysicalSquareCutBefore D L ↔
      HasSquareCutBefore (fun i => (wholeProperRows (cellProfile D).2 hT i).val)
        (fun j => (wholeProperCols (cellProfile D).2 hT j).val) L := by
  constructor
  · exact wt_cut_forward L hT
  · intro h
    let S := (cellProfile D).2
    let B := SkewAreaInduction.profileBetaDiagram S
    intro i
    have hr := SkewCoframeRigidity.Coframe.rowPos_cast B i
    have hk := SkewCoframeRigidity.Coframe.colPos_cast B i
    change (SkewCoframeRigidity.Coframe.rowPos B i : ℤ) =
      wholeProperRowFlags S i - S.zeta (Fin.last _) at hr
    change (SkewCoframeRigidity.Coframe.colPos B i : ℤ) =
      wholeProperColFlags S i - S.zeta (Fin.last _) at hk
    rw [S.zeta_last, sub_zero] at hr hk
    have hri : (wholeProperRows S hT i).val = SkewCoframeRigidity.Coframe.rowPos B i := by
      exact_mod_cast (whole_proper_row_int S hT i).trans hr.symm
    have hci : (wholeProperCols S hT i).val = SkewCoframeRigidity.Coframe.colPos B i := by
      exact_mod_cast (whole_proper_col_int S hT i).trans hk.symm
    have h' : (wholeProperRows S hT i).val < L ↔ (wholeProperCols S hT i).val < L := h i
    rw [hri, hci] at h'
    exact h'

/-- Counting the entries of a strictly decreasing flag list that fall in a window of words. -/
theorem card_window_flags {m a w s : ℕ} (e : Fin m → ℕ) (he : Function.Injective e)
    (S : Finset (Fin (w + 1))) (Q : ℕ → Prop) [DecidablePred Q]
    (hS : ∀ x : Fin (w + 1), x ∈ S ↔ Q (a + x.val))
    (hrange : ∀ y : ℕ, a ≤ y → y < a + s → ((∃ i, e i = y) ↔ Q y)) (hs : s ≤ w + 1) :
    (Finset.univ.filter fun i : Fin m => a ≤ e i ∧ e i < a + s).card =
      (S.filter fun x => x.val < s).card := by
  classical
  refine Finset.card_bij (fun i hi => ⟨(e i) - a, by
      have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_
  · intro i hi
    have h := (Finset.mem_filter.mp hi).2
    simp only [Finset.mem_filter, hS]
    refine ⟨?_, by show e i - a < s; omega⟩
    have := (hrange (e i) h.1 h.2).mp ⟨i, rfl⟩
    simpa [Nat.add_sub_cancel' h.1] using this
  · intro i hi j hj hij
    have h1 := (Finset.mem_filter.mp hi).2
    have h2 := (Finset.mem_filter.mp hj).2
    have : e i - a = e j - a := congrArg Fin.val hij
    exact he (by omega)
  · intro x hx
    have hx' := Finset.mem_filter.mp hx
    have hQ := (hS x).mp hx'.1
    have hxs := hx'.2
    obtain ⟨i, hi⟩ := (hrange (a + x.val) (by omega) (by omega)).mpr hQ
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩, ?_⟩
    apply Fin.ext
    simp only
    omega

open Classical in
/-- **A window prefix count extends a strict cut of the whole.** -/
theorem window_cut_lift {D : Diagram} (hD : IsConnectedSkew D) {p g w s : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hg : 1 ≤ g) (hp : 0 < p)
    (hfit : g * p + 0 + (w + 1) ≤ n + 1) (hs : s ≤ w + 1)
    (c₀ : HasPhysicalSquareCutBefore D (g * p))
    (W : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hrows : ∀ i : Fin (w + 1), i ∈ W.rows ↔ Xw D ((g * p + 0 + i.val : ℕ) : ℤ) = 1)
    (hcols : ∀ i : Fin (w + 1), i ∈ W.cols ↔ Yw D ((g * p + 0 + i.val : ℕ) : ℤ) = 1)
    (hcount : (W.rows.filter fun i => i.val < s).card = (W.cols.filter fun i => i.val < s).card) :
    HasPhysicalSquareCutBefore D (g * p + s) := by
  rw [physical_cut_iff_proper hT]
  set P := (cellProfile D).2 with hP
  have hrA : StrictAnti (fun i => (wholeProperRows P hT i).val) := by
    intro i j hij
    have := P.minor_strictAnti.1 hij
    have h1 := whole_proper_row_int P hT i
    have h2 := whole_proper_row_int P hT j
    have : ((wholeProperRows P hT j).val : ℤ) < ((wholeProperRows P hT i).val : ℤ) := by
      rw [h1, h2]; exact this
    exact_mod_cast this
  have hcA : StrictAnti (fun i => (wholeProperCols P hT i).val) := by
    intro i j hij
    have := P.minor_strictAnti.2 hij
    have h1 := whole_proper_col_int P hT i
    have h2 := whole_proper_col_int P hT j
    have : ((wholeProperCols P hT j).val : ℤ) < ((wholeProperCols P hT i).val : ℤ) := by
      rw [h1, h2]; exact this
    exact_mod_cast this
  have h₀ := (physical_cut_iff_proper hT _).mp c₀
  refine square_cut_extend _ _ hrA hcA (Nat.le_add_right _ _) h₀ ?_
  have a1 : 1 ≤ g * p := Nat.mul_pos hg hp
  have r1 := card_window_flags (a := g * p + 0) (s := s) (fun i => (wholeProperRows P hT i).val)
    (fun i j h => (wholeProperRows P hT).injective (Fin.ext h)) W.rows
    (fun y => Xw D (y : ℤ) = 1)
    (fun x => by simpa using hrows x)
    (fun y hy1 hy2 => by
      have := proper_row_mem_iff_Xw D hD hT (p := y) (by omega) (by omega) (by omega)
      constructor
      · rintro ⟨i, hi⟩
        exact this.mp ⟨i, Fin.ext hi⟩
      · intro hx
        obtain ⟨i, hi⟩ := this.mpr hx
        exact ⟨i, congrArg Fin.val hi⟩) hs
  have c1 := card_window_flags (a := g * p + 0) (s := s) (fun i => (wholeProperCols P hT i).val)
    (fun i j h => (wholeProperCols P hT).injective (Fin.ext h)) W.cols
    (fun y => Yw D (y : ℤ) = 1)
    (fun x => by simpa using hcols x)
    (fun y hy1 hy2 => by
      have := proper_col_mem_iff_Yw D hD hT (p := y) (by omega) (by omega) (by omega)
      constructor
      · rintro ⟨i, hi⟩
        exact this.mp ⟨i, Fin.ext hi⟩
      · intro hx
        obtain ⟨i, hi⟩ := this.mpr hx
        exact ⟨i, congrArg Fin.val hi⟩) hs
  simp only [Nat.add_zero] at r1 c1
  rw [r1, c1]
  exact hcount

end Lift

end SkewRestorationBash
