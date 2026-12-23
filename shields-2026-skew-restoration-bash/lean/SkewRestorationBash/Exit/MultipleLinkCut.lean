/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleLinkRegular
import SkewRestorationBash.CommonCut

/-!
# Square cuts of the parent restrict to the link

A square cut of the parent's flag lists at a position `p` lying between the two occurrences of the
link (every column of the earlier occurrence at least `p`, every row of the later one below `p`)
restricts to a square cut of the link's proper flag lists, even though the link pairs the flags of
the two end blocks with a shift.  The cut inequalities in the middle stretch are those of the
parent; in the end blocks all values lie on one side of the cut.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

section Cut

variable {m : ℕ} (P : SkewGluing.Profile m) {F v u n' : ℕ}

/-- **The cut transfer.**  Positions are in the parent's coordinates; the link's lists are shifted
by its last column `ζ_L`. -/
theorem link_cut_transfer (h : LinkHyps P F v u n') (p : ℤ)
    (hA : p ≤ P.zeta ⟨v, by have := h.hL; have := h.hvu; have := h.huL; omega⟩)
    (hB : P.xi ⟨u + 1, by have := h.hL; have := h.huL; omega⟩ < p)
    (hM : ∀ (j : ℕ) (hj : j + 1 < m + 1), v < j → j < u →
      (P.xi ⟨j + 1, hj⟩ < p ↔ P.zeta ⟨j, by omega⟩ < p)) (i : Fin n') :
    (linkBoard P h).row i.succ < p - P.zeta ⟨F + n' + 1, by have := h.hL; omega⟩ ↔
      (linkBoard P h).col i.castSucc < p - P.zeta ⟨F + n' + 1, by have := h.hL; omega⟩ := by
  have hL := h.hL
  have hvu := h.hvu
  have huL := h.huL
  have hFv := h.hFv
  have hi := i.isLt
  have hcol : linkColIndex F v n' = F + n' + 1 := by
    unfold linkColIndex
    have : ¬ (F + n' < v) := by omega
    simp only [this, ↓reduceIte]
  change P.xi ⟨linkRowIndex F u (i.val + 1), _⟩ - P.zeta ⟨linkColIndex F v n', _⟩ <
      p - P.zeta ⟨F + n' + 1, _⟩ ↔
    P.zeta ⟨linkColIndex F v i.val, _⟩ - P.zeta ⟨linkColIndex F v n', _⟩ <
      p - P.zeta ⟨F + n' + 1, _⟩
  have e : (⟨linkColIndex F v n', by unfold linkColIndex; split_ifs <;> omega⟩ : Fin (m + 1)) =
      ⟨F + n' + 1, by omega⟩ := Fin.ext hcol
  rw [e, sub_lt_sub_iff_right, sub_lt_sub_iff_right]
  unfold linkRowIndex linkColIndex
  by_cases h1 : F + i.val < v
  · -- the earlier block: all values at least `p`
    have h2 : F + (i.val + 1) < u := by omega
    simp only [h1, h2, ↓reduceIte]
    have hx : p ≤ P.xi ⟨F + (i.val + 1) + 1, by omega⟩ := by
      have h3 : P.zeta ⟨v, by omega⟩ ≤ P.xi ⟨v + 1, by omega⟩ := by
        have := P.zeta_le_xi_succ ⟨v, by omega⟩
        exact this
      have h4 : P.xi ⟨v + 1, by omega⟩ ≤ P.xi ⟨F + (i.val + 1) + 1, by omega⟩ :=
        P.xi_strictAnti.antitone (Fin.mk_le_mk.mpr (by omega))
      omega
    have hz : p ≤ P.zeta ⟨F + i.val, by omega⟩ := by
      have h4 : P.zeta ⟨v, by omega⟩ ≤ P.zeta ⟨F + i.val, by omega⟩ :=
        P.zeta_strictAnti.antitone (Fin.mk_le_mk.mpr (by omega))
      omega
    constructor <;> intro hh <;> omega
  · by_cases h2 : F + (i.val + 1) < u
    · simp only [h1, h2, ↓reduceIte]
      have := hM (F + (i.val + 1)) (by omega) (by omega) h2
      have e1 : F + (i.val + 1) + 1 = F + (i.val + 1) + 1 := rfl
      have e2 : (⟨F + i.val + 1, by omega⟩ : Fin (m + 1)) = ⟨F + (i.val + 1), by omega⟩ :=
        Fin.ext (by simp only; omega)
      rw [e2]
      exact this
    · simp only [h1, h2, ↓reduceIte]
      have hx : P.xi ⟨F + (i.val + 1) + 1 + 1, by omega⟩ < p := by
        have h4 : P.xi ⟨F + (i.val + 1) + 1 + 1, by omega⟩ ≤ P.xi ⟨u + 1, by omega⟩ :=
          P.xi_strictAnti.antitone (Fin.mk_le_mk.mpr (by omega))
        omega
      have hz : P.zeta ⟨F + i.val + 1, by omega⟩ < p := by
        have h3 : P.zeta ⟨u, by omega⟩ ≤ P.xi ⟨u + 1, by omega⟩ := P.zeta_le_xi_succ ⟨u, by omega⟩
        have h4 : P.zeta ⟨F + i.val + 1, by omega⟩ ≤ P.zeta ⟨u, by omega⟩ :=
          P.zeta_strictAnti.antitone (Fin.mk_le_mk.mpr (by omega))
        omega
      constructor <;> intro hh <;> omega

end Cut

section Diagram

open SkewCoframeRigidity.Coframe (rowPos colPos rowPos_cast colPos_cast)

variable {m : ℕ} (P : SkewGluing.Profile m) {F v u n' : ℕ}

/-- **The cut of the link's own diagram.**  For the link profile `Q` and a position `a` of the
link, the parent's cut at `a + ζ_L` between the two occurrences gives a physical square cut of the
link's diagram at `a`. -/
theorem link_cut_diagram (h : LinkHyps P F v u n') (Q : SkewGluing.Profile n') (a : ℕ)
    (hQx : Q.xi = (linkBoard P h).row) (hQz : Q.zeta = (linkBoard P h).col)
    (hA : (a : ℤ) + P.zeta ⟨F + n' + 1, by have := h.hL; omega⟩ ≤
      P.zeta ⟨v, by have := h.hL; have := h.hvu; have := h.huL; omega⟩)
    (hB : P.xi ⟨u + 1, by have := h.hL; have := h.huL; omega⟩ <
      (a : ℤ) + P.zeta ⟨F + n' + 1, by have := h.hL; omega⟩)
    (hM : ∀ (j : ℕ) (hj : j + 1 < m + 1), v < j → j < u →
      (P.xi ⟨j + 1, hj⟩ < (a : ℤ) + P.zeta ⟨F + n' + 1, by have := h.hL; omega⟩ ↔
        P.zeta ⟨j, by omega⟩ < (a : ℤ) + P.zeta ⟨F + n' + 1, by have := h.hL; omega⟩)) :
    HasPhysicalSquareCutBefore Q.cells a := by
  have hdef : HasPhysicalSquareCutBefore Q.cells a =
      HasSquareCutBefore (rowPos (profileBetaDiagram Q)) (colPos (profileBetaDiagram Q)) a := by
    unfold HasPhysicalSquareCutBefore
    rw [SkewGluing.cellProfile_cells]
  rw [hdef]
  intro i
  have hlast : Q.zeta (Fin.last n') = 0 := by
    rw [hQz]; exact sublistBoard_last_col _ _ _ _ _ _
  have hr : (rowPos (profileBetaDiagram Q) i : ℤ) = Q.xi i.succ := by
    rw [rowPos_cast]; change Q.xi i.succ - Q.zeta (Fin.last n') = _; rw [hlast, sub_zero]
  have hc : (colPos (profileBetaDiagram Q) i : ℤ) = Q.zeta i.castSucc := by
    rw [colPos_cast]; change Q.zeta i.castSucc - Q.zeta (Fin.last n') = _; rw [hlast, sub_zero]
  have key := link_cut_transfer P h ((a : ℤ) + P.zeta ⟨F + n' + 1, by have := h.hL; omega⟩) hA hB hM i
  rw [add_sub_cancel_right, ← hQx, ← hQz] at key
  rw [← Nat.cast_lt (α := ℤ), ← Nat.cast_lt (α := ℤ), hr, hc]
  exact key

end Diagram

end SkewRestorationBash
