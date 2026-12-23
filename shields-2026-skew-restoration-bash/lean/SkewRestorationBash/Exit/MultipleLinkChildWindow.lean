/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleLinkChild
import SkewRestorationBash.Exit.MultipleChildWindow

/-!
# The residue window of a regular child inside a link

A regular high child of the parent lying strictly between two occurrences of the selected prime is
an interior component of the link's diagram.  The parent's cuts at its start and end restrict to the
link, and the link's proper cofactor is regular at the selected prime, so the child is a
`ResidueChildWindow` of the link at its own offset.  The monotonicity inequalities that place the
two cuts between the end blocks are proved here from the child's own cut inequalities.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix

section Ineq

variable {m : ℕ} (P : SkewGluing.Profile m) {F v u n' : ℕ}

/-- The start cut `p = ζ_l` of the child satisfies the three side conditions of the link cut. -/
theorem child_cut_start (h : LinkHyps P F v u n') {l : ℕ} (hvl : v < l) (hlu : l < u)
    (hcutl : P.xi ⟨l + 2, by have := h.hL; have := h.huL; omega⟩ <
      P.zeta ⟨l, by have := h.hL; have := h.huL; omega⟩) :
    P.zeta ⟨l, by have := h.hL; have := h.huL; omega⟩ ≤
        P.zeta ⟨v, by have := h.hL; have := h.hvu; have := h.huL; omega⟩ ∧
      P.xi ⟨u + 1, by have := h.hL; have := h.huL; omega⟩ <
        P.zeta ⟨l, by have := h.hL; have := h.huL; omega⟩ ∧
      ∀ (j : ℕ) (hj : j + 1 < m + 1), v < j → j < u →
        (P.xi ⟨j + 1, hj⟩ < P.zeta ⟨l, by have := h.hL; have := h.huL; omega⟩ ↔
          P.zeta ⟨j, by omega⟩ < P.zeta ⟨l, by have := h.hL; have := h.huL; omega⟩) := by
  have hL := h.hL
  have huL := h.huL
  refine ⟨?_, ?_, ?_⟩
  · exact P.zeta_strictAnti.antitone (Fin.mk_le_mk.mpr (by omega))
  · have : P.xi ⟨u + 1, by omega⟩ ≤ P.xi ⟨l + 2, by omega⟩ :=
      P.xi_strictAnti.antitone (Fin.mk_le_mk.mpr (by omega))
    exact lt_of_le_of_lt this hcutl
  · intro j hj hvj hju
    by_cases hjl : j ≤ l
    · have h1 : P.zeta ⟨l, by omega⟩ ≤ P.xi ⟨l + 1, by omega⟩ := P.zeta_le_xi_succ ⟨l, by omega⟩
      have h2 : P.xi ⟨l + 1, by omega⟩ ≤ P.xi ⟨j + 1, hj⟩ :=
        P.xi_strictAnti.antitone (Fin.mk_le_mk.mpr (by omega))
      have h3 : P.zeta ⟨l, by omega⟩ ≤ P.zeta ⟨j, by omega⟩ :=
        P.zeta_strictAnti.antitone (Fin.mk_le_mk.mpr (by omega))
      constructor <;> intro hh <;> omega
    · have h1 : P.xi ⟨j + 1, hj⟩ ≤ P.xi ⟨l + 2, by omega⟩ :=
        P.xi_strictAnti.antitone (Fin.mk_le_mk.mpr (by omega))
      have h2 : P.zeta ⟨j, by omega⟩ < P.zeta ⟨l, by omega⟩ :=
        P.zeta_strictAnti (Fin.mk_lt_mk.mpr (by omega))
      constructor <;> intro hh <;> omega

/-- The end cut `p = ξ_{f+1} + 1` of the child satisfies the three side conditions. -/
theorem child_cut_end (h : LinkHyps P F v u n') {f : ℕ} (hvf : v < f) (hfu : f < u)
    (hcutf : P.xi ⟨f + 1, by have := h.hL; have := h.huL; omega⟩ <
      P.zeta ⟨f - 1, by have := h.hL; have := h.huL; omega⟩) :
    P.xi ⟨f + 1, by have := h.hL; have := h.huL; omega⟩ + 1 ≤
        P.zeta ⟨v, by have := h.hL; have := h.hvu; have := h.huL; omega⟩ ∧
      P.xi ⟨u + 1, by have := h.hL; have := h.huL; omega⟩ <
        P.xi ⟨f + 1, by have := h.hL; have := h.huL; omega⟩ + 1 ∧
      ∀ (j : ℕ) (hj : j + 1 < m + 1), v < j → j < u →
        (P.xi ⟨j + 1, hj⟩ < P.xi ⟨f + 1, by have := h.hL; have := h.huL; omega⟩ + 1 ↔
          P.zeta ⟨j, by omega⟩ < P.xi ⟨f + 1, by have := h.hL; have := h.huL; omega⟩ + 1) := by
  have hL := h.hL
  have huL := h.huL
  refine ⟨?_, ?_, ?_⟩
  · have : P.zeta ⟨f - 1, by omega⟩ ≤ P.zeta ⟨v, by omega⟩ :=
      P.zeta_strictAnti.antitone (Fin.mk_le_mk.mpr (by omega))
    omega
  · have : P.xi ⟨u + 1, by omega⟩ ≤ P.xi ⟨f + 1, by omega⟩ :=
      P.xi_strictAnti.antitone (Fin.mk_le_mk.mpr (by omega))
    omega
  · intro j hj hvj hju
    by_cases hjf : j < f
    · have h1 : P.xi ⟨f + 1, by omega⟩ < P.xi ⟨f, by omega⟩ :=
        P.xi_strictAnti (Fin.mk_lt_mk.mpr (by omega))
      have h2 : P.xi ⟨f, by omega⟩ ≤ P.xi ⟨j + 1, hj⟩ :=
        P.xi_strictAnti.antitone (Fin.mk_le_mk.mpr (by omega))
      have h3 : P.zeta ⟨f - 1, by omega⟩ ≤ P.zeta ⟨j, by omega⟩ :=
        P.zeta_strictAnti.antitone (Fin.mk_le_mk.mpr (by omega))
      constructor <;> intro hh <;> omega
    · have h1 : P.xi ⟨j + 1, hj⟩ ≤ P.xi ⟨f + 1, by omega⟩ :=
        P.xi_strictAnti.antitone (Fin.mk_le_mk.mpr (by omega))
      have h2 : P.zeta ⟨j, by omega⟩ ≤ P.zeta ⟨f, by omega⟩ :=
        P.zeta_strictAnti.antitone (Fin.mk_le_mk.mpr (by omega))
      have h3 : P.zeta ⟨f, by omega⟩ ≤ P.xi ⟨f + 1, by omega⟩ := P.zeta_le_xi_succ ⟨f, by omega⟩
      constructor <;> intro hh <;> omega

end Ineq

section Values

variable {m : ℕ} (P : SkewGluing.Profile m) {F v u n' : ℕ}

theorem linkQ_zeta (h : LinkHyps P F v u n') (Q : SkewGluing.Profile n')
    (hQz : Q.zeta = (linkBoard P h).col) (k : Fin n') :
    Q.zeta k.castSucc = P.zeta ⟨linkColIndex F v k.val, by
        have := h.hL; have := k.isLt; unfold linkColIndex; split_ifs <;> omega⟩ -
      P.zeta ⟨F + n' + 1, by have := h.hL; omega⟩ := by
  have hL := h.hL
  have hvu := h.hvu
  have huL := h.huL
  have hcol : linkColIndex F v n' = F + n' + 1 := by
    unfold linkColIndex
    have : ¬ (F + n' < v) := by omega
    simp only [this, ↓reduceIte]
  have e : (⟨linkColIndex F v n', by unfold linkColIndex; split_ifs <;> omega⟩ : Fin (m + 1)) =
      ⟨F + n' + 1, by omega⟩ := Fin.ext hcol
  rw [hQz]
  change P.zeta ⟨linkColIndex F v k.val, _⟩ - P.zeta ⟨linkColIndex F v n', _⟩ = _
  rw [e]

theorem linkQ_xi (h : LinkHyps P F v u n') (Q : SkewGluing.Profile n')
    (hQx : Q.xi = (linkBoard P h).row) (k : Fin n') :
    Q.xi k.succ = P.xi ⟨linkRowIndex F u (k.val + 1), by
        have := h.hL; have := k.isLt; unfold linkRowIndex; split_ifs <;> omega⟩ -
      P.zeta ⟨F + n' + 1, by have := h.hL; omega⟩ := by
  have hL := h.hL
  have hvu := h.hvu
  have huL := h.huL
  have hcol : linkColIndex F v n' = F + n' + 1 := by
    unfold linkColIndex
    have : ¬ (F + n' < v) := by omega
    simp only [this, ↓reduceIte]
  have e : (⟨linkColIndex F v n', by unfold linkColIndex; split_ifs <;> omega⟩ : Fin (m + 1)) =
      ⟨F + n' + 1, by omega⟩ := Fin.ext hcol
  rw [hQx]
  change P.xi ⟨linkRowIndex F u (k.val + 1), _⟩ - P.zeta ⟨linkColIndex F v n', _⟩ = _
  rw [e]

end Values

section Window

variable {m : ℕ} (P : SkewGluing.Profile m) {F v u n' : ℕ}

/-- **The residue window of a regular child of the parent inside the link.**  The child is the
interior component of the link's diagram at offset `a = ζ_l − ζ_L`, and the parent's cuts at its
start and end restrict to the link. -/
theorem link_child_residue_window {X : Diagram} {hX : IsConnectedSkew X}
    (c : SelectedCoordinate X hX) (h : LinkHyps P F v u n') (Q : SkewGluing.Profile n')
    (hQx : Q.xi = (linkBoard P h).row) (hQz : Q.zeta = (linkBoard P h).col)
    (hreg : c.residueMap (MvPolynomial.pderiv (SkewRibbonPeriod.toCornerProfile Q).topVar
      (SkewRibbonPeriod.toCornerProfile Q).schur) ≠ 0)
    {f l : ℕ} (hfl : f ≤ l) (hvf : v < f) (hlu : l < u)
    (hcutf : P.xi ⟨f + 1, by have := h.hL; have := h.huL; omega⟩ <
      P.zeta ⟨f - 1, by have := h.hL; have := h.huL; omega⟩)
    (hcutl : P.xi ⟨l + 2, by have := h.hL; have := h.huL; omega⟩ <
      P.zeta ⟨l, by have := h.hL; have := h.huL; omega⟩)
    (hin : ∀ (j : ℕ) (hj : j + 1 < m + 1), f < j → j ≤ l →
      P.zeta ⟨j - 1, by omega⟩ ≤ P.xi ⟨j + 1, hj⟩)
    (hgen : P.zeta ⟨f, by have := h.hL; have := h.huL; omega⟩ <
      P.xi ⟨f + 1, by have := h.hL; have := h.huL; omega⟩) :
    ∃ (a d : ℕ), (a : ℤ) = P.zeta ⟨l, by have := h.hL; have := h.huL; omega⟩ -
          P.zeta ⟨F + n' + 1, by have := h.hL; omega⟩ ∧
      (d : ℤ) = P.xi ⟨f + 1, by have := h.hL; have := h.huL; omega⟩ -
          P.zeta ⟨l, by have := h.hL; have := h.huL; omega⟩ ∧
      ∃ (R S : Fin (interiorBlockLength (SkewRibbonPeriod.toCornerProfile Q)
            ⟨f - F - 1, by have := h.hFv; have := h.huL; omega⟩ + 1) ↪ Fin (d + 1))
        (W : ResidueChildWindow c ((SkewRibbonPeriod.toCornerProfile Q).topVar + 1) (d + 1)
          (Fin n') (Fin (interiorBlockLength (SkewRibbonPeriod.toCornerProfile Q)
            ⟨f - F - 1, by have := h.hFv; have := h.huL; omega⟩ + 1)) R S),
        W.start = a ∧
        W.rows = (Fin.succEmb n').trans (residueProbeRows (SkewRibbonPeriod.toCornerProfile Q)) ∧
        W.cols = Fin.castSuccEmb.trans (residueProbeCols (SkewRibbonPeriod.toCornerProfile Q)) ∧
        W.index = originalChildIndex (SkewRibbonPeriod.toCornerProfile Q)
          ⟨f - F - 1, by have := h.hFv; have := h.huL; omega⟩ ∧
        (SkewRibbonPeriod.toCornerProfile Q).zeta (interiorBlockLast
          (SkewRibbonPeriod.toCornerProfile Q)
          ⟨f - F - 1, by have := h.hFv; have := h.huL; omega⟩).castSucc = (a : ℤ) := by
  have hL := h.hL
  have hFv := h.hFv
  have hvu := h.hvu
  have huL := h.huL
  let Qc := SkewRibbonPeriod.toCornerProfile Q
  let iq : Fin n' := ⟨f - F - 1, by omega⟩
  have blk := linkQ_child_block P h Q hQx hQz hfl hvf hlu hcutf hcutl hin
  -- values of the link lists at the child's flags
  have hz_iq : Q.zeta iq.castSucc = P.zeta ⟨f, by omega⟩ - P.zeta ⟨F + n' + 1, by omega⟩ := by
    rw [linkQ_zeta P h Q hQz iq]
    have e : (⟨linkColIndex F v iq.val, by unfold linkColIndex; split_ifs <;> omega⟩ : Fin (m + 1)) =
        ⟨f, by omega⟩ := by
      apply Fin.ext; unfold linkColIndex; simp only [iq]; split_ifs <;> omega
    rw [e]
  have hx_iq : Q.xi iq.succ = P.xi ⟨f + 1, by omega⟩ - P.zeta ⟨F + n' + 1, by omega⟩ := by
    rw [linkQ_xi P h Q hQx iq]
    have e : (⟨linkRowIndex F u (iq.val + 1), by unfold linkRowIndex; split_ifs <;> omega⟩ :
        Fin (m + 1)) = ⟨f + 1, by omega⟩ := by
      apply Fin.ext; unfold linkRowIndex; simp only [iq]; split_ifs <;> omega
    rw [e]
  have hgenQ : Qc.zeta iq.castSucc < Qc.xi iq.succ := by
    change Q.zeta iq.castSucc < Q.xi iq.succ
    rw [hz_iq, hx_iq]
    omega
  let Y := interiorBlockCells Qc iq
  have hY : Y ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior Qc.cells) :=
    (interior_components_eq_blocks Qc Y).mpr ⟨iq, hgenQ, rfl⟩
  have hYc : IsConnectedSkew Y := (interiorBlockCells_connected Qc iq hgenQ)
  let jl : Fin n' := ⟨l - F - 1, by omega⟩
  have hz_l : Q.zeta jl.castSucc = P.zeta ⟨l, by omega⟩ - P.zeta ⟨F + n' + 1, by omega⟩ := by
    rw [linkQ_zeta P h Q hQz jl]
    have e : (⟨linkColIndex F v jl.val, by unfold linkColIndex; split_ifs <;> omega⟩ : Fin (m + 1)) =
        ⟨l, by omega⟩ := by
      apply Fin.ext; unfold linkColIndex; simp only [jl]; split_ifs <;> omega
    rw [e]
  have hmin : CornerGluing.minContent Y =
      P.zeta ⟨l, by omega⟩ - P.zeta ⟨F + n' + 1, by omega⟩ := by
    have := interiorBlockCells_minContent Qc iq hgenQ
    rw [blk.2] at this
    exact this.trans hz_l
  have hmax : CornerGluing.maxContent Y =
      P.xi ⟨f + 1, by omega⟩ - P.zeta ⟨F + n' + 1, by omega⟩ - 1 := by
    have := original_block_greatest_content' Qc iq hgenQ
    rw [blk.1] at this
    have h2 : CornerGluing.maxContent Y = Qc.xi iq.succ - 1 := this
    rw [h2]
    change Q.xi iq.succ - 1 = _
    rw [hx_iq]
  have hspan : (span Y : ℤ) = P.xi ⟨f + 1, by omega⟩ - P.zeta ⟨l, by omega⟩ := by
    have := CornerGluing.span_eq_of_isConnectedSkew hYc
    change (span Y : ℤ) = CornerGluing.maxContent Y - CornerGluing.minContent Y + 1 at this
    rw [this, hmax, hmin]; ring
  have hLl : P.zeta ⟨F + n' + 1, by omega⟩ ≤ P.zeta ⟨l, by omega⟩ :=
    P.zeta_strictAnti.antitone (Fin.mk_le_mk.mpr (by omega))
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = P.zeta ⟨l, by omega⟩ - P.zeta ⟨F + n' + 1, by omega⟩ :=
    ⟨(P.zeta ⟨l, by omega⟩ - P.zeta ⟨F + n' + 1, by omega⟩).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hs : CornerGluing.minContent Y = CornerGluing.minContent Qc.cells + (a : ℤ) := by
    rw [hmin, ha, Qc.minContent_cells, zero_add]
  have hcs := child_cut_start P h (by omega : v < l) hlu hcutl
  have hce := child_cut_end P h hvf (by omega : f < u) hcutf
  have hbefore : HasPhysicalSquareCutBefore Q.cells a := by
    refine link_cut_diagram P h Q a hQx hQz ?_ ?_ ?_
    · rw [ha]; linarith [hcs.1]
    · rw [ha]; linarith [hcs.2.1]
    · intro j hj hvj hju
      rw [ha]; simpa using hcs.2.2 j hj hvj hju
  have hafter : HasPhysicalSquareCutBefore Q.cells (a + (span Y + 1)) := by
    have hae : ((a + (span Y + 1) : ℕ) : ℤ) + P.zeta ⟨F + n' + 1, by omega⟩ =
        P.xi ⟨f + 1, by omega⟩ + 1 := by
      push_cast; rw [hspan, ha]; ring
    refine link_cut_diagram P h Q (a + (span Y + 1)) hQx hQz ?_ ?_ ?_
    · rw [hae]; exact hce.1
    · rw [hae]; exact hce.2.1
    · intro j hj hvj hju
      rw [hae]; exact hce.2.2 j hj hvj hju
  have hl : Qc.zeta (interiorBlockLast Qc iq).castSucc = (a : ℤ) := by
    rw [blk.2]; change Q.zeta jl.castSucc = _; rw [hz_l, ha]
  have hh : Qc.xi (interiorBlockFirst Qc iq).succ = (a : ℤ) + (span Y : ℤ) := by
    rw [blk.1]; change Q.xi iq.succ = _; rw [hx_iq, hspan, ha]; ring
  obtain ⟨R, S, W, hW, hWr, hWc, hWi⟩ := residue_child_window_of_block c Qc 0
    (CornerGluing.translate_zero.symm) iq a (span Y) hl hh hbefore hafter hreg
  exact ⟨a, span Y, ha, by rw [hspan], R, S, W, hW, hWr, hWc, hWi, hl⟩

end Window

end SkewRestorationBash
