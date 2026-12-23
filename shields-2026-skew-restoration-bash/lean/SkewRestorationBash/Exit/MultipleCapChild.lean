/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleCapRegular
import SkewRestorationBash.Exit.MultipleLinkChild
import SkewRestorationBash.Exit.MultipleLinkChildWindow
import SkewRestorationBash.Exit.MultipleLinkReference
import SkewRestorationBash.Exit.MultipleCoreWindows
import SkewRestorationBash.CommonCut

/-!
# A regular child above the topmost occurrence is an interior block of the top cap

The top cap pairs the flags above the occurrence with themselves, so a block of the parent with
flags `fc, ..., lc < f` is, flag by flag, a block of the cap's profile, and the parent's cuts at its
two ends restrict to the cap.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (rowPos colPos rowPos_cast colPos_cast)

section CapQ

variable {m : ℕ} (P : SkewGluing.Profile m) {f l : ℕ}

theorem capQ_xi (h : CapHyps P f l) (Q : SkewGluing.Profile l)
    (hQx : Q.xi = (capBoard P h).row) (k : Fin l) :
    Q.xi k.succ = P.xi ⟨capRowIndex f (k.val + 1), by
        have := h.hl; have := k.isLt; unfold capRowIndex; split_ifs <;> omega⟩ -
      P.zeta ⟨l, by have := h.hl; omega⟩ := by
  have hl := h.hl
  rw [hQx]
  change P.xi ⟨capRowIndex f (k.val + 1), _⟩ - P.zeta ⟨(Fin.last l).val, _⟩ = _
  rfl

theorem capQ_zeta (h : CapHyps P f l) (Q : SkewGluing.Profile l)
    (hQz : Q.zeta = (capBoard P h).col) (k : Fin l) :
    Q.zeta k.castSucc = P.zeta ⟨k.val, by have := h.hl; have := k.isLt; omega⟩ -
      P.zeta ⟨l, by have := h.hl; omega⟩ := by
  have hl := h.hl
  rw [hQz]
  rfl

/-- The cuts of the cap profile are read off the parent's lists by the cap's index functions. -/
theorem capQ_cut_iff (h : CapHyps P f l) (Q : SkewGluing.Profile l)
    (hQx : Q.xi = (capBoard P h).row) (hQz : Q.zeta = (capBoard P h).col)
    (k : Fin l) (hk : 0 < k.val) :
    k ∈ interiorCuts (SkewRibbonPeriod.toCornerProfile Q) ↔
      P.xi ⟨capRowIndex f (k.val + 1), by
        have := h.hl; have := k.isLt; unfold capRowIndex; split_ifs <;> omega⟩ <
        P.zeta ⟨k.val - 1, by have := h.hl; have := k.isLt; omega⟩ := by
  have hl := h.hl
  have hk' := k.isLt
  unfold interiorCuts
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  have hx : (SkewRibbonPeriod.toCornerProfile Q).xi k.succ = Q.xi k.succ := rfl
  have hz : (SkewRibbonPeriod.toCornerProfile Q).zeta (previousIndex k).castSucc =
      Q.zeta (previousIndex k).castSucc := rfl
  rw [hx, hz, capQ_xi P h Q hQx k, capQ_zeta P h Q hQz (previousIndex k)]
  constructor
  · rintro ⟨-, hlt⟩
    have e : (⟨(previousIndex k).val, by omega⟩ : Fin (m + 1)) = ⟨k.val - 1, by omega⟩ :=
      Fin.ext rfl
    rw [e] at hlt
    omega
  · intro hlt
    refine ⟨hk, ?_⟩
    have e : (⟨(previousIndex k).val, by omega⟩ : Fin (m + 1)) = ⟨k.val - 1, by omega⟩ :=
      Fin.ext rfl
    rw [e]
    omega

/-- **A regular child above the topmost occurrence is an interior block of the cap.** -/
theorem capQ_child_block (h : CapHyps P f l) (Q : SkewGluing.Profile l)
    (hQx : Q.xi = (capBoard P h).row) (hQz : Q.zeta = (capBoard P h).col)
    {fc lc : ℕ} (hfcl : fc ≤ lc) (hlc : lc < f)
    (hleft : fc = 0 ∨ ∀ (hf0 : 0 < fc), P.xi ⟨fc + 1, by have := h.hl; have := h.hfl; omega⟩ <
      P.zeta ⟨fc - 1, by have := h.hl; have := h.hfl; omega⟩)
    (hcutl : P.xi ⟨lc + 2, by have := h.hl; have := h.hfl; omega⟩ <
      P.zeta ⟨lc, by have := h.hl; have := h.hfl; omega⟩)
    (hin : ∀ (j : ℕ) (hj : j + 1 < m + 1), fc < j → j ≤ lc →
      P.zeta ⟨j - 1, by omega⟩ ≤ P.xi ⟨j + 1, hj⟩) :
    interiorBlockFirst (SkewRibbonPeriod.toCornerProfile Q) ⟨fc, by have := h.hfl; omega⟩ =
        ⟨fc, by have := h.hfl; omega⟩ ∧
      interiorBlockLast (SkewRibbonPeriod.toCornerProfile Q) ⟨fc, by have := h.hfl; omega⟩ =
        ⟨lc, by have := h.hfl; omega⟩ := by
  have hl := h.hl
  have hfl := h.hfl
  apply interiorBlock_first_last_of_cuts (SkewRibbonPeriod.toCornerProfile Q)
    (a := fc) (b := lc) hfcl (by omega)
  · rcases hleft with h0 | h1
    · exact Or.inl h0
    · by_cases ha : fc = 0
      · exact Or.inl ha
      · right
        intro hlt
        rw [capQ_cut_iff P h Q hQx hQz ⟨fc, hlt⟩ (by simp only; omega)]
        have e : (⟨capRowIndex f (fc + 1), by unfold capRowIndex; split_ifs <;> omega⟩ :
            Fin (m + 1)) = ⟨fc + 1, by omega⟩ := by
          apply Fin.ext; unfold capRowIndex; simp only; split_ifs <;> omega
        rw [e]
        exact h1 (by omega)
  · by_cases hb : lc + 1 = l
    · exact Or.inl hb
    · right
      intro hlt
      rw [capQ_cut_iff P h Q hQx hQz ⟨lc + 1, hlt⟩ (by simp only; omega)]
      by_cases hf2 : lc + 2 ≤ f
      · have e : (⟨capRowIndex f (lc + 1 + 1), by unfold capRowIndex; split_ifs <;> omega⟩ :
            Fin (m + 1)) = ⟨lc + 2, by omega⟩ := by
          apply Fin.ext; unfold capRowIndex; simp only; split_ifs <;> omega
        rw [e]
        exact hcutl
      · have e : (⟨capRowIndex f (lc + 1 + 1), by unfold capRowIndex; split_ifs <;> omega⟩ :
            Fin (m + 1)) = ⟨lc + 3, by omega⟩ := by
          apply Fin.ext; unfold capRowIndex; simp only; split_ifs <;> omega
        rw [e]
        have h3 : P.xi ⟨lc + 3, by omega⟩ < P.xi ⟨lc + 2, by omega⟩ :=
          P.xi_strictAnti (Fin.mk_lt_mk.mpr (by omega))
        have e2 : (⟨lc + 1 - 1, by omega⟩ : Fin (m + 1)) = ⟨lc, by omega⟩ := Fin.ext (by simp only; omega)
        rw [e2]
        exact lt_trans h3 hcutl
  · intro k hk hak hkb hmem
    rw [capQ_cut_iff P h Q hQx hQz ⟨k, hk⟩ (by simp only; omega)] at hmem
    have e : (⟨capRowIndex f (k + 1), by unfold capRowIndex; split_ifs <;> omega⟩ :
        Fin (m + 1)) = ⟨k + 1, by omega⟩ := by
      apply Fin.ext; unfold capRowIndex; simp only; split_ifs <;> omega
    rw [e] at hmem
    have := hin k (by omega) hak hkb
    exact absurd hmem (not_lt.mpr this)

/-- **The cut of the cap's own diagram.** -/
theorem cap_cut_diagram (h : CapHyps P f l) (Q : SkewGluing.Profile l) (a : ℕ)
    (hQx : Q.xi = (capBoard P h).row) (hQz : Q.zeta = (capBoard P h).col)
    (hM : ∀ (k : ℕ) (hk : k < l),
      (P.xi ⟨capRowIndex f (k + 1), by
          have := h.hl; unfold capRowIndex; split_ifs <;> omega⟩ <
        (a : ℤ) + P.zeta ⟨l, by have := h.hl; omega⟩ ↔
      P.zeta ⟨k, by have := h.hl; omega⟩ < (a : ℤ) + P.zeta ⟨l, by have := h.hl; omega⟩)) :
    HasPhysicalSquareCutBefore Q.cells a := by
  have hl := h.hl
  have hdef : HasPhysicalSquareCutBefore Q.cells a =
      HasSquareCutBefore (rowPos (profileBetaDiagram Q)) (colPos (profileBetaDiagram Q)) a := by
    unfold HasPhysicalSquareCutBefore
    rw [SkewGluing.cellProfile_cells]
  rw [hdef]
  intro i
  have hlast : Q.zeta (Fin.last l) = 0 := by
    rw [hQz]; exact sublistBoard_last_col _ _ _ _ _ _
  have hr : (rowPos (profileBetaDiagram Q) i : ℤ) = Q.xi i.succ := by
    rw [rowPos_cast]; change Q.xi i.succ - Q.zeta (Fin.last l) = _; rw [hlast, sub_zero]
  have hc : (colPos (profileBetaDiagram Q) i : ℤ) = Q.zeta i.castSucc := by
    rw [colPos_cast]; change Q.zeta i.castSucc - Q.zeta (Fin.last l) = _; rw [hlast, sub_zero]
  rw [← Nat.cast_lt (α := ℤ), ← Nat.cast_lt (α := ℤ), hr, hc,
    capQ_xi P h Q hQx i, capQ_zeta P h Q hQz i]
  have := hM i.val i.isLt
  constructor <;> intro hh <;> omega

/-- The start cut `p = ζ_{lc}` of a child above the occurrence. -/
theorem cap_start_cut (h : CapHyps P f l) {lc : ℕ} (hlc : lc < f)
    (hcutl : P.xi ⟨lc + 2, by have := h.hl; have := h.hfl; omega⟩ <
      P.zeta ⟨lc, by have := h.hl; have := h.hfl; omega⟩)
    (k : ℕ) (hk : k < l) :
    P.xi ⟨capRowIndex f (k + 1), by
        have := h.hl; unfold capRowIndex; split_ifs <;> omega⟩ <
      P.zeta ⟨lc, by have := h.hl; have := h.hfl; omega⟩ ↔
    P.zeta ⟨k, by have := h.hl; omega⟩ <
      P.zeta ⟨lc, by have := h.hl; have := h.hfl; omega⟩ := by
  have hl := h.hl
  have hfl := h.hfl
  by_cases hk1 : k ≤ lc
  · have h1 : P.zeta ⟨k, by omega⟩ ≤ P.xi ⟨capRowIndex f (k + 1), by
        unfold capRowIndex; split_ifs <;> omega⟩ := by
      have e : (⟨capRowIndex f (k + 1), by unfold capRowIndex; split_ifs <;> omega⟩ :
          Fin (m + 1)) = ⟨k + 1, by omega⟩ := by
        apply Fin.ext; unfold capRowIndex; simp only; split_ifs <;> omega
      rw [e]
      exact P.zeta_le_xi_succ ⟨k, by omega⟩
    have h2 : P.zeta ⟨lc, by omega⟩ ≤ P.zeta ⟨k, by omega⟩ :=
      P.zeta_strictAnti.antitone (Fin.mk_le_mk.mpr hk1)
    constructor <;> intro hh <;> omega
  · have h1 : P.xi ⟨capRowIndex f (k + 1), by unfold capRowIndex; split_ifs <;> omega⟩ ≤
        P.xi ⟨lc + 2, by omega⟩ :=
      P.xi_strictAnti.antitone (Fin.mk_le_mk.mpr (by unfold capRowIndex; split_ifs <;> omega))
    have h2 : P.zeta ⟨k, by omega⟩ < P.zeta ⟨lc, by omega⟩ :=
      P.zeta_strictAnti (Fin.mk_lt_mk.mpr (by omega))
    constructor <;> intro hh <;> omega

/-- The end cut `p = ξ_{fc+1} + 1` of a child above the occurrence. -/
theorem cap_end_cut (h : CapHyps P f l) {fc : ℕ} (hfc : fc ≤ f)
    (hleft : fc = 0 ∨ ∀ (hf0 : 0 < fc), P.xi ⟨fc + 1, by have := h.hl; have := h.hfl; omega⟩ <
      P.zeta ⟨fc - 1, by have := h.hl; have := h.hfl; omega⟩)
    (hfcl : fc < f)
    (k : ℕ) (hk : k < l) :
    P.xi ⟨capRowIndex f (k + 1), by
        have := h.hl; unfold capRowIndex; split_ifs <;> omega⟩ <
      P.xi ⟨fc + 1, by have := h.hl; have := h.hfl; omega⟩ + 1 ↔
    P.zeta ⟨k, by have := h.hl; omega⟩ <
      P.xi ⟨fc + 1, by have := h.hl; have := h.hfl; omega⟩ + 1 := by
  have hl := h.hl
  have hfl := h.hfl
  by_cases hk1 : fc ≤ k
  · have h1 : P.xi ⟨capRowIndex f (k + 1), by unfold capRowIndex; split_ifs <;> omega⟩ ≤
        P.xi ⟨fc + 1, by omega⟩ :=
      P.xi_strictAnti.antitone (Fin.mk_le_mk.mpr (by unfold capRowIndex; split_ifs <;> omega))
    have h2 : P.zeta ⟨k, by omega⟩ ≤ P.zeta ⟨fc, by omega⟩ :=
      P.zeta_strictAnti.antitone (Fin.mk_le_mk.mpr hk1)
    have h3 : P.zeta ⟨fc, by omega⟩ ≤ P.xi ⟨fc + 1, by omega⟩ := P.zeta_le_xi_succ ⟨fc, by omega⟩
    constructor <;> intro hh <;> omega
  · have hf0 : 0 < fc := by omega
    have hc : P.xi ⟨fc + 1, by omega⟩ < P.zeta ⟨fc - 1, by omega⟩ := by
      rcases hleft with h0 | h1
      · omega
      · exact h1 hf0
    have h1 : P.xi ⟨fc, by omega⟩ ≤ P.xi ⟨capRowIndex f (k + 1), by
        unfold capRowIndex; split_ifs <;> omega⟩ :=
      P.xi_strictAnti.antitone (Fin.mk_le_mk.mpr (by unfold capRowIndex; split_ifs <;> omega))
    have h1' : P.xi ⟨fc + 1, by omega⟩ < P.xi ⟨fc, by omega⟩ :=
      P.xi_strictAnti (Fin.mk_lt_mk.mpr (by omega))
    have h2 : P.zeta ⟨fc - 1, by omega⟩ ≤ P.zeta ⟨k, by omega⟩ :=
      P.zeta_strictAnti.antitone (Fin.mk_le_mk.mpr (by omega))
    constructor <;> intro hh <;> omega

/-- **The residue window of a regular child above the occurrence, inside the top cap.** -/
theorem cap_child_residue_window {X : Diagram} {hX : IsConnectedSkew X}
    (c : SelectedCoordinate X hX) (h : CapHyps P f l) (Q : SkewGluing.Profile l)
    (hQx : Q.xi = (capBoard P h).row) (hQz : Q.zeta = (capBoard P h).col)
    (hreg : c.residueMap (MvPolynomial.pderiv (SkewRibbonPeriod.toCornerProfile Q).topVar
      (SkewRibbonPeriod.toCornerProfile Q).schur) ≠ 0)
    {fc lc : ℕ} (hfcl : fc ≤ lc) (hlc : lc < f)
    (hleft : fc = 0 ∨ ∀ (hf0 : 0 < fc), P.xi ⟨fc + 1, by have := h.hl; have := h.hfl; omega⟩ <
      P.zeta ⟨fc - 1, by have := h.hl; have := h.hfl; omega⟩)
    (hcutl : P.xi ⟨lc + 2, by have := h.hl; have := h.hfl; omega⟩ <
      P.zeta ⟨lc, by have := h.hl; have := h.hfl; omega⟩)
    (hin : ∀ (j : ℕ) (hj : j + 1 < m + 1), fc < j → j ≤ lc →
      P.zeta ⟨j - 1, by omega⟩ ≤ P.xi ⟨j + 1, hj⟩)
    (hgen : P.zeta ⟨fc, by have := h.hl; have := h.hfl; omega⟩ <
      P.xi ⟨fc + 1, by have := h.hl; have := h.hfl; omega⟩) :
    ∃ (a d : ℕ), (a : ℤ) = P.zeta ⟨lc, by have := h.hl; have := h.hfl; omega⟩ -
          P.zeta ⟨l, by have := h.hl; omega⟩ ∧
      (d : ℤ) = P.xi ⟨fc + 1, by have := h.hl; have := h.hfl; omega⟩ -
          P.zeta ⟨lc, by have := h.hl; have := h.hfl; omega⟩ ∧
      ∃ (R S : Fin (interiorBlockLength (SkewRibbonPeriod.toCornerProfile Q)
            ⟨fc, by have := h.hfl; omega⟩ + 1) ↪ Fin (d + 1))
        (W : ResidueChildWindow c ((SkewRibbonPeriod.toCornerProfile Q).topVar + 1) (d + 1)
          (Fin l) (Fin (interiorBlockLength (SkewRibbonPeriod.toCornerProfile Q)
            ⟨fc, by have := h.hfl; omega⟩ + 1)) R S),
        W.start = a ∧
        W.rows = (Fin.succEmb l).trans (residueProbeRows (SkewRibbonPeriod.toCornerProfile Q)) ∧
        W.cols = Fin.castSuccEmb.trans (residueProbeCols (SkewRibbonPeriod.toCornerProfile Q)) ∧
        W.index = originalChildIndex (SkewRibbonPeriod.toCornerProfile Q)
          ⟨fc, by have := h.hfl; omega⟩ ∧
        (SkewRibbonPeriod.toCornerProfile Q).zeta (interiorBlockLast
          (SkewRibbonPeriod.toCornerProfile Q)
          ⟨fc, by have := h.hfl; omega⟩).castSucc = (a : ℤ) := by
  have hl := h.hl
  have hfl := h.hfl
  let Qc := SkewRibbonPeriod.toCornerProfile Q
  let iq : Fin l := ⟨fc, by omega⟩
  have blk := capQ_child_block P h Q hQx hQz hfcl hlc hleft hcutl hin
  have hz_iq : Q.zeta iq.castSucc = P.zeta ⟨fc, by omega⟩ - P.zeta ⟨l, by omega⟩ :=
    capQ_zeta P h Q hQz iq
  have hx_iq : Q.xi iq.succ = P.xi ⟨fc + 1, by omega⟩ - P.zeta ⟨l, by omega⟩ := by
    rw [capQ_xi P h Q hQx iq]
    have e : (⟨capRowIndex f (iq.val + 1), by unfold capRowIndex; split_ifs <;> omega⟩ :
        Fin (m + 1)) = ⟨fc + 1, by omega⟩ := by
      apply Fin.ext; unfold capRowIndex; simp only [iq]; split_ifs <;> omega
    rw [e]
  have hgenQ : Qc.zeta iq.castSucc < Qc.xi iq.succ := by
    change Q.zeta iq.castSucc < Q.xi iq.succ
    rw [hz_iq, hx_iq]
    omega
  let Y := interiorBlockCells Qc iq
  have hYc : IsConnectedSkew Y := (interiorBlockCells_connected Qc iq hgenQ)
  let jl : Fin l := ⟨lc, by omega⟩
  have hz_l : Q.zeta jl.castSucc = P.zeta ⟨lc, by omega⟩ - P.zeta ⟨l, by omega⟩ :=
    capQ_zeta P h Q hQz jl
  have hmin : CornerGluing.minContent Y =
      P.zeta ⟨lc, by omega⟩ - P.zeta ⟨l, by omega⟩ := by
    have := interiorBlockCells_minContent Qc iq hgenQ
    rw [blk.2] at this
    exact this.trans hz_l
  have hmax : CornerGluing.maxContent Y =
      P.xi ⟨fc + 1, by omega⟩ - P.zeta ⟨l, by omega⟩ - 1 := by
    have := original_block_greatest_content' Qc iq hgenQ
    rw [blk.1] at this
    have h2 : CornerGluing.maxContent Y = Qc.xi iq.succ - 1 := this
    rw [h2]
    change Q.xi iq.succ - 1 = _
    rw [hx_iq]
  have hspan : (span Y : ℤ) = P.xi ⟨fc + 1, by omega⟩ - P.zeta ⟨lc, by omega⟩ := by
    have := CornerGluing.span_eq_of_isConnectedSkew hYc
    change (span Y : ℤ) = CornerGluing.maxContent Y - CornerGluing.minContent Y + 1 at this
    rw [this, hmax, hmin]; ring
  have hLl : P.zeta ⟨l, by omega⟩ ≤ P.zeta ⟨lc, by omega⟩ :=
    P.zeta_strictAnti.antitone (Fin.mk_le_mk.mpr (by omega))
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = P.zeta ⟨lc, by omega⟩ - P.zeta ⟨l, by omega⟩ :=
    ⟨(P.zeta ⟨lc, by omega⟩ - P.zeta ⟨l, by omega⟩).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hbefore : HasPhysicalSquareCutBefore Q.cells a := by
    refine cap_cut_diagram P h Q a hQx hQz ?_
    intro k hk
    have := cap_start_cut P h hlc hcutl k hk
    rw [ha]; simpa using this
  have hafter : HasPhysicalSquareCutBefore Q.cells (a + (span Y + 1)) := by
    have hae : ((a + (span Y + 1) : ℕ) : ℤ) + P.zeta ⟨l, by omega⟩ =
        P.xi ⟨fc + 1, by omega⟩ + 1 := by
      push_cast; rw [hspan, ha]; ring
    refine cap_cut_diagram P h Q (a + (span Y + 1)) hQx hQz ?_
    intro k hk
    rw [hae]
    exact cap_end_cut P h (by omega) hleft (by omega) k hk
  have hl' : Qc.zeta (interiorBlockLast Qc iq).castSucc = (a : ℤ) := by
    rw [blk.2]; change Q.zeta jl.castSucc = _; rw [hz_l, ha]
  have hh : Qc.xi (interiorBlockFirst Qc iq).succ = (a : ℤ) + (span Y : ℤ) := by
    rw [blk.1]; change Q.xi iq.succ = _; rw [hx_iq, hspan, ha]; ring
  obtain ⟨R, S, W, hW, hWr, hWc, hWi⟩ := residue_child_window_of_block c Qc 0
    (CornerGluing.translate_zero.symm) iq a (span Y) hl' hh hbefore hafter hreg
  exact ⟨a, span Y, ha, by rw [hspan], R, S, W, hW, hWr, hWc, hWi, hl'⟩

/-- **The cap window and the native reference window of a regular child above the occurrence,
with common labels.** -/
theorem cap_child_window_pair {X : Diagram} {hX : IsConnectedSkew X}
    (c : SelectedCoordinate X hX) (h : CapHyps P f l) (Q : SkewGluing.Profile l)
    (hQx : Q.xi = (capBoard P h).row) (hQz : Q.zeta = (capBoard P h).col)
    (hreg : c.residueMap (MvPolynomial.pderiv (SkewRibbonPeriod.toCornerProfile Q).topVar
      (SkewRibbonPeriod.toCornerProfile Q).schur) ≠ 0)
    {fc lc : ℕ} (hfcl : fc ≤ lc) (hlc : lc < f)
    (hleft : fc = 0 ∨ ∀ (hf0 : 0 < fc), P.xi ⟨fc + 1, by have := h.hl; have := h.hfl; omega⟩ <
      P.zeta ⟨fc - 1, by have := h.hl; have := h.hfl; omega⟩)
    (hcutl : P.xi ⟨lc + 2, by have := h.hl; have := h.hfl; omega⟩ <
      P.zeta ⟨lc, by have := h.hl; have := h.hfl; omega⟩)
    (hin : ∀ (j : ℕ) (hj : j + 1 < m + 1), fc < j → j ≤ lc →
      P.zeta ⟨j - 1, by omega⟩ ≤ P.xi ⟨j + 1, hj⟩)
    (hgen : P.zeta ⟨fc, by have := h.hl; have := h.hfl; omega⟩ <
      P.xi ⟨fc + 1, by have := h.hl; have := h.hfl; omega⟩)
    (ic : Fin m)
    (hfd : (interiorBlockFirst (SkewRibbonPeriod.toCornerProfile P) ic).val = fc)
    (hld : (interiorBlockLast (SkewRibbonPeriod.toCornerProfile P) ic).val = lc)
    (hgenic : (SkewRibbonPeriod.toCornerProfile P).zeta ic.castSucc <
      (SkewRibbonPeriod.toCornerProfile P).xi ic.succ)
    {ω : MarkedInner} (hω : ω.IsLegal) (hca : ω.case = .a) (hp : 2 ≤ ω.period)
    (hw : ω.widthZ ≤ 1) {A : Diagram} (hA : IsConnectedSkew A)
    (hhigh : ω.period ≤ (c.top : ℤ)) (hchild : span (ω.compose A) < (c.top : ℕ))
    {nx : ℕ} (Paux : CornerGluing.Profile nx) (uaux : ℤ × ℤ)
    (hPaux : ω.compose (thickenedCoarse A) = CornerGluing.translate uaux Paux.cells)
    (w : ℤ × ℤ)
    (hcls : CornerGluing.translate w
      (interiorBlockCells (SkewRibbonPeriod.toCornerProfile P) ic) = ω.compose A) :
    ∃ (a : ℕ) (R S : Fin (interiorBlockLength (SkewRibbonPeriod.toCornerProfile Q)
            ⟨fc, by have := h.hfl; omega⟩ + 1) ↪ Fin (span (ω.compose A) + 1))
      (W : ResidueChildWindow c ((SkewRibbonPeriod.toCornerProfile Q).topVar + 1)
        (span (ω.compose A) + 1) (Fin l)
        (Fin (interiorBlockLength (SkewRibbonPeriod.toCornerProfile Q)
          ⟨fc, by have := h.hfl; omega⟩ + 1)) R S)
      (U : ResidueChildWindow c (Paux.topVar + 1) (span (ω.compose A) + 1) (Fin nx)
        (Fin (interiorBlockLength (SkewRibbonPeriod.toCornerProfile Q)
          ⟨fc, by have := h.hfl; omega⟩ + 1)) R S),
      W.start = a ∧ U.start = ω.period.toNat := by
  have hl := h.hl
  have hfl := h.hfl
  obtain ⟨a, d, ha, hd, R, S, W, hWs, hWr, hWc, hWi, hlz⟩ :=
    cap_child_residue_window P c h Q hQx hQz hreg hfcl hlc hleft hcutl hin hgen
  have blk := capQ_child_block P h Q hQx hQz hfcl hlc hleft hcutl hin
  have hQfirst : (interiorBlockFirst (SkewRibbonPeriod.toCornerProfile Q)
      ⟨fc, by omega⟩).val = fc := congrArg Fin.val blk.1
  have hQlast : (interiorBlockLast (SkewRibbonPeriod.toCornerProfile Q)
      ⟨fc, by omega⟩).val = fc + (lc - fc) := by
    have := congrArg Fin.val blk.2
    simp only at this
    omega
  obtain ⟨hdd, U, hU⟩ := child_window_pair_core c P (SkewRibbonPeriod.toCornerProfile Q)
    (⟨fc, by omega⟩ : Fin l) (κ0 := P.zeta ⟨l, by omega⟩) hfcl (by omega) ic hfd hld hgenic
    hQfirst hQlast
    (by
      intro k hk ha'
      have hkk : fc + k < l := by omega
      have e : (⟨(interiorBlockFirst (SkewRibbonPeriod.toCornerProfile Q)
          ⟨fc, by omega⟩).val + k, ha'⟩ : Fin l) = ⟨fc + k, hkk⟩ :=
        Fin.ext (by simp only; omega)
      rw [e]
      constructor
      · change Q.xi (⟨fc + k, hkk⟩ : Fin l).succ = _
        rw [capQ_xi P h Q hQx]
        have e2 : (⟨capRowIndex f ((⟨fc + k, hkk⟩ : Fin l).val + 1),
            by unfold capRowIndex; split_ifs <;> omega⟩ : Fin (m + 1)) =
            ⟨fc + k + 1, by omega⟩ := by
          apply Fin.ext; unfold capRowIndex; simp only; split_ifs <;> omega
        rw [e2]
      · change Q.zeta (⟨fc + k, hkk⟩ : Fin l).castSucc = _
        rw [capQ_zeta P h Q hQz]) hd W hWs hWr hWc hWi hlz hω hca hp hw hA hhigh hchild Paux uaux
    hPaux w hcls
  subst hdd
  exact ⟨a, R, S, W, U, hWs, hU⟩

end CapQ

end SkewRestorationBash
