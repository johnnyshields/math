/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleBottomCap
import SkewRestorationBash.Exit.MultipleLinkChild
import SkewRestorationBash.Exit.MultipleLinkChildWindow
import SkewRestorationBash.Exit.MultipleCoreWindows
import SkewRestorationBash.CommonCut

/-!
# A regular child below the lowest occurrence is an interior block of the bottom cap

The bottom cap pairs the flags below the occurrence with themselves, shifted by the occurrence's
`f + 1` flags, so a block of the parent with flags `fc, ..., lc` strictly below the occurrence is,
flag by flag, a block of the cap's profile, and the parent's cuts at its two ends restrict to the
cap.  The residue window of the child inside the cap, and its pairing with the native reference
window, follow as for the top cap.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (rowPos colPos rowPos_cast colPos_cast)

section BotQ

variable {m : ℕ} (P : SkewGluing.Profile m) {f l n' : ℕ}

theorem botColIndex_last (h : BotCapHyps P f l n') : botColIndex f l n' = m := by
  have := h.hm; have := h.hl
  unfold botColIndex; split_ifs <;> omega

theorem botQ_xi (h : BotCapHyps P f l n') (Q : SkewGluing.Profile n')
    (hQx : Q.xi = (botBoard P h).row) (k : Fin n') :
    Q.xi k.succ = P.xi ⟨f + 1 + (k.val + 1), by have := h.hm; have := k.isLt; omega⟩ -
      P.zeta ⟨m, by omega⟩ := by
  have e : (⟨botColIndex f l n', by
      have := h.hm; have := h.hl; unfold botColIndex; split_ifs <;> omega⟩ : Fin (m + 1)) =
      ⟨m, by omega⟩ := Fin.ext (botColIndex_last P h)
  rw [hQx]
  change P.xi ⟨f + 1 + (k.val + 1), _⟩ - P.zeta ⟨botColIndex f l (Fin.last n').val, _⟩ = _
  simp only [Fin.val_last]
  rw [e]

theorem botQ_zeta (h : BotCapHyps P f l n') (Q : SkewGluing.Profile n')
    (hQz : Q.zeta = (botBoard P h).col) (k : Fin n') :
    Q.zeta k.castSucc = P.zeta ⟨botColIndex f l k.val, by
        have := h.hm; have := h.hl; have := k.isLt
        unfold botColIndex; split_ifs <;> omega⟩ - P.zeta ⟨m, by omega⟩ := by
  have e : (⟨botColIndex f l n', by
      have := h.hm; have := h.hl; unfold botColIndex; split_ifs <;> omega⟩ : Fin (m + 1)) =
      ⟨m, by omega⟩ := Fin.ext (botColIndex_last P h)
  rw [hQz]
  change P.zeta ⟨botColIndex f l k.val, _⟩ - P.zeta ⟨botColIndex f l (Fin.last n').val, _⟩ = _
  simp only [Fin.val_last]
  rw [e]

/-- The cuts of the bottom cap profile are read off the parent's lists by the cap's index
functions. -/
theorem botQ_cut_iff (h : BotCapHyps P f l n') (Q : SkewGluing.Profile n')
    (hQx : Q.xi = (botBoard P h).row) (hQz : Q.zeta = (botBoard P h).col)
    (k : Fin n') (hk : 0 < k.val) :
    k ∈ interiorCuts (SkewRibbonPeriod.toCornerProfile Q) ↔
      P.xi ⟨f + 1 + (k.val + 1), by have := h.hm; have := k.isLt; omega⟩ <
        P.zeta ⟨botColIndex f l (k.val - 1), by
          have := h.hm; have := h.hl; have := k.isLt
          unfold botColIndex; split_ifs <;> omega⟩ := by
  have hk' := k.isLt
  have hm := h.hm
  unfold interiorCuts
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  have hx : (SkewRibbonPeriod.toCornerProfile Q).xi k.succ = Q.xi k.succ := rfl
  have hz : (SkewRibbonPeriod.toCornerProfile Q).zeta (previousIndex k).castSucc =
      Q.zeta (previousIndex k).castSucc := rfl
  rw [hx, hz, botQ_xi P h Q hQx k, botQ_zeta P h Q hQz (previousIndex k)]
  have e : (⟨botColIndex f l (previousIndex k).val, by
      have := h.hl; have := (previousIndex k).isLt
      unfold botColIndex; split_ifs <;> omega⟩ : Fin (m + 1)) =
      ⟨botColIndex f l (k.val - 1), by
        have := h.hl
        unfold botColIndex; split_ifs <;> omega⟩ := Fin.ext rfl
  rw [e]
  constructor
  · rintro ⟨-, hlt⟩
    omega
  · intro hlt
    exact ⟨hk, by omega⟩

/-- **A regular child below the lowest occurrence is an interior block of the bottom cap.** -/
theorem botQ_child_block (h : BotCapHyps P f l n') (Q : SkewGluing.Profile n')
    (hQx : Q.xi = (botBoard P h).row) (hQz : Q.zeta = (botBoard P h).col)
    {fc lc : ℕ} (hlf : l < fc) (hfcl : fc ≤ lc) (hlc : lc < m)
    (hcutf : P.xi ⟨fc + 1, by have := h.hm; omega⟩ < P.zeta ⟨fc - 1, by omega⟩)
    (hright : lc + 1 = m ∨ ∀ (hlt : lc + 1 < m), P.xi ⟨lc + 2, by omega⟩ < P.zeta ⟨lc, by omega⟩)
    (hin : ∀ (j : ℕ) (hj : j + 1 < m + 1), fc < j → j ≤ lc →
      P.zeta ⟨j - 1, by omega⟩ ≤ P.xi ⟨j + 1, hj⟩) :
    interiorBlockFirst (SkewRibbonPeriod.toCornerProfile Q)
        ⟨fc - f - 1, by have := h.hm; have := h.hfl; omega⟩ =
      ⟨fc - f - 1, by have := h.hm; have := h.hfl; omega⟩ ∧
    interiorBlockLast (SkewRibbonPeriod.toCornerProfile Q)
        ⟨fc - f - 1, by have := h.hm; have := h.hfl; omega⟩ =
      ⟨lc - f - 1, by have := h.hm; have := h.hfl; omega⟩ := by
  have hm := h.hm
  have hfl := h.hfl
  apply interiorBlock_first_last_of_cuts (SkewRibbonPeriod.toCornerProfile Q)
    (a := fc - f - 1) (b := lc - f - 1) (by omega) (by omega)
  · by_cases ha : fc - f - 1 = 0
    · exact Or.inl ha
    · right
      intro hlt
      rw [botQ_cut_iff P h Q hQx hQz ⟨fc - f - 1, hlt⟩ (by simp only; omega)]
      have e : (⟨f + 1 + (fc - f - 1 + 1), by omega⟩ : Fin (m + 1)) = ⟨fc + 1, by omega⟩ :=
        Fin.ext (by simp only; omega)
      rw [e]
      have h2 : P.zeta ⟨fc - 1, by omega⟩ ≤ P.zeta ⟨botColIndex f l (fc - f - 1 - 1), by
          unfold botColIndex; split_ifs <;> omega⟩ :=
        P.zeta_strictAnti.antitone (Fin.mk_le_mk.mpr (by unfold botColIndex; split_ifs <;> omega))
      exact lt_of_lt_of_le hcutf h2
  · by_cases hb : lc - f - 1 + 1 = n'
    · exact Or.inl hb
    · right
      intro hlt
      rw [botQ_cut_iff P h Q hQx hQz ⟨lc - f - 1 + 1, hlt⟩ (by simp only; omega)]
      have hlt' : lc + 1 < m := by omega
      have := hright.resolve_left (by omega) hlt'
      have e : (⟨f + 1 + (lc - f - 1 + 1 + 1), by omega⟩ : Fin (m + 1)) = ⟨lc + 2, by omega⟩ :=
        Fin.ext (by simp only; omega)
      have e2 : (⟨botColIndex f l (lc - f - 1 + 1 - 1), by
          unfold botColIndex; split_ifs <;> omega⟩ : Fin (m + 1)) = ⟨lc, by omega⟩ :=
        Fin.ext (by simp only; unfold botColIndex; split_ifs <;> omega)
      rw [e, e2]
      exact this
  · intro k hk hak hkb hmem
    rw [botQ_cut_iff P h Q hQx hQz ⟨k, hk⟩ (by simp only; omega)] at hmem
    have e : (⟨f + 1 + (k + 1), by omega⟩ : Fin (m + 1)) = ⟨(f + k + 1) + 1, by omega⟩ :=
      Fin.ext (by simp only; omega)
    have e2 : (⟨botColIndex f l (k - 1), by unfold botColIndex; split_ifs <;> omega⟩ :
        Fin (m + 1)) = ⟨(f + k + 1) - 1, by omega⟩ :=
      Fin.ext (by simp only; unfold botColIndex; split_ifs <;> omega)
    rw [e, e2] at hmem
    have := hin (f + k + 1) (by omega) (by omega) (by omega)
    exact absurd hmem (not_lt.mpr this)

/-- **The cut of the bottom cap's own diagram.** -/
theorem bot_cut_diagram (h : BotCapHyps P f l n') (Q : SkewGluing.Profile n') (a : ℕ)
    (hQx : Q.xi = (botBoard P h).row) (hQz : Q.zeta = (botBoard P h).col)
    (hM : ∀ (k : ℕ) (hk : k < n'),
      (P.xi ⟨f + 1 + (k + 1), by have := h.hm; omega⟩ < (a : ℤ) + P.zeta ⟨m, by omega⟩ ↔
      P.zeta ⟨botColIndex f l k, by
          have := h.hm; have := h.hl
          unfold botColIndex; split_ifs <;> omega⟩ < (a : ℤ) + P.zeta ⟨m, by omega⟩)) :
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
  rw [← Nat.cast_lt (α := ℤ), ← Nat.cast_lt (α := ℤ), hr, hc,
    botQ_xi P h Q hQx i, botQ_zeta P h Q hQz i]
  have := hM i.val i.isLt
  constructor <;> intro hh <;> omega

/-- The start cut `p = ζ_{lc}` of a child below the occurrence. -/
theorem bot_start_cut (h : BotCapHyps P f l n') {lc : ℕ} (hlc : l < lc) (hlm : lc < m)
    (hright : lc + 1 = m ∨ ∀ (hlt : lc + 1 < m), P.xi ⟨lc + 2, by omega⟩ < P.zeta ⟨lc, by omega⟩)
    (k : ℕ) (hk : k < n') :
    P.xi ⟨f + 1 + (k + 1), by have := h.hm; omega⟩ < P.zeta ⟨lc, by omega⟩ ↔
    P.zeta ⟨botColIndex f l k, by
        have := h.hm; have := h.hl
        unfold botColIndex; split_ifs <;> omega⟩ < P.zeta ⟨lc, by omega⟩ := by
  have hm := h.hm
  have hfl := h.hfl
  by_cases hk1 : f + k + 1 ≤ lc
  · have h1 : P.zeta ⟨lc, by omega⟩ ≤ P.xi ⟨lc + 1, by omega⟩ := P.zeta_le_xi_succ ⟨lc, by omega⟩
    have h2 : P.xi ⟨lc + 1, by omega⟩ ≤ P.xi ⟨f + 1 + (k + 1), by omega⟩ :=
      P.xi_strictAnti.antitone (Fin.mk_le_mk.mpr (by omega))
    have h3 : P.zeta ⟨lc, by omega⟩ ≤ P.zeta ⟨botColIndex f l k, by
        unfold botColIndex; split_ifs <;> omega⟩ :=
      P.zeta_strictAnti.antitone (Fin.mk_le_mk.mpr (by unfold botColIndex; split_ifs <;> omega))
    constructor <;> intro hh <;> omega
  · have hlt : lc + 1 < m := by omega
    have hc := hright.resolve_left (by omega) hlt
    have h2 : P.xi ⟨f + 1 + (k + 1), by omega⟩ ≤ P.xi ⟨lc + 2, by omega⟩ :=
      P.xi_strictAnti.antitone (Fin.mk_le_mk.mpr (by omega))
    have h3 : P.zeta ⟨botColIndex f l k, by unfold botColIndex; split_ifs <;> omega⟩ <
        P.zeta ⟨lc, by omega⟩ :=
      P.zeta_strictAnti (Fin.mk_lt_mk.mpr (by unfold botColIndex; split_ifs <;> omega))
    constructor <;> intro hh <;> omega

/-- The end cut `p = ξ_{fc+1} + 1` of a child below the occurrence. -/
theorem bot_end_cut (h : BotCapHyps P f l n') {fc : ℕ} (hlf : l < fc) (hfm : fc < m)
    (hcutf : P.xi ⟨fc + 1, by omega⟩ < P.zeta ⟨fc - 1, by omega⟩)
    (k : ℕ) (hk : k < n') :
    P.xi ⟨f + 1 + (k + 1), by have := h.hm; omega⟩ < P.xi ⟨fc + 1, by omega⟩ + 1 ↔
    P.zeta ⟨botColIndex f l k, by
        have := h.hm; have := h.hl
        unfold botColIndex; split_ifs <;> omega⟩ < P.xi ⟨fc + 1, by omega⟩ + 1 := by
  have hm := h.hm
  have hfl := h.hfl
  by_cases hk1 : fc ≤ f + k + 1
  · have h1 : P.xi ⟨f + 1 + (k + 1), by omega⟩ ≤ P.xi ⟨fc + 1, by omega⟩ :=
      P.xi_strictAnti.antitone (Fin.mk_le_mk.mpr (by omega))
    have h2 : P.zeta ⟨botColIndex f l k, by unfold botColIndex; split_ifs <;> omega⟩ ≤
        P.zeta ⟨fc, by omega⟩ :=
      P.zeta_strictAnti.antitone (Fin.mk_le_mk.mpr (by unfold botColIndex; split_ifs <;> omega))
    have h3 : P.zeta ⟨fc, by omega⟩ ≤ P.xi ⟨fc + 1, by omega⟩ := P.zeta_le_xi_succ ⟨fc, by omega⟩
    constructor <;> intro hh <;> omega
  · have h1 : P.xi ⟨fc, by omega⟩ ≤ P.xi ⟨f + 1 + (k + 1), by omega⟩ :=
      P.xi_strictAnti.antitone (Fin.mk_le_mk.mpr (by omega))
    have h1' : P.xi ⟨fc + 1, by omega⟩ < P.xi ⟨fc, by omega⟩ :=
      P.xi_strictAnti (Fin.mk_lt_mk.mpr (by omega))
    have h2 : P.zeta ⟨fc - 1, by omega⟩ ≤ P.zeta ⟨botColIndex f l k, by
        unfold botColIndex; split_ifs <;> omega⟩ :=
      P.zeta_strictAnti.antitone (Fin.mk_le_mk.mpr (by unfold botColIndex; split_ifs <;> omega))
    constructor <;> intro hh <;> omega

/-- **The residue window of a regular child below the occurrence, inside the bottom cap.** -/
theorem bot_child_residue_window {X : Diagram} {hX : IsConnectedSkew X}
    (c : SelectedCoordinate X hX) (h : BotCapHyps P f l n') (Q : SkewGluing.Profile n')
    (hQx : Q.xi = (botBoard P h).row) (hQz : Q.zeta = (botBoard P h).col)
    (hreg : c.residueMap (MvPolynomial.pderiv (SkewRibbonPeriod.toCornerProfile Q).topVar
      (SkewRibbonPeriod.toCornerProfile Q).schur) ≠ 0)
    {fc lc : ℕ} (hlf : l < fc) (hfcl : fc ≤ lc) (hlc : lc < m)
    (hcutf : P.xi ⟨fc + 1, by have := h.hm; omega⟩ < P.zeta ⟨fc - 1, by omega⟩)
    (hright : lc + 1 = m ∨ ∀ (hlt : lc + 1 < m), P.xi ⟨lc + 2, by omega⟩ < P.zeta ⟨lc, by omega⟩)
    (hin : ∀ (j : ℕ) (hj : j + 1 < m + 1), fc < j → j ≤ lc →
      P.zeta ⟨j - 1, by omega⟩ ≤ P.xi ⟨j + 1, hj⟩)
    (hgen : P.zeta ⟨fc, by omega⟩ < P.xi ⟨fc + 1, by have := h.hm; omega⟩) :
    ∃ (a d : ℕ), (a : ℤ) = P.zeta ⟨lc, by omega⟩ - P.zeta ⟨m, by omega⟩ ∧
      (d : ℤ) = P.xi ⟨fc + 1, by have := h.hm; omega⟩ - P.zeta ⟨lc, by omega⟩ ∧
      ∃ (R S : Fin (interiorBlockLength (SkewRibbonPeriod.toCornerProfile Q)
            ⟨fc - f - 1, by have := h.hm; have := h.hfl; omega⟩ + 1) ↪ Fin (d + 1))
        (W : ResidueChildWindow c ((SkewRibbonPeriod.toCornerProfile Q).topVar + 1) (d + 1)
          (Fin n') (Fin (interiorBlockLength (SkewRibbonPeriod.toCornerProfile Q)
            ⟨fc - f - 1, by have := h.hm; have := h.hfl; omega⟩ + 1)) R S),
        W.start = a ∧
        W.rows = (Fin.succEmb n').trans (residueProbeRows (SkewRibbonPeriod.toCornerProfile Q)) ∧
        W.cols = Fin.castSuccEmb.trans (residueProbeCols (SkewRibbonPeriod.toCornerProfile Q)) ∧
        W.index = originalChildIndex (SkewRibbonPeriod.toCornerProfile Q)
          ⟨fc - f - 1, by have := h.hm; have := h.hfl; omega⟩ ∧
        (SkewRibbonPeriod.toCornerProfile Q).zeta (interiorBlockLast
          (SkewRibbonPeriod.toCornerProfile Q)
          ⟨fc - f - 1, by have := h.hm; have := h.hfl; omega⟩).castSucc = (a : ℤ) := by
  have hm := h.hm
  have hfl := h.hfl
  let Qc := SkewRibbonPeriod.toCornerProfile Q
  let iq : Fin n' := ⟨fc - f - 1, by omega⟩
  have blk := botQ_child_block P h Q hQx hQz hlf hfcl hlc hcutf hright hin
  have hz_iq : Q.zeta iq.castSucc = P.zeta ⟨fc, by omega⟩ - P.zeta ⟨m, by omega⟩ := by
    rw [botQ_zeta P h Q hQz iq]
    have e : (⟨botColIndex f l iq.val, by unfold botColIndex; split_ifs <;> omega⟩ :
        Fin (m + 1)) = ⟨fc, by omega⟩ :=
      Fin.ext (by simp only [iq]; unfold botColIndex; split_ifs <;> omega)
    rw [e]
  have hx_iq : Q.xi iq.succ = P.xi ⟨fc + 1, by omega⟩ - P.zeta ⟨m, by omega⟩ := by
    rw [botQ_xi P h Q hQx iq]
    have e : (⟨f + 1 + (iq.val + 1), by omega⟩ : Fin (m + 1)) = ⟨fc + 1, by omega⟩ :=
      Fin.ext (by simp only [iq]; omega)
    rw [e]
  have hgenQ : Qc.zeta iq.castSucc < Qc.xi iq.succ := by
    change Q.zeta iq.castSucc < Q.xi iq.succ
    rw [hz_iq, hx_iq]
    omega
  let Y := interiorBlockCells Qc iq
  have hYc : IsConnectedSkew Y := (interiorBlockCells_connected Qc iq hgenQ)
  let jl : Fin n' := ⟨lc - f - 1, by omega⟩
  have hz_l : Q.zeta jl.castSucc = P.zeta ⟨lc, by omega⟩ - P.zeta ⟨m, by omega⟩ := by
    rw [botQ_zeta P h Q hQz jl]
    have e : (⟨botColIndex f l jl.val, by unfold botColIndex; split_ifs <;> omega⟩ :
        Fin (m + 1)) = ⟨lc, by omega⟩ :=
      Fin.ext (by simp only [jl]; unfold botColIndex; split_ifs <;> omega)
    rw [e]
  have hmin : CornerGluing.minContent Y =
      P.zeta ⟨lc, by omega⟩ - P.zeta ⟨m, by omega⟩ := by
    have := interiorBlockCells_minContent Qc iq hgenQ
    rw [blk.2] at this
    exact this.trans hz_l
  have hmax : CornerGluing.maxContent Y =
      P.xi ⟨fc + 1, by omega⟩ - P.zeta ⟨m, by omega⟩ - 1 := by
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
  have hLl : P.zeta ⟨m, by omega⟩ ≤ P.zeta ⟨lc, by omega⟩ :=
    P.zeta_strictAnti.antitone (Fin.mk_le_mk.mpr (by omega))
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = P.zeta ⟨lc, by omega⟩ - P.zeta ⟨m, by omega⟩ :=
    ⟨(P.zeta ⟨lc, by omega⟩ - P.zeta ⟨m, by omega⟩).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hbefore : HasPhysicalSquareCutBefore Q.cells a := by
    refine bot_cut_diagram P h Q a hQx hQz ?_
    intro k hk
    have := bot_start_cut P h (by omega) hlc hright k hk
    rw [ha]; simpa using this
  have hafter : HasPhysicalSquareCutBefore Q.cells (a + (span Y + 1)) := by
    have hae : ((a + (span Y + 1) : ℕ) : ℤ) + P.zeta ⟨m, by omega⟩ =
        P.xi ⟨fc + 1, by omega⟩ + 1 := by
      push_cast; rw [hspan, ha]; ring
    refine bot_cut_diagram P h Q (a + (span Y + 1)) hQx hQz ?_
    intro k hk
    rw [hae]
    exact bot_end_cut P h hlf (by omega) hcutf k hk
  have hl' : Qc.zeta (interiorBlockLast Qc iq).castSucc = (a : ℤ) := by
    rw [blk.2]; change Q.zeta jl.castSucc = _; rw [hz_l, ha]
  have hh : Qc.xi (interiorBlockFirst Qc iq).succ = (a : ℤ) + (span Y : ℤ) := by
    rw [blk.1]; change Q.xi iq.succ = _; rw [hx_iq, hspan, ha]; ring
  obtain ⟨R, S, W, hW, hWr, hWc, hWi⟩ := residue_child_window_of_block c Qc 0
    (CornerGluing.translate_zero.symm) iq a (span Y) hl' hh hbefore hafter hreg
  exact ⟨a, span Y, ha, by rw [hspan], R, S, W, hW, hWr, hWc, hWi, hl'⟩

/-- **The bottom-cap window and the native reference window of a regular child below the
occurrence, with common labels.** -/
theorem bot_child_window_pair {X : Diagram} {hX : IsConnectedSkew X}
    (c : SelectedCoordinate X hX) (h : BotCapHyps P f l n') (Q : SkewGluing.Profile n')
    (hQx : Q.xi = (botBoard P h).row) (hQz : Q.zeta = (botBoard P h).col)
    (hreg : c.residueMap (MvPolynomial.pderiv (SkewRibbonPeriod.toCornerProfile Q).topVar
      (SkewRibbonPeriod.toCornerProfile Q).schur) ≠ 0)
    {fc lc : ℕ} (hlf : l < fc) (hfcl : fc ≤ lc) (hlc : lc < m)
    (hcutf : P.xi ⟨fc + 1, by have := h.hm; omega⟩ < P.zeta ⟨fc - 1, by omega⟩)
    (hright : lc + 1 = m ∨ ∀ (hlt : lc + 1 < m), P.xi ⟨lc + 2, by omega⟩ < P.zeta ⟨lc, by omega⟩)
    (hin : ∀ (j : ℕ) (hj : j + 1 < m + 1), fc < j → j ≤ lc →
      P.zeta ⟨j - 1, by omega⟩ ≤ P.xi ⟨j + 1, hj⟩)
    (hgen : P.zeta ⟨fc, by omega⟩ < P.xi ⟨fc + 1, by have := h.hm; omega⟩)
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
            ⟨fc - f - 1, by have := h.hm; have := h.hfl; omega⟩ + 1) ↪
          Fin (span (ω.compose A) + 1))
      (W : ResidueChildWindow c ((SkewRibbonPeriod.toCornerProfile Q).topVar + 1)
        (span (ω.compose A) + 1) (Fin n')
        (Fin (interiorBlockLength (SkewRibbonPeriod.toCornerProfile Q)
          ⟨fc - f - 1, by have := h.hm; have := h.hfl; omega⟩ + 1)) R S)
      (U : ResidueChildWindow c (Paux.topVar + 1) (span (ω.compose A) + 1) (Fin nx)
        (Fin (interiorBlockLength (SkewRibbonPeriod.toCornerProfile Q)
          ⟨fc - f - 1, by have := h.hm; have := h.hfl; omega⟩ + 1)) R S),
      W.start = a ∧ U.start = ω.period.toNat := by
  have hm := h.hm
  have hfl := h.hfl
  obtain ⟨a, d, ha, hd, R, S, W, hWs, hWr, hWc, hWi, hlz⟩ :=
    bot_child_residue_window P c h Q hQx hQz hreg hlf hfcl hlc hcutf hright hin hgen
  have blk := botQ_child_block P h Q hQx hQz hlf hfcl hlc hcutf hright hin
  have hQfirst : (interiorBlockFirst (SkewRibbonPeriod.toCornerProfile Q)
      ⟨fc - f - 1, by omega⟩).val = fc - f - 1 := congrArg Fin.val blk.1
  have hQlast : (interiorBlockLast (SkewRibbonPeriod.toCornerProfile Q)
      ⟨fc - f - 1, by omega⟩).val = (fc - f - 1) + (lc - fc) := by
    have := congrArg Fin.val blk.2
    simp only at this
    omega
  obtain ⟨hdd, U, hU⟩ := child_window_pair_core c P (SkewRibbonPeriod.toCornerProfile Q)
    (⟨fc - f - 1, by omega⟩ : Fin n') (κ0 := P.zeta ⟨m, by omega⟩) hfcl hlc ic hfd hld hgenic
    hQfirst hQlast
    (by
      intro k hk ha'
      have hkk : fc - f - 1 + k < n' := by omega
      have e : (⟨(interiorBlockFirst (SkewRibbonPeriod.toCornerProfile Q)
          ⟨fc - f - 1, by omega⟩).val + k, ha'⟩ : Fin n') = ⟨fc - f - 1 + k, hkk⟩ :=
        Fin.ext (by simp only; omega)
      rw [e]
      constructor
      · change Q.xi (⟨fc - f - 1 + k, hkk⟩ : Fin n').succ = _
        rw [botQ_xi P h Q hQx]
        have e2 : (⟨f + 1 + ((⟨fc - f - 1 + k, hkk⟩ : Fin n').val + 1), by omega⟩ :
            Fin (m + 1)) = ⟨fc + k + 1, by omega⟩ :=
          Fin.ext (by simp only; omega)
        rw [e2]
      · change Q.zeta (⟨fc - f - 1 + k, hkk⟩ : Fin n').castSucc = _
        rw [botQ_zeta P h Q hQz]
        have e2 : (⟨botColIndex f l (⟨fc - f - 1 + k, hkk⟩ : Fin n').val, by
            unfold botColIndex; split_ifs <;> omega⟩ : Fin (m + 1)) = ⟨fc + k, by omega⟩ :=
          Fin.ext (by simp only; unfold botColIndex; split_ifs <;> omega)
        rw [e2]) hd W hWs hWr hWc hWi hlz hω hca hp hw hA hhigh hchild Paux uaux hPaux w hcls
  subst hdd
  exact ⟨a, R, S, W, U, hWs, hU⟩

end BotQ

end SkewRestorationBash
