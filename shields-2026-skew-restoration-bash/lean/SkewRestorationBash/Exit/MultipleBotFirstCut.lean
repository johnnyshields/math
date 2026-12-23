/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleLinkGapCuts

/-!
# The first-period cut of the bottom cap

The bottom cap lies below the lowest occurrence and is in the parent's own coordinates (its last
column is `ζ_m = 0`).  A square cut of the parent at a position not above the occurrence's least
column `ζ_l` is a square cut of the cap: the flags of the cap below it are the parent's.  In
particular the parent's own cut at `p`, the first-period cut of the mate, is the cap's first-period
cut when `p ≤ ζ_l`.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (rowPos colPos)

section BotFirst

variable {m : ℕ} (P : SkewGluing.Profile m) {f l n' : ℕ}

/-- **A parent cut at or below the occurrence is a cut of the bottom cap.** -/
theorem bot_cut_of_parent (h : BotCapHyps P f l n') (Q : SkewGluing.Profile n')
    (hQx : Q.xi = (botBoard P h).row) (hQz : Q.zeta = (botBoard P h).col) (L : ℕ)
    (hL : (L : ℤ) ≤ P.zeta ⟨l, by have := h.hl; omega⟩)
    (hcut : HasSquareCutBefore (rowPos (profileBetaDiagram P)) (colPos (profileBetaDiagram P)) L) :
    HasPhysicalSquareCutBefore Q.cells L := by
  have hm := h.hm
  have hl := h.hl
  have hfl := h.hfl
  have hlast : P.zeta ⟨m, by omega⟩ = 0 := P.zeta_last
  refine bot_cut_diagram P h Q L hQx hQz ?_
  intro k hk
  rw [hlast, add_zero]
  by_cases hfk : f + k < l
  · have e : botColIndex f l k = f + k := by unfold botColIndex; simp [hfk]
    have e2 : (⟨botColIndex f l k, by unfold botColIndex; split_ifs <;> omega⟩ : Fin (m + 1)) =
        ⟨f + k, by omega⟩ := Fin.ext e
    rw [e2]
    have h1 : P.zeta ⟨l, by omega⟩ ≤ P.zeta ⟨f + k, by omega⟩ :=
      P.zeta_strictAnti.antitone (Fin.mk_le_mk.mpr (by omega))
    have h2 := h.hcut (f + k) (by omega) (by omega) (by omega)
    have h3 : P.xi ⟨f + k + 2, by omega⟩ = P.xi ⟨f + 1 + (k + 1), by omega⟩ :=
      congrArg P.xi (Fin.ext (by simp only; omega))
    constructor <;> intro hh <;> omega
  · have e : botColIndex f l k = f + k + 1 := by unfold botColIndex; simp [hfk]
    have e2 : (⟨botColIndex f l k, by unfold botColIndex; split_ifs <;> omega⟩ : Fin (m + 1)) =
        ⟨f + k + 1, by omega⟩ := Fin.ext e
    rw [e2]
    have := physical_cut_flags P hcut ⟨f + k + 1, by omega⟩
    have e3 : P.xi (Fin.succ (⟨f + k + 1, by omega⟩ : Fin m)) =
        P.xi ⟨f + 1 + (k + 1), by omega⟩ :=
      congrArg P.xi (Fin.ext (by
        show f + k + 1 + 1 = f + 1 + (k + 1)
        omega))
    rw [e3] at this
    exact this

/-- **The first-period cut of the bottom cap from the mate's own cut at `p`.** -/
theorem bot_first_period_cut (h : BotCapHyps P f l n') (Q : SkewGluing.Profile n')
    (hQx : Q.xi = (botBoard P h).row) (hQz : Q.zeta = (botBoard P h).col) {p : ℕ}
    (hp : (p : ℤ) ≤ P.zeta ⟨l, by have := h.hl; omega⟩)
    (hcut : HasSquareCutBefore (rowPos (profileBetaDiagram P)) (colPos (profileBetaDiagram P)) p) :
    HasPhysicalSquareCutBefore Q.cells p :=
  bot_cut_of_parent P h Q hQx hQz p hp hcut

end BotFirst

end SkewRestorationBash
