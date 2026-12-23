-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/Core/ProfileChild.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Core/ProfileChild.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/Core/ProfileChild.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.Saturation.Core.Gaps
import SkewRibbonPeriod.CellCut.Saturation.Contraction.MinimumChild

/-!
# The minimum child of a cell-interior connected profile

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), `eq:cut-creation` at the minimum layer: the hypotheses
of the minimum-child identity `psi_boardQ_child` (strictly decreasing beta lists, positive rows,
Hessenberg shape, gaps in `{0, 1}`) hold for a connected profile with `κ = h_1^c` and the interior
row inequalities.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative SkewGluing MvPolynomial

/-- **Minimum child of a profile.**  For a connected profile with `κ = h_1^c` and the interior row
inequalities, the layer `c' + 1` contraction of `Q_C` (`c'` the number of gap-one edges) is
`(-1)^{c'}` times the ribbon determinant of the minimum child. -/
theorem psi_profile_child {n : ℕ} (P : Profile n) (c : ℕ)
    (h : betaDet (fun i : Fin n => P.xi i.succ) (fun i : Fin n => P.zeta i.castSucc) =
      (X 1 : Lam) ^ c)
    (hint : ∀ (a b : Fin n) (hb : (b : ℕ) = a + 1), P.g a + P.g b < P.r b.castSucc) :
    psi ((gapOne P.xi P.zeta).card + 1) (boardQ P.xi P.zeta) =
      (-1) ^ (gapOne P.xi P.zeta).card *
        ribbonDet (childBoundary P.xi P.zeta (Nat.succ_pos n)) ((gapOne P.xi P.zeta).card + 1) := by
  refine psi_boardQ_child (Nat.succ_pos n) P.xi_strictAnti P.zeta_strictAnti
    (fun i => by have := P.xi_sub_zeta i; have := P.r_pos i; omega)
    (profile_hessenberg P hint) ?_
  intro j k hjk
  have hj : (j : ℕ) < n := by have := k.isLt; omega
  have e1 : (⟨j, hj⟩ : Fin n).castSucc = j := Fin.ext rfl
  have e2 : (⟨j, hj⟩ : Fin n).succ = k := Fin.ext (by simp [hjk])
  have := P.xi_succ_sub_zeta_castSucc ⟨j, hj⟩
  rw [e1, e2] at this
  rw [this]
  have hg := gaps_zero_one P c h ⟨j, hj⟩
  omega

/-- The frame of a connected profile: the last column label is `0`, and the board hypotheses of
vertex saturation (strict beta lists, positive rows) hold; the top row label is the span. -/
theorem profile_frame {n : ℕ} (P : Profile n) :
    P.zeta ⟨n, Nat.lt_succ_self n⟩ = 0 ∧ StrictAnti P.xi ∧ StrictAnti P.zeta ∧
      (∀ i, P.zeta i < P.xi i) ∧
      P.xi ⟨0, Nat.succ_pos n⟩ - P.zeta ⟨(n + 1) - 1, by omega⟩ = P.xi 0 - P.zeta (Fin.last n) := by
  refine ⟨P.zeta_last, P.xi_strictAnti, P.zeta_strictAnti,
    fun i => by have := P.xi_sub_zeta i; have := P.r_pos i; omega, ?_⟩
  have : (⟨(n + 1) - 1, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp)
  rw [this]; rfl

end SkewRibbonPeriod
