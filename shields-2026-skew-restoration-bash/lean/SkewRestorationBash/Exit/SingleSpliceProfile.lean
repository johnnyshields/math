/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymBetaRealize
import SkewRestorationBash.SelfRotation

/-!
# The profile of a normalized connected board

A connected normalized beta board is the beta diagram of a profile whose lists `ξ`, `ζ` are the
rows and columns of the board.  The proper flags of that profile are then the rows below the top
and the columns above the last.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)

/-- A connected normalized board is the beta diagram of a profile with the same lists. -/
theorem exists_profile_of_beta {m : ℕ} (U : BetaDiagram (m + 1)) (hU : U.Connected)
    (hN : U.col (Fin.last m) = 0) :
    ∃ P : SkewGluing.Profile m, P.xi = U.row ∧ P.zeta = U.col := by
  let B := betaNormalizedPair U hU
  let P := SkewGluing.Profile.ofBetaPair B
  have hP : SkewGluing.Profile.toBetaPair P = B :=
    SkewGluing.Profile.equivBetaPair.right_inv B
  refine ⟨P, ?_, ?_⟩
  · have hxi : P.xi = B.xi := congrArg SkewGluing.Profile.BetaPair.xi hP
    rw [hxi]; funext i; simp [B, betaNormalizedPair, hN]
  · have hze : P.zeta = B.zeta := congrArg SkewGluing.Profile.BetaPair.zeta hP
    rw [hze]; funext i; simp [B, betaNormalizedPair, hN]


theorem profile_proper_rows {m : ℕ} (U : BetaDiagram (m + 1)) (P : SkewGluing.Profile m)
    (hx : P.xi = U.row) : wholeProperRowFlags P = fun i : Fin m => U.row i.succ := by
  funext i; simp [wholeProperRowFlags, hx]

theorem profile_proper_cols {m : ℕ} (U : BetaDiagram (m + 1)) (P : SkewGluing.Profile m)
    (hz : P.zeta = U.col) : wholeProperColFlags P = fun i : Fin m => U.col i.castSucc := by
  funext i; simp [wholeProperColFlags, hz]

end SkewRestorationBash
