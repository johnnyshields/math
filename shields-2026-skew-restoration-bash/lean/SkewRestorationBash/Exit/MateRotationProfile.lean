/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymBetaRealize

/-!
# The profile of the realization of a half-turned board

The realization of the half-turn of a connected beta board has the profile of the half-turn of the
realization of the board.
-/

namespace SkewRestorationBash

open SkewAreaInduction SkewGluing
open SkewCofactorIndependence (BetaDiagram)

theorem betaRealize_rotation_profile {m : ℕ} (U : BetaDiagram (m + 1)) (hU : U.Connected) :
    cellProfile (betaRealize U.rotation hU.rotation) =
      cellProfile (SkewGluing.rotate (betaRealize U hU)) := by
  have hV : cellProfile (betaRealize U hU) =
      ⟨m, SkewGluing.Profile.ofBetaPair (betaNormalizedPair U hU)⟩ := by
    unfold betaRealize
    exact SkewGluing.cellProfile_cells _
  have hV' : cellProfile (betaRealize U.rotation hU.rotation) =
      ⟨m, SkewGluing.Profile.ofBetaPair (betaNormalizedPair U.rotation hU.rotation)⟩ := by
    unfold betaRealize
    exact SkewGluing.cellProfile_cells _
  rw [hV', SkewGluing.cellProfile_rotate (betaRealize_connected U hU), hV]
  congr 1
  refine SkewGluing.Profile.ext (funext fun i => ?_) (funext fun j => ?_)
  · simp only [SkewGluing.Profile.ofBetaPair, SkewGluing.Profile.rotate, betaNormalizedPair,
      SkewCofactorIndependence.BetaDiagram.rotation]
    congr 1
    omega
  · simp only [SkewGluing.Profile.ofBetaPair, SkewGluing.Profile.rotate, betaNormalizedPair,
      SkewCofactorIndependence.BetaDiagram.rotation, Fin.rev_succ, Fin.rev_castSucc]
    congr 1
    omega

theorem betaRealize_rotation_schur {m : ℕ} (U : BetaDiagram (m + 1)) (hU : U.Connected) :
    cellSchur (betaRealize U.rotation hU.rotation) = cellSchur (betaRealize U hU) := by
  have h1 := cellSchur_of_isConnectedSkew (betaRealize_connected U.rotation hU.rotation)
  have h2 := cellSchur_of_isConnectedSkew
    (isConnectedSkew_rotate (betaRealize_connected U hU))
  rw [h1, betaRealize_rotation_profile U hU, ← h2, cellSchur_rotate]

end SkewRestorationBash
