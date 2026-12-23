/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.LiveCapAssembly

/-!
# A connected beta board is the profile of a connected skew diagram

A connected full beta board \(U\), translated so that its last column beta is zero, is the beta
board of a valid profile, and the connected skew diagram of that profile has right coframe
`physicalCoframe U`.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)

/-- The normalized beta pair of a connected full beta board. -/
def betaNormalizedPair {m : ℕ} (U : BetaDiagram (m + 1)) (hU : U.Connected) :
    SkewGluing.Profile.BetaPair m where
  xi i := U.row i - U.col (Fin.last m)
  zeta i := U.col i - U.col (Fin.last m)
  xi_strictAnti := fun i j h => by
    have := U.row_strictAnti h
    dsimp only
    omega
  zeta_strictAnti := fun i j h => by
    have := U.col_strictAnti h
    dsimp only
    omega
  zeta_last := by simp
  zeta_le_xi_succ := fun j => by
    have := hU.2 j.castSucc (by simp only [Fin.val_castSucc]; omega)
    have h2 : U.col j.castSucc ≤ U.row j.succ := this
    omega
  xi_last_pos := by
    have := U.row_nonempty (Fin.last m)
    omega

open SkewCoframeRigidity.Coframe (coframeOf properMatrixOf topVecOf coframeVecOf colPos)

/-- The right coframe depends on a beta board only through differences of its betas. -/
theorem coframeOf_shift {L : Type*} [Field L] (h : ℕ → L) {n : ℕ} (D D' : BetaDiagram (n + 1))
    (c : ℤ) (hrow : ∀ i, D'.row i = D.row i - c) (hcol : ∀ i, D'.col i = D.col i - c) :
    coframeOf h D' = coframeOf h D := by
  have hP : properMatrixOf h D' = properMatrixOf h D := by
    ext i j
    simp only [properMatrixOf, Matrix.of_apply, hrow, hcol, sub_sub_sub_cancel_right]
  have hT : topVecOf h D' = topVecOf h D := by
    funext i
    simp only [topVecOf, hrow, hcol, sub_sub_sub_cancel_right]
  have hC : colPos D' = colPos D := by
    funext j
    simp only [colPos, hcol, sub_sub_sub_cancel_right]
  unfold coframeOf coframeVecOf
  rw [hP, hT, hC]

/-- A connected full beta board is realized by a connected skew diagram with the same right
coframe. -/
theorem betaDiagram_realized {m : ℕ} (U : BetaDiagram (m + 1)) (hU : U.Connected) :
    ∃ V : Diagram, IsConnectedSkew V ∧ cellPhysicalCoframe V = physicalCoframe U ∧
      SkewGluing.span V = SkewCoframeRigidity.Coframe.span U := by
  let B := betaNormalizedPair U hU
  let P := SkewGluing.Profile.ofBetaPair B
  have hP : SkewGluing.Profile.toBetaPair P = B :=
    SkewGluing.Profile.equivBetaPair.right_inv B
  have hxi : P.xi = B.xi := congrArg SkewGluing.Profile.BetaPair.xi hP
  have hze : P.zeta = B.zeta := congrArg SkewGluing.Profile.BetaPair.zeta hP
  refine ⟨P.cells, P.isConnectedSkew_cells, ?_, ?_⟩
  swap
  · rw [← profileBetaDiagram_span]
    unfold SkewCoframeRigidity.Coframe.span SkewCofactorIndependence.BetaDiagram.largestLabel
    simp only [profileBetaDiagram, hxi, hze, B, betaNormalizedPair]
    congr 1
    omega
  unfold cellPhysicalCoframe
  rw [SkewGluing.cellProfile_cells]
  unfold physicalCoframe
  exact coframeOf_shift physicalCoframeLetters U (profileBetaDiagram P) (U.col (Fin.last m))
    (fun i => by simp only [profileBetaDiagram, hxi, B, betaNormalizedPair])
    (fun i => by simp only [profileBetaDiagram, hze, B, betaNormalizedPair])

/-- The canonical realization of a connected beta board. -/
noncomputable def betaRealize {m : ℕ} (U : BetaDiagram (m + 1)) (hU : U.Connected) : Diagram :=
  (SkewGluing.Profile.ofBetaPair (betaNormalizedPair U hU)).cells

theorem betaRealize_connected {m : ℕ} (U : BetaDiagram (m + 1)) (hU : U.Connected) :
    IsConnectedSkew (betaRealize U hU) :=
  (SkewGluing.Profile.ofBetaPair (betaNormalizedPair U hU)).isConnectedSkew_cells

private theorem betaRealize_xi_zeta {m : ℕ} (U : BetaDiagram (m + 1)) (hU : U.Connected) :
    (SkewGluing.Profile.ofBetaPair (betaNormalizedPair U hU)).xi =
        (betaNormalizedPair U hU).xi ∧
      (SkewGluing.Profile.ofBetaPair (betaNormalizedPair U hU)).zeta =
        (betaNormalizedPair U hU).zeta := by
  have hP : SkewGluing.Profile.toBetaPair (SkewGluing.Profile.ofBetaPair
      (betaNormalizedPair U hU)) = betaNormalizedPair U hU :=
    SkewGluing.Profile.equivBetaPair.right_inv _
  exact ⟨congrArg SkewGluing.Profile.BetaPair.xi hP, congrArg SkewGluing.Profile.BetaPair.zeta hP⟩

theorem betaRealize_mem_betaX {m : ℕ} (U : BetaDiagram (m + 1)) (hU : U.Connected) (k : ℤ) :
    k ∈ SkewRibbonPeriod.betaX (betaRealize U hU) ↔ ∃ i, U.row i - U.col (Fin.last m) = k := by
  have hm : ∀ k : ℤ, k ∈ SkewRibbonPeriod.betaX (betaRealize U hU) ↔
      ∃ i, (cellProfile (betaRealize U hU)).2.xi i = k := fun k => by
    unfold SkewRibbonPeriod.betaX; simp
  rw [hm]
  unfold betaRealize
  rw [SkewGluing.cellProfile_cells]
  have := (betaRealize_xi_zeta U hU).1
  simp only [this]
  rfl

theorem betaRealize_mem_betaY {m : ℕ} (U : BetaDiagram (m + 1)) (hU : U.Connected) (k : ℤ) :
    k ∈ SkewRibbonPeriod.betaY (betaRealize U hU) ↔ ∃ i, U.col i - U.col (Fin.last m) = k := by
  have hm : ∀ k : ℤ, k ∈ SkewRibbonPeriod.betaY (betaRealize U hU) ↔
      ∃ i, (cellProfile (betaRealize U hU)).2.zeta i = k := fun k => by
    unfold SkewRibbonPeriod.betaY; simp
  rw [hm]
  unfold betaRealize
  rw [SkewGluing.cellProfile_cells]
  have := (betaRealize_xi_zeta U hU).2
  simp only [this]
  rfl

theorem betaRealize_span {m : ℕ} (U : BetaDiagram (m + 1)) (hU : U.Connected) :
    SkewGluing.span (betaRealize U hU) = SkewCoframeRigidity.Coframe.span U := by
  obtain ⟨hxi, hze⟩ := betaRealize_xi_zeta U hU
  unfold betaRealize
  rw [← profileBetaDiagram_span]
  unfold SkewCoframeRigidity.Coframe.span SkewCofactorIndependence.BetaDiagram.largestLabel
  have h0 : (SkewGluing.Profile.ofBetaPair (betaNormalizedPair U hU)).xi 0 =
      U.row 0 - U.col (Fin.last m) := congrFun hxi 0
  have h1 : (SkewGluing.Profile.ofBetaPair (betaNormalizedPair U hU)).zeta (Fin.last m) =
      U.col (Fin.last m) - U.col (Fin.last m) := congrFun hze (Fin.last m)
  simp only [profileBetaDiagram]
  congr 1
  omega

theorem betaRealize_coframe {m : ℕ} (U : BetaDiagram (m + 1)) (hU : U.Connected) :
    cellPhysicalCoframe (betaRealize U hU) = physicalCoframe U := by
  unfold betaRealize
  have hxz := betaRealize_xi_zeta U hU
  unfold cellPhysicalCoframe
  rw [SkewGluing.cellProfile_cells]
  unfold physicalCoframe
  exact coframeOf_shift physicalCoframeLetters U _ (U.col (Fin.last m))
    (fun i => congrFun hxz.1 i)
    (fun i => congrFun hxz.2 i)

theorem betaRealize_span_eq {m w : ℕ} (U : BetaDiagram (m + 1)) (hU : U.Connected)
    (h : SkewCoframeRigidity.Coframe.span U = w) : SkewGluing.span (betaRealize U hU) = w := by
  rw [betaRealize_span, h]

/-- The coframe of the half-turn of the realization is that of the half-turn of the board. -/
theorem betaRealize_rotate_coframe {m : ℕ} (U : BetaDiagram (m + 1)) (hU : U.Connected) :
    cellPhysicalCoframe (SkewGluing.rotate (betaRealize U hU)) =
      physicalCoframe (U.rotation) := by
  have hV : cellProfile (betaRealize U hU) =
      ⟨m, SkewGluing.Profile.ofBetaPair (betaNormalizedPair U hU)⟩ := by
    unfold betaRealize
    exact SkewGluing.cellProfile_cells _
  obtain ⟨hxi, hze⟩ := betaRealize_xi_zeta U hU
  unfold cellPhysicalCoframe
  rw [SkewGluing.cellProfile_rotate (betaRealize_connected U hU), hV]
  show physicalCoframe (profileBetaDiagram
    (SkewGluing.Profile.ofBetaPair (betaNormalizedPair U hU)).rotate) = _
  rw [profileBetaDiagram_rotate]
  unfold physicalCoframe
  refine coframeOf_shift physicalCoframeLetters (U.rotation) _
    (-(U.col (Fin.last m))) (fun i => ?_) (fun i => ?_)
  · have h0 : (SkewGluing.Profile.ofBetaPair (betaNormalizedPair U hU)).xi 0 =
        U.row 0 - U.col (Fin.last m) := congrFun hxi 0
    have h1 : (SkewGluing.Profile.ofBetaPair (betaNormalizedPair U hU)).zeta i.rev =
        U.col i.rev - U.col (Fin.last m) := congrFun hze i.rev
    have h2 : (SkewGluing.Profile.ofBetaPair (betaNormalizedPair U hU)).zeta (Fin.last m) =
        U.col (Fin.last m) - U.col (Fin.last m) := congrFun hze (Fin.last m)
    simp only [SkewCofactorIndependence.BetaDiagram.rotation, profileBetaDiagram,
      SkewCofactorIndependence.BetaDiagram.largestLabel]
    omega
  · have h0 : (SkewGluing.Profile.ofBetaPair (betaNormalizedPair U hU)).xi 0 =
        U.row 0 - U.col (Fin.last m) := congrFun hxi 0
    have h1 : (SkewGluing.Profile.ofBetaPair (betaNormalizedPair U hU)).xi i.rev =
        U.row i.rev - U.col (Fin.last m) := congrFun hxi i.rev
    have h2 : (SkewGluing.Profile.ofBetaPair (betaNormalizedPair U hU)).zeta (Fin.last m) =
        U.col (Fin.last m) - U.col (Fin.last m) := congrFun hze (Fin.last m)
    simp only [SkewCofactorIndependence.BetaDiagram.rotation, profileBetaDiagram,
      SkewCofactorIndependence.BetaDiagram.largestLabel]
    omega

end SkewRestorationBash
