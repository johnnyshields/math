-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/ProfileBridge.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/ProfileBridge.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/ProfileBridge.lean (dependency closure of the cell admission)
import SkewGluing.Irreducibility
import SkewRibbonRecognition.Comparison.EndpointData

/-!
# Connected normalized beta diagrams are profiles

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Endpoint scalars and ordinary
reflection" (`app:endpoints`, `ph:endpoint-splice`).

A connected normalized beta diagram is the beta diagram of a profile, and its Jacobi-Trudi
determinant in the letters of `Λ` is the skew Schur function of that profile.  So the Schur function
of a connected normalized beta diagram, such as a splice, is irreducible in `Λ`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewGluing SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe SkewRibbonRecognition.Comparison

variable {n : ℕ}

/-- The profile of a connected normalized beta diagram. -/
noncomputable def profileOfConnected (D : BetaDiagram (n + 1)) (hN : IsNorm D)
    (hc : D.Connected) : Profile n :=
  Profile.ofBetaPair
    { xi := D.row
      zeta := D.col
      xi_strictAnti := D.row_strictAnti
      zeta_strictAnti := D.col_strictAnti
      zeta_last := hN
      zeta_le_xi_succ := fun j => hc.2 j.castSucc (by simp)
      xi_last_pos := row_pos_of_norm' D hN (Fin.last n) }
where
  row_pos_of_norm' {m : ℕ} (D : BetaDiagram (m + 1)) (hD : IsNorm D) (i : Fin (m + 1)) :
      0 < D.row i := by
    have := D.row_nonempty i
    have := col_nonneg D hD i
    omega

theorem betaDiagramOf_profileOfConnected (D : BetaDiagram (n + 1)) (hN : IsNorm D)
    (hc : D.Connected) : betaDiagramOf (profileOfConnected D hN hc) = D := by
  have h := Profile.equivBetaPair.right_inv
    ({ xi := D.row
       zeta := D.col
       xi_strictAnti := D.row_strictAnti
       zeta_strictAnti := D.col_strictAnti
       zeta_last := hN
       zeta_le_xi_succ := fun j => hc.2 j.castSucc (by simp)
       xi_last_pos := by
         have := D.row_nonempty (Fin.last n)
         have := col_nonneg D hN (Fin.last n)
         omega } : Profile.BetaPair n)
  have hx : (profileOfConnected D hN hc).xi = D.row := congrArg Profile.BetaPair.xi h
  have hz : (profileOfConnected D hN hc).zeta = D.col := congrArg Profile.BetaPair.zeta h
  cases D
  simp only [betaDiagramOf, hx, hz]

theorem schurOf_betaDiagramOf (P : Profile n) :
    schurOf lambdaLetters (betaDiagramOf P) = P.schur := by
  unfold schurOf Profile.schur fullMatrixOf
  refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
  simp [Matrix.of_apply, betaDiagramOf, letterOf, hh, lambdaLetters]

/-- **The Schur function of a connected normalized beta diagram is irreducible in `Λ`.** -/
theorem irreducible_schurOf_connected (D : BetaDiagram (n + 1)) (hN : IsNorm D)
    (hc : D.Connected) : Irreducible (schurOf lambdaLetters D) := by
  rw [← betaDiagramOf_profileOfConnected D hN hc, schurOf_betaDiagramOf]
  exact barekatIrreducibility _ _

end SkewRibbonRecognition.Endpoints
