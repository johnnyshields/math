/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MateSingleLiveWords
import SkewRestorationBash.Exit.MateRotationProfile
import SkewRestorationBash.Exit.MateOmitsRow
import SkewRestorationBash.Exit.RibbonOrdinaryAsymPairSum

/-!
# The cleared live identity of a singly live pin of the mate

At a pin where one reading of the mate is live, the cap flags of the two readings are those of a
board `U` and its half-turn.  The cleared identity of the live window against the cap window then
has a left series that agrees, through the inclusive width, with the center of the cap of the other
reading.
-/

open scoped Matrix BigOperators Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (CohField rowSet colSet)

/-- **The identity at a live pin of a diagram `D` whose cap flags are those of `U`, with the cap
of `D'` carrying the flags of the half-turn of `U`.** -/
theorem pin_identity_core {D D' : Diagram} {N p w k m : ℕ} (U : BetaDiagram (m + 1))
    (hU : U.Connected) (hD : IsConnectedSkew D) (hD' : IsConnectedSkew D')
    (hNH : span D = N + 1) (hw : 0 < w) (hk : 0 < k) (hpw : w < p)
    (hfit : k * p + (w + 1) ≤ N + 1)
    (hcap : HasPhysicalSquareCutBefore D (w + 1)) (hcap' : HasPhysicalSquareCutBefore D' (w + 1))
    (hl : HasPhysicalSquareCutBefore D (k * p))
    (hr : HasPhysicalSquareCutBefore D (k * p + (w + 1)))
    {Wd : Diagram} (hWd : IsConnectedSkew Wd) (α : markedCapLowerField w)
    (hα : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile Wd).2)
    (hscU : cellSchur (betaRealize U hU) = cellSchur Wd)
    (hUs : SkewCoframeRigidity.Coframe.span U = w)
    (hcols : (OneTailActualCap.ofCut D w hcap).cols.map Fin.valEmbedding = colSet U)
    (hrows : ∃ s ∈ insert w (rowSet U),
      s ∉ (OneTailActualCap.ofCut D w hcap).rows.map Fin.valEmbedding ∧
      (OneTailActualCap.ofCut D w hcap).rows.map Fin.valEmbedding =
        (insert w (rowSet U)).erase s)
    (hcols' : (OneTailActualCap.ofCut D' w hcap').cols.map Fin.valEmbedding = colSet U.rotation)
    (hrows' : ∃ s ∈ insert w (rowSet U.rotation),
      s ∉ (OneTailActualCap.ofCut D' w hcap').rows.map Fin.valEmbedding ∧
      (OneTailActualCap.ofCut D' w hcap').rows.map Fin.valEmbedding =
        (insert w (rowSet U.rotation)).erase s)
    (hwords : ∀ c : ℕ, c ≤ w → Xw D ((k * p + c : ℕ) : ℤ) = Xw (betaRealize U hU) (c : ℤ) ∧
      Yw D ((k * p + c : ℕ) : ℤ) = Yw (betaRealize U hU) (c : ℤ)) :
    ∃ L : PowerSeries PhysicalCoframeField,
      (∀ i ≤ w, PowerSeries.coeff i (PowerSeries.map positiveRawEmbedding L) =
        PowerSeries.coeff i (capCenterCoh D' w α)) ∧
      ∀ hTop : (cellProfile D).2.xi 0 = ((N + 1 : ℕ) : ℤ),
        positiveRawEmbedding (ordinaryBalancedRaw w α) •
            (emptyRibbonPhysicalQ D hTop).submatrix (strideWindow hfit) (strideWindow hfit) =
          positiveRawEmbedding (ordinaryBalancedRaw w α) •
            (emptyRibbonPhysicalQ D hTop).submatrix
              (strideWindow (show 0 + (w + 1) ≤ N + 1 by omega))
              (strideWindow (show 0 + (w + 1) ≤ N + 1 by omega)) -
          coframeTensor w 1 (PowerSeries.map positiveRawEmbedding
            (L * (directedMarkedCap D w : PowerSeries PhysicalCoframeField))) := by
  have hWm := betaRealize_connected U hU
  have hspanU := betaRealize_span_eq U hU hUs
  have hUr := betaRealize_connected U.rotation hU.rotation
  have hUsr : SkewCoframeRigidity.Coframe.span U.rotation = w :=
    (SkewCoframeRigidity.Coframe.span_rotation U).trans hUs
  have hαWm : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile (betaRealize U hU)).2 :=
    hα.trans (ordinary_one_tail_monic_of_whole hWd hWm hscU.symm)
  have hscr : cellSchur (betaRealize U.rotation hU.rotation) = cellSchur Wd :=
    (betaRealize_rotation_schur U hU).trans hscU
  have hαr : noTailTopEval w (X - C α) =
      noTailPanelMonic (cellProfile (betaRealize U.rotation hU.rotation)).2 :=
    hα.trans (ordinary_one_tail_monic_of_whole hWd hUr hscr.symm)
  -- the cap flags give `OmitsRow`
  obtain ⟨s, hs, -, hrowsE⟩ := hrows
  obtain ⟨-, hsw⟩ := bounds_of_mem_insert_rowSet U (by rw [hUs]; exact hs)
  rw [hUs] at hsw
  have hOm := omitsRow_of_cap_flags U hU hUs (OneTailActualCap.ofCut D w hcap) hrowsE hcols hs
    hsw hspanU
  obtain ⟨s', hs', -, hrowsE'⟩ := hrows'
  obtain ⟨-, hsw'⟩ := bounds_of_mem_insert_rowSet U.rotation (by rw [hUsr]; exact hs')
  rw [hUsr] at hsw'
  have hOm' := omitsRow_of_cap_flags U.rotation hU.rotation hUsr (OneTailActualCap.ofCut D' w hcap')
    hrowsE' hcols' hs' hsw' (betaRealize_span_eq _ _ hUsr)
  refine ⟨cellPhysicalCoframe (rotate (betaRealize U hU)), ?_, fun hTop => ?_⟩
  · intro i hi
    have h := capCenterCoh_coeff (OneTailActualCap.ofCut D' w hcap') hUr (betaRealize_span_eq _ _ hUsr)
      α hαr _ _ hOm' i hi
    rw [betaRealize_rotate_coframe U hU, ← betaRealize_coframe U.rotation hU.rotation]
    exact h
  · have hlt : w < N + 1 := by omega
    have hg : wholeCreationCoefficients (cellProfile D).2 hTop 0 = 1 :=
      embedded_creation_coefficient_zero _ _ _ (whole_proper_cols_ne_zero _ hTop)
    exact mate_cleared_live_window hD hWm hTop (t₁ := k * p) (a := 0)
      (Nat.mul_pos hk (by omega)) hfit (by omega) hlt hl hr hcap hwords hspanU hw α hαWm
      (OneTailActualCap.ofCut D w hcap) ⟨s, by omega⟩ hOm hg

end SkewRestorationBash
