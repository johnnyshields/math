/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryBalancedSecondPole
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSingleTensorZ
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSectorSp
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpanningWords

/-!
# A nonzero residue at the selected root forces the live corner

An actual window head at the selected root is regular or occupied (`SecondPoleHeadObservation`).
A regular head has residue zero, an occupied head has the corner pole of the root; so a nonzero
cleared residue forces the corner to be that pole.  This replaces the statement that a nonzero
residue forces a nonzero corner when the other pole of a spanning zero board also gives nonzero
corners.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing
open SkewCoframeRigidity.Coframe (CohField)
open SkewAreaInduction (PhysicalCoframeField)

section SpWindow

variable {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Low" => markedCapLowerField w
local notation "PS" => PowerSeries Low

/-- A nonzero cleared residue at `α` of an observed head forces its corner to be the pole of `α`. -/
theorem tts_corner_of_residue_ne_zero {α : Low} {g : PSˣ} {A : Matrix Seat Seat CohField}
    {P : Matrix Seat Seat PhysicalCoframeField} (obs : SecondPoleHeadObservation α g A P)
    (hw : 0 < w) {V : Matrix Seat Seat Low}
    (hcl : HasClearedLiveMatrix (markedCapRawEval w) α P V) (hV : V ≠ 0) :
    A 0 (Fin.last w) = -(noTailTopEval w (X - C α))⁻¹ := by
  cases obs with
  | regular _ hReg =>
    exact (hV (cleared_live_matrix_unique (markedCapRawEval w) (marked_cap_raw_eval_injective hw) α
      hcl hReg)).elim
  | occupied _ _ _ _ _ _ hCorner _ => exact hCorner

end SpWindow

/-- The corner of the spanning zero board differs from the live pole of the mark. -/
theorem tts_zero_corner_ne_live {ω : MarkedInner} {A : Diagram} {s t : ℤ}
    (hω : ω.IsLegalNonempty) (hA : IsConnectedSkew A) (hHH : ω.case = .a) (hp : 2 ≤ ω.period)
    (hph : ω.IsPhases s t) (hTT : TwoTailSectorSp ω s t) (α : markedCapLowerField ω.width)
    (hα : noTailTopEval ω.width (X - C α) = noTailPanelMonic (cellProfile ω.W).2) :
    -(noTailPanelMonic (cellProfile (spZ ω s t hTT.2.2)).2)⁻¹ ≠
      -(noTailTopEval ω.width (X - C α))⁻¹ := by
  have hW := hω.nonemptyMark.2.1
  obtain ⟨hZ, -, hZr, -⟩ := spZ_spec ω s t hTT.2.2
  have hsW : s ∈ SkewRibbonPeriod.betaX ω.W := by
    have hc := (ordinary_source_hh_live_contacts hω hA hHH hp hph).1
    rw [SkewRibbonPeriod.mem_betaX_iff_Xw hW]
    exact ⟨hph.1, by change s ≤ (ω.width : ℤ); exact hph.2.1, hc⟩
  have hne := spanning_zero_monic_ne hW hZ hZr hsW
  rw [hα]
  intro h
  exact hne (inv_injective (neg_injective h))

/-- The pole value of a root is nonzero for positive width. -/
theorem tts_live_corner_ne_zero {w : ℕ} (hw : 0 < w) (α : markedCapLowerField w) :
    -(noTailTopEval w (X - C α))⁻¹ ≠ 0 := by
  have he : Function.Injective (noTailTopEval w) :=
    positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hw)
  exact neg_ne_zero.mpr (inv_ne_zero ((map_ne_zero_iff _ he).mpr (Polynomial.X_sub_C_ne_zero α)))

end SkewRestorationBash
