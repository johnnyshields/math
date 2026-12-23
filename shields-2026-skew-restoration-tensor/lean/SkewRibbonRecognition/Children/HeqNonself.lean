-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/HeqNonself.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/HeqNonself.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/HeqNonself.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.HeqVanishing
import SkewRibbonRecognition.Cofaces.FlagsDetermine

/-!
# The nonself branch at a half-turn pair

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:first-response` (nonself branch): at a
half-turn coarse pair the beta diagram of the profile of `V` differs from that of its rotation,
since equal diagrams would make `V'` a translate of `V`.

* `betaDiagram_ne_rotate`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

theorem betaDiagram_ne_rotate {L : LandingData} (hHT : HalfTurnPair L) :
    betaDiagramOf (cellProfile L.V).2 ≠ betaDiagramOf (cellProfile L.V).2.rotate := by
  intro h
  have hrow : (cellProfile L.V).2.xi = (cellProfile L.V).2.rotate.xi := congrArg (·.row) h
  have hcol : (cellProfile L.V).2.zeta = (cellProfile L.V).2.rotate.zeta := congrArg (·.col) h
  have hp := cellProfile_of_halfTurn hHT
  have hq : cellProfile L.V' = cellProfile L.V := by
    rw [hp]
    have := profile_eq_of_images (cellProfile L.V).2 (cellProfile L.V).2.rotate
      (by rw [← hrow]) (by rw [← hcol])
    exact this.symm
  obtain ⟨v, hv⟩ := exists_translate_of_cellProfile_eq L.connV L.connV' hq.symm
  exact L.ne v hv

end SkewRibbonRecognition
