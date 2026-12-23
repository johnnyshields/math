/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymLiveWindow
import SkewRestorationBash.Exit.SingleFaithfulRecognition

/-!
# The live window head from its coframe data

An occupied window corner gives a connected head `V` with the window's closed words, the whole of
`U`, and the right coframe of `U` through degree `w`.  Recognition of coequal diagrams then
identifies `V` with `U` up to translation, which is `OrdinaryLiveWindowHead`.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- The matching-head data at an occupied window corner: a connected head with the window's
words, the same whole as `U`, and the coframe of `U` through degree `w`. -/
def OrdinaryWindowHeadData {n : ℕ} (D : NoTailRead n) (p w k : ℕ) (U : Diagram) : Prop :=
  oneTailBand D p w k 0 (Fin.last w) ≠ 0 →
    ∃ V : Diagram, IsConnectedSkew V ∧ span V = w ∧ cellSchur V = cellSchur U ∧
      SkewRibbonPeriod.TruncEq (w + 1) (cellPhysicalCoframe V) (cellPhysicalCoframe U) ∧
      ∀ c : ℕ, c ≤ w → Xw D.diagram ((k * p + c : ℕ) : ℤ) = Xw V c ∧
        Yw D.diagram ((k * p + c : ℕ) : ℤ) = Yw V c

/-- Recognition turns the matching-head data into the live window head. -/
theorem liveWindowHead_of_data {n : ℕ} (D : NoTailRead n) (p w k : ℕ) {U : Diagram}
    (hU : IsConnectedSkew U) (h : OrdinaryWindowHeadData D p w k U) :
    OrdinaryLiveWindowHead D p w k U := by
  intro hne
  obtain ⟨V, hV, hspan, hwhole, hT, hw⟩ := h hne
  obtain ⟨u, hu⟩ := head_recognition hV hU hwhole (v := w) hspan.le (fun t ht => hT t (by omega))
  exact ⟨V, u, hV, hu, hw⟩

end SkewRestorationBash
