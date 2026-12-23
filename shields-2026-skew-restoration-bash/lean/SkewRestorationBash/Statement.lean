/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.ChartReceipt
import SkewRestorationBash.InteriorTopology
import SkewGluing.MinimalFibers.Domination

/-!
# Specified-mate restoration and the area-induction interface

The statement in `rs:restoration` asks for an actual chart on the specified mate,
its two strict occupied-area bounds, and membership in the prescribed fiber. The
current-area key theorem makes this statement equivalent to rootedness transfer
at the original area under the standing smaller-area package. This module proves
that equivalence; it does not assume or assert the rootedness-transfer step.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- The conclusion of `rs:restoration` for a prescribed source minimum and every specified mate
at occupied area `n`. The mate has area `n` by homogeneity, so it is not a separate input. -/
def SpecifiedMateRestorationAt (n : ℕ) : Prop :=
  ∀ (F H : Diagram) (χ : Chart), χ.IsSourceMinimal F → IsConnectedSkew H →
    cellSchur F = cellSchur H → F.card = n →
      (∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧
        ψ.D.card < n ∧ ψ.ω.E.card < n) ∧
      H ∈ fiberClass cellSchur χ.ω (cellSchur χ.D)

/-- Rootedness transfer at the current area supplies precisely the chart and fiber conclusion
of `rs:restoration` once the smaller-area package is given. Conversely the chart projection of
that conclusion gives rootedness transfer. -/
theorem specified_mate_restoration_iff_restore_at_succ {n : ℕ} (hJ : JointPackage n) :
    SpecifiedMateRestorationAt (n + 1) ↔ RestoreAt (n + 1) := by
  constructor
  · intro h F H _ hH hs hn hroot
    obtain ⟨χ, hχ⟩ := exists_isSourceMinimal_of_rooted hroot
    obtain ⟨⟨ψ, hproper, hchart, _, _⟩, _⟩ := h F H χ hχ hH hs hn
    exact ⟨ψ, hproper, hchart⟩
  · intro h F H χ hχ hH hs hn
    have hF := isConnectedSkew_of_isSourceMinimal hχ
    obtain ⟨ψ, hproper, hchart⟩ := h F H hF hH hs hn ⟨χ, hχ.1, hχ.2.1⟩
    have hHn := (card_eq_of_cellSchur_eq hF hH hs).symm.trans hn
    refine ⟨⟨ψ, hproper, hchart, ?_, ?_⟩, prescribed_fiber_of_chart hJ hχ hs hn hH hproper hchart⟩
    · rw [← hHn]
      exact hproper.outer_card_lt_of_chartOf hchart
    · rw [← hHn]
      exact hproper.inner_card_lt_of_chartOf hchart

/-- The final equality in `rs:restoration` follows from the specified-mate conclusion and
forward composition: the prescribed fiber is the full connected Schur class. -/
theorem prescribed_fiber_eq_connected_class_of_restoration {n : ℕ}
    (restoration : SpecifiedMateRestorationAt n) {F : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hn : F.card = n) :
    fiberClass cellSchur χ.ω (cellSchur χ.D) = connectedClass (cellSchur F) := by
  ext H
  constructor
  · exact hχ.fiberClass_subset_connectedClass olsonHarrisComposition
  · intro hH
    exact (restoration F H χ hχ hH.1 hH.2.symm hn).2

/-- The chart-producing obligation for one actual source-interior case. The prescribed
fiber is not an input or a conclusion of any case exit. -/
def TopologyChartExitAt (n : ℕ) (k : InteriorTopology) : Prop :=
  ∀ (F H : Diagram) (χ : Chart), χ.IsSourceMinimal F → IsConnectedSkew H →
    cellSchur F = cellSchur H → F.card = n → hasInteriorTopology χ.D k →
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H

/-- The four actual source-interior exits suffice for `rs:restoration`. The inventory
exhausts the cases; it does not supply any of the charts. The chart-to-fiber step uses
the same specified mate and the strict smaller-area package. -/
theorem specified_mate_restoration_of_topology_exits {n : ℕ} (hJ : JointPackage n)
    (emptyExit : TopologyChartExitAt (n + 1) .empty)
    (cellExit : TopologyChartExitAt (n + 1) .cells)
    (singleExit : TopologyChartExitAt (n + 1) .singleNoncell)
    (multipleExit : TopologyChartExitAt (n + 1) .multipleNoncell) :
    SpecifiedMateRestorationAt (n + 1) := by
  apply (specified_mate_restoration_iff_restore_at_succ hJ).mpr
  intro F H _ hH hs hn hroot
  obtain ⟨χ, hχ⟩ := exists_isSourceMinimal_of_rooted hroot
  obtain ⟨k, hk, _⟩ := existsUnique_interior_topology hχ.1.1.1
  cases k with
  | empty => exact emptyExit F H χ hχ hH hs hn hk
  | cells => exact cellExit F H χ hχ hH hs hn hk
  | singleNoncell => exact singleExit F H χ hχ hH hs hn hk
  | multipleNoncell => exact multipleExit F H χ hχ hH hs hn hk

end SkewRestorationBash
