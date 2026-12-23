/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultiplePackedExit
import SkewRestorationBash.Exit.CellsCarriedMark
import SkewRestorationBash.ChartReceipt

/-!
# The cell child is literally the common inner

With at least one cell component `Y` of the mate whose Schur function is that of the source's inner,
the mark carried to `Y` has `Y` as its inner, so `Y` is a chart through the mark: the composition
of the mark with one cell.  This is the cell-prime case of `a22frame:common-windows`.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner
open SkewRibbonPeriod (interior)

/-- A carried mark with inner a cell child of the mate, and that child is a chart through it. -/
theorem cell_child_carried_mark {n : ℕ} (hJ : JointPackage n) {F H Y : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hn : F.card = n + 1) (hH : IsConnectedSkew H)
    (hY : Y ∈ edgeComponents (interior H)) (hYs : cellSchur Y = cellSchur χ.ω.E) :
    ∃ ω : MarkedInner, ω.IsLegal ∧ ω.E = Y ∧ ω.period = χ.ω.period ∧ ω.width = χ.ω.width ∧
      ChildThrough ω Y ∧ CellsCarried χ ω := by
  obtain ⟨ω, hωl, hE, hper, hwid, a, b, hcar⟩ := cells_exit_mark_carried hJ hχ hn hH hY hYs
  refine ⟨ω, hωl, hE, hper, hwid, ?_, ⟨a, b, hcar⟩⟩
  have hc := MarkedInner.compose_singleton' ω (0, 0)
  refine ⟨{(0, 0)}, -(ω.origin {(0, 0)} (0, 0)), isConnectedSkew_singleton (0, 0), ?_⟩
  rw [hc, SkewGluing.translate_translate, neg_add_cancel, SkewGluing.translate_zero, hE]

/-- **Step 1 of `a22frame:common-windows`.**  A connected Schur mate `Y` of a rooted child source
`Fi` of area at most `n` has an actual proper chart, and lies in the fiber of the child's
source-minimal chart: the strict-area prescribed lower-fiber chart of the paper, from the joint
package. -/
theorem child_chart_of_jointPackage {n k : ℕ} (hJ : JointPackage n) {Fi Y : Diagram} {χc : Chart}
    (hχc : χc.IsSourceMinimal Fi) (hY : IsConnectedSkew Y) (hs : cellSchur Fi = cellSchur Y)
    (hFk : Fi.card = k + 1) (hm : k + 1 ≤ n) :
    (∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf Y) ∧
      Y ∈ fiberClass cellSchur χc.ω (cellSchur χc.D) := by
  have hFi := isConnectedSkew_of_isSourceMinimal hχc
  have hrestore := ((terminalRigidity_iff_restore_and_exists (fun a => a ≤ n)).mp hJ.1).1
  have hroot : HasProperChart Fi := ⟨χc, hχc.1, hχc.2.1⟩
  obtain ⟨ψ, hψ, hψc⟩ := hrestore Fi Y hFi hY hs (by omega) hroot
  refine ⟨⟨ψ, hψ, hψc⟩, ?_⟩
  have hJ' : JointPackage k := hJ.mono (by omega)
  exact prescribed_fiber_of_chart hJ' hχc hs hFk hY hψ hψc

/-- **Step 1, with the child's source-minimality.**  A noncell component `C` of the outer's interior
gives the child source `ω ∘ C`, whose chart `(C, ω)` is source-minimal because the source minimum
is outer-independent for a nonline inner (`Chart.IsSourceMinimal.outer_independent`).  Every
connected Schur mate `Y` of the child, of area at most `n`, then has an actual proper chart and
lies in the prescribed lower fiber of the original mark. -/
theorem noncell_child_chart {n k : ℕ} (hJ : JointPackage n) {F : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hnl : ¬ LineInner χ.ω) {C Y : Diagram} (hC : IsConnectedSkew C)
    (hC2 : 2 ≤ C.card) (hY : IsConnectedSkew Y) (hs : cellSchur (χ.ω.compose C) = cellSchur Y)
    (hFk : (χ.ω.compose C).card = k + 1) (hkn : k + 1 ≤ n) :
    (∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf Y) ∧
      Y ∈ fiberClass cellSchur χ.ω (cellSchur C) := by
  have hpar : χ.IsSourceMinimal χ.parent := by
    obtain ⟨t0, ht0⟩ := hχ.2.1
    rw [ht0] at hχ
    exact (Chart.isSourceMinimal_translate_iff χ χ.parent t0).mp hχ
  have hmin := Chart.IsSourceMinimal.outer_independent hpar hnl hC hC2
  exact child_chart_of_jointPackage hJ (χc := ⟨C, χ.ω⟩) hmin hY hs hFk hkn

end SkewRestorationBash
