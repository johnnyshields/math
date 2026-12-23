-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/Classification/RibbonClassificationProof.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/Classification/RibbonClassificationProof.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/Classification/RibbonClassificationProof.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.RibbonClassification
import SkewRibbonPeriod.Reduction.Classification.FactorReach
import SkewRibbonPeriod.Reduction.Classification.RibbonOfClass
import SkewRibbonPeriod.Reduction.Classification.RibbonComposition

/-!
# The classification of ribbon Schur equality gives the source-minimal fiber

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Strict descent and actual realization"
(`sec:descent`: "For ribbon parents, the classification of ribbon Schur equality by
composition-factor reversal, together with source-minimal domination, gives the corresponding
full prescribed fiber without a current-area induction call.").

`ribbonClassification`: for a ribbon `F` and a source-minimal chart `ψ` of `F`, every connected
diagram with the Schur function of `F` lies in the fiber of `ψ`.  A connected diagram with the
Schur function of a ribbon is a ribbon of a composition of the same weight with the same ribbon
function; two such compositions are related by finite factor reversals
(`SkewClassInflation.ribbonClass_eq_factorReversal`); factor reversals are paths in the
rotation-augmented common-factor graph (`inner_reach_of_reversal`); and source-minimal
domination identifies the augmented component of `F` with the fiber of `ψ`.

**Differs from the paper's route.**  The paper cites the classification of ribbon Schur equality
by composition-factor reversal as input; here it is the proved
`SkewClassInflation.ribbonClass_eq_factorReversal`, and the reversals are realized as edges of
the common-factor graph by the empty mark on the ribbon of the inner factor.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewClassInflation

theorem reach_of_factorReversal {M : ℕ} {α β : Composition M} (hM : 0 < M)
    (h : RibbonFactorReversal α β) : Reach (ribbonCells α hM) (ribbonCells β hM) := by
  have h1 := Nat.mul_pos Nat.one_pos hM
  have := inner_reach_of_reversal h hM oneComposition Nat.one_pos
  have u₁ := reach_of_cuts α (compositionProduct oneComposition α) hM h1 (Nat.one_mul _).symm
    (properCuts_product_one_left α).symm
  have u₂ := reach_of_cuts (compositionProduct oneComposition β) β h1 hM (Nat.one_mul _)
    (properCuts_product_one_left β)
  exact (u₁.trans this).trans u₂

theorem ribbonClassification : RibbonClassification := by
  intro F hF hI ψ hψ H hH
  obtain ⟨M, α, hM, t, hFe, hFs⟩ := ribbon_eq_outerRibbon hF hI
  have hHI := interior_eq_empty_of_connectedClass hF hI hH
  obtain ⟨N, β, hN, t', hHe, hHs⟩ := ribbon_eq_outerRibbon hH.1 hHI
  have hcard := SkewGluing.card_eq_of_cellSchur_eq hF hH.1.1 hH.2
  have hFc : F.card = M := by
    rw [hFe, card_translate]
    exact card_ribbonCells α hM
  have hHc : H.card = N := by
    rw [hHe, card_translate]
    exact card_ribbonCells β hN
  have hMN : N = M := by omega
  subst hMN
  have hword : ribbonWord β.blocks = ribbonWord α.blocks := by
    rw [← hFs, ← hHs]
    exact hH.2
  have hrev : RibbonFactorReversal α β := by
    have := ribbonClass_eq_factorReversal α hN
    have hb : β ∈ ribbonClass α := hword
    rw [this] at hb
    exact hb
  obtain ⟨P, hP⟩ := reach_of_factorReversal hN hrev
  have hcα : connectedClass (cellSchur F) (ribbonCells α hN) :=
    ⟨profileCells_connected _, by rw [cellSchur_ribbonCells, ← hFs]⟩
  have hcβ : connectedClass (cellSchur F) (ribbonCells β hN) :=
    ⟨profileCells_connected _, by rw [cellSchur_ribbonCells, hword, ← hFs]⟩
  have hPe : P = cellSchur F := hP.left.2.symm.trans hcα.2
  subst hPe
  have hF' : connectedClass (cellSchur F) F := ⟨hF, rfl⟩
  have reach : AugReach (cellSchur F) F H :=
    hP.congr t t' hFe hHe
  have key := (source_minimal_domination (cellSchur F) ⟨F, hF'⟩ ψ hψ).2 ⟨H, hH⟩
  obtain ⟨hX', hY', r⟩ := reach
  exact key.2.mp r

end SkewRibbonPeriod
