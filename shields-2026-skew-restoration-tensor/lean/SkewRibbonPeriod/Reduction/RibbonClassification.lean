-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/RibbonClassification.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/RibbonClassification.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/RibbonClassification.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.RibbonComposite
import SkewRibbonPeriod.Reduction.FreshDescent.Transfer

/-!
# Period agreement for a ribbon parent

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Strict descent and actual realization"
(`sec:descent`: "for ribbon parents, the classification of ribbon Schur equality by
composition-factor reversal, together with source-minimal domination, gives the corresponding full
prescribed fiber") and its use in `prop:coprime-exit`.

The sentence cited from the paper: "For ribbon parents, the classification of ribbon Schur equality
by composition-factor reversal \cite{Billera2006DecomposableCompositions}, together with
source-minimal domination, gives the corresponding full prescribed fiber without a current-area
induction call."

`RibbonClassification` is the cited input in exactly the form consumed: for a connected ribbon `F`
and a source-minimal chart `ψ` of `F`, every connected diagram with the Schur function of `F` lies
in the fiber of `ψ` (Billera--Thomas--van Willigenburg).  The domination half is proved here: `ribbonPeriodAgreement`
derives
`RibbonPeriodAgreement` from it by source-minimal domination and the component-key theorem.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- The cited classification of ribbon Schur equality, as the full prescribed fiber. -/
def RibbonClassification : Prop :=
  ∀ F : Diagram, IsConnectedSkew F → interior F = ∅ → ∀ ψ : Chart, ψ.IsSourceMinimal F →
    ∀ H : Diagram, connectedClass (cellSchur F) H →
      H ∈ fiberClass cellSchur ψ.ω (cellSchur ψ.D)

theorem ribbonPeriodAgreement (hRC : RibbonClassification) : RibbonPeriodAgreement := by
  intro F H hF hcl χ χ' hχ hχ'
  have hFc : IsConnectedSkew F := by
    obtain ⟨t, rfl⟩ := hχ.2.1
    exact isConnectedSkew_translate _ (hχ.1.2.2.2.isConnectedSkew_compose hχ.1.1)
  have hroot : HasProperChart F := ⟨χ, hχ.1, hχ.2.1⟩
  have hroot' : HasProperChart H := ⟨χ', hχ'.1, hχ'.2.1⟩
  have hfib := hRC F hFc hF χ hχ H hcl
  have hFcl : connectedClass (cellSchur F) F := ⟨hFc, rfl⟩
  have hreach := ((source_minimal_domination (cellSchur F) ⟨F, hFcl⟩ χ hχ).2 ⟨H, hcl⟩).1.mpr hfib
  have hkey := (component_key.2 (cellSchur F) ⟨F, hFcl⟩ ⟨H, hcl⟩ hroot hroot').2 hreach
  obtain ⟨χa, χb, ha, hb, hk⟩ := hkey
  have k1 := component_key.1 F hFc χa χ ha hχ
  have k2 := component_key.1 H hcl.1 χb χ' hb hχ'
  have : χ.key = χ'.key := by rw [← k1, hk, k2]
  exact key_period_eq this

end SkewRibbonPeriod
