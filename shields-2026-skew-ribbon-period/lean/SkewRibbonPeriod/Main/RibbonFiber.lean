/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Reduction.Classification.RibbonClassificationProof

/-!
# The connected Schur class of a ribbon is its prescribed fiber

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Strict descent and actual realization"
(`sec:descent`, `lem:ribbon-fiber`).

`ribbon_fiber`: for a connected ribbon `F` (empty interior) with a source-minimal chart `ψ`, the
connected Schur class of `F` equals the fiber `𝓕(ω, s_D)` of the chart's marked inner and inner
function, read up to translation: `{H | connectedClass (cellSchur F) H} =
fiberClass cellSchur ψ.ω (cellSchur ψ.D)`.

The inclusion of the class in the fiber is `ribbonClassification`: composition-factor reversal
generates the ribbon Schur class, each reversal is an edge of the rotation-augmented common-factor
graph, and source-minimal domination puts the component of `F` in the fiber.  The reverse inclusion
is the forward composition and reversal identity (Olson--Harris), with the gauge carried on the
outer function.

**Differs from the paper's route.**  The paper cites the classification of ribbon Schur equality
and closes by splitting off a common final factor and `prop:local-gluing`(4); here the same
statement is obtained through the common-factor graph and `thm:source-minimal-domination`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- **`lem:ribbon-fiber`.**  For a connected ribbon `F` with a source-minimal chart `ψ`
(`F = D ∘_ω E` up to translation), `Cl(F) = 𝓕(ω, s_D)`. -/
theorem ribbon_fiber {F : Diagram} (hF : IsConnectedSkew F) (hI : interior F = ∅) {ψ : Chart}
    (hψ : ψ.IsSourceMinimal F) :
    {H : Diagram | connectedClass (cellSchur F) H} =
      fiberClass cellSchur ψ.ω (cellSchur ψ.D) := by
  ext H
  exact ⟨fun h => ribbonClassification F hF hI ψ hψ H h,
    fun h => hψ.fiberClass_subset_connectedClass olsonHarrisComposition h⟩

/-- `lem:ribbon-fiber` for a ribbon given by a source-minimal chart alone: connectedness is that of
the composite. -/
theorem ribbon_fiber_of_chart {F : Diagram} (hI : interior F = ∅) {ψ : Chart}
    (hψ : ψ.IsSourceMinimal F) :
    {H : Diagram | connectedClass (cellSchur F) H} =
      fiberClass cellSchur ψ.ω (cellSchur ψ.D) := by
  have hFc : IsConnectedSkew F := by
    obtain ⟨t, rfl⟩ := hψ.2.1
    exact isConnectedSkew_translate _ (hψ.1.2.2.2.isConnectedSkew_compose hψ.1.1)
  exact ribbon_fiber hFc hI hψ

end SkewRibbonPeriod
