/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/CornerCompanion.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Operators.CornerBridge
import SkewRestorationClock.Statements.Probes
import CornerGluing.TransportFactors
import CornerGluing.SchurAssociates

/-!
# Companions of the large components

Formalizes `shields-2026-skew-restoration-clock.tex`, «Smaller comparisons with both charts
given» (`sec:probes`, `lem:probes`): "use corner transport on both charts.  The prime of span
`lp+w` has an actual companion of that span on the other side."

For two legal marked inners of one period and connected outers with equal composed functions, the
function of `ω ∘ D₁` for a component `D₁` of the interior of the first outer, of span at least two,
is the function of `η ∘ C₁` for a component `C₁` of the interior of the second outer.
-/

namespace SkewRestorationClock.Operators

open SkewGluing

theorem toCornerMarked_compose (ω : SkewGluing.MarkedInner) (D : SkewGluing.Diagram) :
    (toCornerMarked ω).compose D = ω.compose D := by
  rcases ω with ⟨E, W, v, k⟩
  cases k <;> rfl

theorem cornerSchur_compose {ξ : SkewGluing.MarkedInner} (hξ : ξ.IsLegal)
    {X : SkewGluing.Diagram} (hX : SkewGluing.IsConnectedSkew X)
    (h : CornerGluing.IsSkew ((toCornerMarked ξ).compose X)) :
    CornerGluing.cellSchur ((toCornerMarked ξ).compose X) h =
      SkewGluing.cellSchur (ξ.compose X) := by
  have hc : SkewGluing.IsConnectedSkew (ξ.compose X) :=
    SkewGluing.MarkedInner.IsLegal.isConnectedSkew_compose hξ hX
  rw [← cellSchur_bridge hc]
  exact CornerGluing.cellSchur_congr (toCornerMarked_compose ξ X) _ _

theorem corner_companion {ω η : SkewGluing.MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    (hper : η.period = ω.period) {D C : SkewGluing.Diagram} (hD : SkewGluing.IsConnectedSkew D)
    (hC : SkewGluing.IsConnectedSkew C) (hDc : 2 ≤ D.card) (hCc : 2 ≤ C.card)
    (he : SkewGluing.cellSchur (ω.compose D) = SkewGluing.cellSchur (η.compose C))
    {D₁ : SkewGluing.Diagram}
    (hD₁ : D₁ ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior D))
    (hs : 2 ≤ SkewGluing.span D₁) :
    ∃ C₁ ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C),
      SkewGluing.cellSchur (ω.compose D₁) = SkewGluing.cellSchur (η.compose C₁) := by
  have hω' := (isLegal_toCorner ω).mpr hω
  have hη' := (isLegal_toCorner η).mpr hη
  have hD' : CornerGluing.IsConnectedSkew D := hD
  have hC' : CornerGluing.IsConnectedSkew C := hC
  have hF := hω'.connected_compose hD'
  have hG := hη'.connected_compose hC'
  have hD₁c : CornerGluing.IsConnectedSkew D₁ :=
    CornerGluing.isConnectedSkew_component hD'.1.interior hD₁
  have hF₁ := hω'.connected_compose hD₁c
  have hFG : CornerGluing.cellSchur ((toCornerMarked ω).compose D) hF.1 =
      CornerGluing.cellSchur ((toCornerMarked η).compose C) hG.1 := by
    rw [cornerSchur_compose hω hD, cornerSchur_compose hη hC]
    exact he
  have hint := CornerGluing.interiorSchur_eq_of_cellSchur_eq hF hG hFG
  have hf : Irreducible (CornerGluing.cellSchur ((toCornerMarked ω).compose D₁) hF₁.1) :=
    hω'.irreducible_child hD' hD₁
  have hd : CornerGluing.cellSchur ((toCornerMarked ω).compose D₁) hF₁.1 ∣
      CornerGluing.cellSchur (CornerGluing.diagramInterior ((toCornerMarked ω).compose D))
        hF.1.interior := by
    rw [corner_transport hω hD hDc]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_attach _ ⟨D₁, hD₁⟩)) _
  rw [hint] at hd
  have hspan : (toCornerMarked η).period ≤ (SkewCornerDescent.Matrix.polynomialSpan
      (CornerGluing.cellSchur ((toCornerMarked ω).compose D₁) hF₁.1) : ℤ) := by
    rw [CornerGluing.polynomialSpan_cellSchur hF₁, span_compose_bridge hω hD₁c]
    have h1 : (toCornerMarked η).period = (toCornerMarked ω).period := hper
    have h2 : 0 < (toCornerMarked ω).period := (hω : ω.IsLegal).period_pos
    have h3 : (2 : ℤ) ≤ (CornerGluing.span D₁ : ℤ) := by exact_mod_cast hs
    have h4 : (0 : ℤ) ≤ ((toCornerMarked ω).width : ℤ) := Int.natCast_nonneg _
    rw [h1]
    nlinarith
  obtain ⟨⟨C₁, hC₁⟩, hA⟩ := hη'.highSpan_factor_is_child hC' hCc hf hspan hd
  refine ⟨C₁, hC₁, ?_⟩
  have hC₁c : CornerGluing.IsConnectedSkew C₁ :=
    CornerGluing.isConnectedSkew_component hC'.1.interior hC₁
  have hG₁ := hη'.connected_compose hC₁c
  have heq := CornerGluing.cellSchur_eq_of_associated hF₁.1 hG₁.1 hA
  rwa [cornerSchur_compose hω hD₁c, cornerSchur_compose hη hC₁c] at heq

end SkewRestorationClock.Operators
