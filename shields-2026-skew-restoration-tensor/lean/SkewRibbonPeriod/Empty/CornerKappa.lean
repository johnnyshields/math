-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/CornerKappa.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/CornerKappa.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/CornerKappa.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Empty.ExitCases
import SkewRibbonPeriod.Aligned.CornerBridge

/-!
# `κ` of an empty composition over a ribbon

Supports `prop:empty-exit` in `shields-2026-skew-ribbon-period.tex` (`app:empty`), through
`eq:exact-corner-transport`.

`κ(D) = ∂_{h_{N_D}} Q_D` is the complete proper corner `s_{D^-}`.  For the empty mark on `X` and a
ribbon `T` of `m` cells the interior of `T` is empty, so corner transport gives
`κ(T ∘ X) = κ(X)^m`.  Schur-equal parents have equal corners, hence `κ(X)^m = κ(Y)^m` when
`T ∘ X` and `T' ∘ Y` are Schur-equal with `|T| = |T'| = m`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing MvPolynomial

/-- `κ(D) = ∂_{h_d} Q_D` is the corner function `s_{D^-}`. -/
theorem kappa_eq_interior {X : Diagram} (hX : IsConnectedSkew X) (d : ℕ+)
    (hd : (d : ℕ) = span X) :
    pderiv d (QN X) = CornerGluing.cellSchur (CornerGluing.diagramInterior X) (CornerGluing.IsSkew.interior hX.1) := by
  obtain ⟨v, hv⟩ := hX.exists_translate_cells
  obtain ⟨hn, -, -⟩ := cellProfile_spec hX
  set P := (cellProfile X).2
  have hp := CornerGluing.pderiv_cellSchur_eq_interiorSchur hX (toCornerProfile P) v hv
  have htop : (toCornerProfile P).topVar = d := by
    apply PNat.coe_injective
    apply Nat.cast_injective (R := ℤ)
    rw [CornerGluing.Profile.topVar_coe]
    have hsp : (span X : ℤ) = P.xi 0 := by
      have h1 := congrArg span hv
      rw [span_translate] at h1
      rw [h1]; exact Profile.span_cells _
    rw [hd, hsp]; rfl
  rw [htop, ← cellSchur_eq_corner hX] at hp
  have hQ : QN X = (-1 : Lambda) ^ (cellProfile X).1 * cellSchur X := by
    unfold QN; congr 2; omega
  have hc : ((-1 : Lambda) ^ (cellProfile X).1) = C ((-1 : ℚ) ^ (cellProfile X).1) := by simp
  rw [hQ, hc, derivation_C_mul' (pderiv d), hp, ← mul_assoc, ← hc, ← mul_pow]
  simp

theorem diagramInterior_ribbon {T : Diagram} (hT : GaugeExample.IsRibbon T) :
    CornerGluing.diagramInterior T = ∅ := by
  unfold CornerGluing.diagramInterior
  rw [Finset.filter_eq_empty_iff]
  intro x hx hx'
  have hc : content (x + eCell) = content x := by simp [content, eCell]
  have := IsRibbon.content_injOn hT hx' hx hc
  simp [CornerGluing.eCell] at this

/-- **Corner of an empty composition over a ribbon**: `κ(T ∘ X) = κ(X)^{|T|}`. -/
theorem interior_compose_empty_ribbon {X T : Diagram} (hX : IsConnectedSkew X)
    (hT : GaugeExample.IsRibbon T) (hm : 2 ≤ T.card)
    (hF : IsConnectedSkew ((emptyMarkH X).compose T)) :
    CornerGluing.cellSchur (CornerGluing.diagramInterior ((emptyMarkH X).compose T))
        (CornerGluing.IsSkew.interior hF.1) =
      CornerGluing.cellSchur (CornerGluing.diagramInterior X)
        (CornerGluing.IsSkew.interior hX.1) ^ T.card := by
  have hleg := toCornerMark_isLegal (emptyMarkH_isLegal hX)
  have h := CornerGluing.MarkedInner.IsLegal.corner_transport hleg hT.1 hm
  have hW : ¬ (toCornerMark (emptyMarkH X)).W.Nonempty := by
    simp [toCornerMark, emptyMarkH]
  have hcp : CornerGluing.MarkedInner.childProduct (toCornerMark (emptyMarkH X)) hleg T hT.1.1 = 1 := by
    unfold CornerGluing.MarkedInner.childProduct
    apply Finset.prod_eq_one
    intro C _
    exfalso
    have h1 := CornerGluing.component_subset C.2
    have h2 := SkewGluing.component_nonempty C.2
    obtain ⟨z, hz⟩ := h2
    have h3 := h1 hz
    rw [diagramInterior_ribbon hT] at h3
    simp at h3
  have hts : CornerGluing.MarkedInner.transportScalar (toCornerMark (emptyMarkH X)) hleg T =
      CornerGluing.cellSchur (CornerGluing.diagramInterior X)
        (CornerGluing.IsSkew.interior hX.1) ^ T.card := by
    unfold CornerGluing.MarkedInner.transportScalar CornerGluing.MarkedInner.normalTheta
      CornerGluing.MarkedInner.normalA CornerGluing.MarkedInner.normalB
      CornerGluing.MarkedInner.normalC
    simp only [dif_neg hW, one_mul, one_pow]
    rw [diagramInterior_ribbon hT]
    have hspan : span T = T.card := by
      unfold span contents
      exact (Finset.card_image_of_injOn
        (fun a ha b hb h => IsRibbon.content_injOn hT ha hb h))
    have hs : CornerGluing.span T = T.card := by rw [← hspan]; rfl
    have hs0 : CornerGluing.span (∅ : Diagram) = 0 := by
      simp [CornerGluing.span, CornerGluing.contents]
    rw [hs, hs0, Nat.sub_zero]
    rfl
  have key : ∀ (A B : Diagram) (hA : CornerGluing.IsSkew A) (hB : CornerGluing.IsSkew B),
      A = B → CornerGluing.cellSchur A hA = CornerGluing.cellSchur B hB := by
    intro A B hA hB e; subst e; rfl
  rw [hcp, hts, mul_one] at h
  rw [← h]
  exact key _ _ _ _ (by rw [toCornerMark_compose])

/-- **`prop:empty-exit`, case `μ ≥ 2`, with the power identity derived.**  Schur-equal
`T ∘ X` and `T' ∘ Y` over ribbons of `μ ≥ 2` cells and equal-span inners force `s_X = s_Y`. -/
theorem exit_mu_ge_two_derived {X Y T T' : Diagram} (hX : IsConnectedSkew X)
    (hY : IsConnectedSkew Y) (hT : GaugeExample.IsRibbon T) (hT' : GaugeExample.IsRibbon T')
    (hm : 2 ≤ T.card) (hcard : T'.card = T.card) (hspan : span Y = span X) (d : ℕ+)
    (hd : (d : ℕ) = span X)
    (hF : cellSchur ((emptyMarkH X).compose T) = cellSchur ((emptyMarkH Y).compose T')) :
    cellSchur X = cellSchur Y := by
  have hFc : IsConnectedSkew ((emptyMarkH X).compose T) :=
    (emptyMarkH_isLegal hX).isConnectedSkew_compose hT.1
  have hHc : IsConnectedSkew ((emptyMarkH Y).compose T') :=
    (emptyMarkH_isLegal hY).isConnectedSkew_compose hT'.1
  have hdY : (d : ℕ) = span Y := by rw [hd, hspan]
  refine exit_mu_ge_two hX hY hT hT' hm hcard hspan d hd hF ?_
  rw [kappa_eq_interior hX d hd, kappa_eq_interior hY d hdY]
  have h1 := interior_compose_empty_ribbon hX hT hm hFc
  have h2 := interior_compose_empty_ribbon hY hT' (hcard ▸ hm) hHc
  have h3 := interiorSchur_eq_of_cellSchur_eq hFc hHc hF
  rw [h1, h2, hcard] at h3
  exact h3

end SkewRibbonPeriod
