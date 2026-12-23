/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymBetaRealize

/-!
# The live shape of the half-turn is the half-turn of the live shape

The count-two live-cap theorems conclude `cellProfile (betaRealize U₁) = cellProfile (betaRealize
U₀.rotation)`.  The coframe of the half-turn of `betaRealize U₀` is then the coframe of
`betaRealize U₁`.
-/

namespace SkewRestorationBash

open SkewAreaInduction SkewGluing
open SkewCofactorIndependence (BetaDiagram)

theorem cellPhysicalCoframe_rotate_eq {m₀ m₁ : ℕ} (U₀ : BetaDiagram (m₀ + 1))
    (U₁ : BetaDiagram (m₁ + 1)) (hU₀ : U₀.Connected) (hU₁ : U₁.Connected)
    (hprof : cellProfile (betaRealize U₁ hU₁) = cellProfile (betaRealize U₀.rotation hU₀.rotation)) :
    cellPhysicalCoframe (rotate (betaRealize U₀ hU₀)) = cellPhysicalCoframe (betaRealize U₁ hU₁) := by
  have h1 := betaRealize_rotate_coframe U₀ hU₀
  have h2 := betaRealize_coframe U₀.rotation hU₀.rotation
  have h3 : cellPhysicalCoframe (betaRealize U₁ hU₁) =
      cellPhysicalCoframe (betaRealize U₀.rotation hU₀.rotation) := by
    unfold cellPhysicalCoframe
    rw [hprof]
  rw [h3, h2, h1]

end SkewRestorationBash
