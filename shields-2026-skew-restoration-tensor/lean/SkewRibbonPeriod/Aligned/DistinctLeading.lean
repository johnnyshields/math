-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/DistinctLeading.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/DistinctLeading.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/DistinctLeading.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.CoreBridge
import SkewRibbonPeriod.Aligned.Statements
import SkewRibbonPeriod.Aligned.DerivativeStock

/-!
# Triangular independence of the core row map

Supports `lem:distinct-leading` in `shields-2026-skew-ribbon-period.tex` (`app:aligned`): the
composition `Φ_{η₀} ∘ ι_γ` is injective, so the right side of `eq:distinct-leading` is nonzero for
every nonzero input.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing MvPolynomial

theorem carriedInvolution_injective (γ : Bool) : Function.Injective (carriedInvolution γ) := by
  unfold carriedInvolution
  split_ifs
  · intro a b h
    have := schurInvolution_involutive a
    have h2 := schurInvolution_involutive b
    calc a = schurInvolution (schurInvolution a) := this.symm
      _ = schurInvolution (schurInvolution b) := by rw [show schurInvolution a = schurInvolution b from h]
      _ = b := h2
  · exact fun a b h => h

/-- **Triangular independence** of `Φ_{η₀} ∘ ι_γ`. -/
theorem coreMap_injective {η₀ : MarkedInner} (hη₀ : η₀.IsLegal) (γ : Bool) :
    Function.Injective fun f => SkewMarkedFactor.compositionMap η₀ (carriedInvolution γ f) :=
  (compositionMap_injective hη₀).comp (carriedInvolution_injective γ)

end SkewRibbonPeriod
