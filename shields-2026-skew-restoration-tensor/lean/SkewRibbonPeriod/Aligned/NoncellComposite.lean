-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/NoncellComposite.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/NoncellComposite.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/NoncellComposite.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.AlignedClosing
import SkewRibbonPeriod.Aligned.DistinctClosing

/-!
# The noncell branch reduces to a fine composite of `E`

Supports `prop:noncell-realization` in `shields-2026-skew-ribbon-period.tex` (`app:aligned`).

`NoncellComposite` states that, in the noncell branch, the inner `E` of the source has the function
of a fine composite `J ∘_η U` of a connected `J`.  This is the consequence the paper draws from
`prop:noncell-realization` through `realization_closing`; conversely it gives the canonical
realization of `P`: `Φ_η(P) = L s_E = L s_{J ∘ U}` and `Φ_η(s_J) = 𝓝_η(J) s_{J ∘ U}`, so
`𝓝_η(J) Φ_η(P) = L Φ_η(s_J)`, and injectivity in the fresh pivots with primitivity makes
`P = ± s_J` (`noncell_realization_of_composite`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor MvPolynomial

/-- **The noncell fine composite** (statement): in the noncell branch, `s_E = s_{J ∘_η U}` for a
connected `J`. -/
def NoncellComposite : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ χ' : Chart) (k b u : ℕ) (P L : Lambda) (R : ℕ+),
    AlignedSetting n F H χ' → FullImageHyp F H χ χ' k b u → (R : ℕ) = k + b →
    FullImageData χ χ' u P L R → ¬ DistinctPhases χ'.ω → NoncellInterior χ' →
    ∃ J : Diagram, IsConnectedSkew J ∧ cellSchur χ.ω.E = cellSchur (χ'.ω.compose J)

/-- **`prop:noncell-realization`**, from the fine composite. -/
theorem noncell_realization_of_composite (h : NoncellComposite) : NoncellRealization := by
  intro n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc
  obtain ⟨J, hJ, hEJ⟩ := h n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc
  obtain ⟨-, hχ', -, -, -, -, -, -, -, -, -, -, -⟩ := hyp
  obtain ⟨hPprim, -, -, -, -, hL0, -, hLlow, hΦP⟩ := hdata
  have hηl : χ'.ω.IsLegal := hχ'.2.2.2
  refine canonical_of_core_image hηl false hJ hPprim (fullNormalizer_ne_zero hηl J) hL0
    (fullNormalizer_mem_supported hηl J) hLlow ?_
  simp only [carriedInvolution, Bool.false_eq_true, if_false, AlgHom.id_apply]
  rw [hΦP, compositionMap_cellSchur hηl hJ, hEJ]
  ring

end SkewRibbonPeriod
