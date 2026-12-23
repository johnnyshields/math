-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionPivotCoeff.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionPivotCoeff.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionPivotCoeff.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionPivotCoeffDeriv
import SkewRibbonRecognition.Completion.SourceReductionBridgeERecords

/-!
# The row-`k` coefficient at an ordinary finer

Formalizes `a_k = ε_k B^{k-1} C^k 𝒲` of `shields-2026-skew-ribbon-recognition.tex` (proof of
`rt:principal-star`, "Moving pivots and their weighted budget"): at an ordinary case-(a) finer with
period `r`, width `v` and phases `s, t`, the derivative of the row-`k` probe `G_k` along the pivot
letter `h_{rk+v}` is
```
∂_{h_{rk+v}} G_k = (-1)^{k n₀} B^{k-1} C^k (B ∂_{h_v} A - A ∂_{h_v} B),
```
with `n₀ = #B₊ + #B₋` (`pivot_row_coeff`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Finset

section pivotCoeff

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty)

include hl hc hph hW

/-- The extreme labels of an ordinary finer: `v` is a marked row or the selected port, and `0` is a
marked column or the selected port. -/
theorem pivot_ord_ends :
    ((μ.width : ℤ) ∈ cutBp μ ∨ s = μ.width) ∧ ((0 : ℤ) ∈ cutCp μ t ∨ t = 0) := by
  have hE := hl.1.1
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phases hl hc hph hW
  obtain ⟨hX1, hY1, -, -⟩ := ordinary_slots hl hc hph hW
  obtain ⟨-, -, hXv, -⟩ := ordinary_ends hl hc hph hW
  refine ⟨?_, ?_⟩
  · by_cases hsv'' : s = μ.width
    · exact Or.inr hsv''
    · exact Or.inl (Finset.mem_filter.2
        ⟨(mem_betaX_iff_Xw hE _).2 ⟨by omega, by omega, hXv (by omega)⟩, le_rfl⟩)
  · by_cases ht' : t = 0
    · exact Or.inr ht'
    · exact Or.inl (Finset.mem_filter.2 ⟨(mem_betaY_iff_Yw hE _).2 ⟨le_rfl, by omega,
        by simp [Yw_zero]⟩, by omega, fun h => ht' h.symm⟩)

/-- **`a_k`**: the derivative of `G_k` along `h_{rk+v}` at an ordinary finer. -/
theorem pivot_row_coeff (k : ℕ) (hk : 1 ≤ k) (n : ℕ+) (hn : (n : ℤ) = μ.period * k + μ.width) :
    dh n (insG hh μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t k) =
      (-1) ^ (k * ((cutBp μ).card + (cutBm μ).card)) * jtDet hh (cutBp μ) (cutCp μ t) ^ (k - 1) *
        jtDet hh (cutBm μ) (cutCm μ) ^ k *
        (jtDet hh (cutBp μ) (cutCp μ t) *
            dh (ordWidth hl hc hph hW) (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t))) -
          jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t)) *
            dh (ordWidth hl hc hph hW) (jtDet hh (cutBp μ) (cutCp μ t))) := by
  obtain ⟨h0s, hsv', hsB, h0t, htv', htC⟩ := eHyps hl hc hph hW
  obtain ⟨hv1, h01⟩ := pivot_ord_ends hl hc hph hW
  exact rowk_coeff (ordinaryNativeData hl hc hph hW) h0s hsv' hsB h0t htv' htC k hk n
    (ordWidth hl hc hph hW) hn rfl hv1 h01 (eHB hl hc hph hW) (eHC hl hc hph hW)

end pivotCoeff

end SkewRibbonRecognition
