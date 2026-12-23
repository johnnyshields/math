-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/CaseBSources.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/CaseBSources.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/CaseBSources.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.CaseBSlots

/-!
# The rows and columns of a case-(b) source

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:source-chart`, for a finer of case `(b)`.
Source: `ordinary_rows_iff` and `ordinary_cols_iff` of `Cofaces/OrdinaryBlocks.lean`, transported
through `AT(μ ∘ V) = μ^{AT} ∘ V` (`antitranspose_compose`) and the word complement
(`betaX_antitranspose_iff`, `betaY_antitranspose_iff`).

* `caseB_anti_source`: `AT(μ ∘ V) = μ^{AT} ∘ V`.
* `caseB_rows_iff`: the rows of the source `μ ∘ V` are `N` and the interior positions that are not
  columns of the case-(a) source `μ^{AT} ∘ V`.
* `caseB_cols_iff`: the columns of `μ ∘ V` are `0` and the positions below `N` that are not rows of
  the case-(a) source `μ^{AT} ∘ V`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing

section SourceB

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .b) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty) {V : Diagram} (hV : IsConnectedSkew V)
include hl hc hph hW hV

theorem caseB_anti_source : antitranspose (μ.compose V) = μ.anti.compose V := by
  refine MarkedInner.antitranspose_compose ?_ hV.2.1
  rw [hc]; simp [AttachCase.IsMixed]

theorem caseB_rows_iff (k : ℤ) :
    k ∈ betaX (μ.compose V) ↔
      k = (span (μ.compose V) : ℤ) ∨
        (1 ≤ k ∧ k < (span (μ.compose V) : ℤ) ∧ k ∉ betaY (μ.anti.compose V)) := by
  have hF := hl.isConnectedSkew_compose hV
  have hsp := span_pos hF
  have hanti := caseB_anti_source hl hc hph hW hV
  by_cases hk : k = (span (μ.compose V) : ℤ)
  · refine ⟨fun _ => Or.inl hk, fun _ => ?_⟩
    rw [hk]
    exact span_mem_betaX hF
  · constructor
    · intro hx
      have h := (Comparison.mem_betaX_iff_Xw hF k).1 hx
      have hlt : k < (span (μ.compose V) : ℤ) := lt_of_le_of_ne h.2.1 hk
      refine Or.inr ⟨h.1, hlt, ?_⟩
      rw [← hanti, betaY_antitranspose_iff hF h.1 hlt]
      exact not_not.2 hx
    · rintro (h | ⟨h1, h2, h3⟩)
      · exact absurd h hk
      · rw [← hanti, betaY_antitranspose_iff hF h1 h2] at h3
        exact not_not.1 h3

theorem caseB_cols_iff (k : ℤ) :
    k ∈ betaY (μ.compose V) ↔
      k = 0 ∨ (1 ≤ k ∧ k < (span (μ.compose V) : ℤ) ∧ k ∉ betaX (μ.anti.compose V)) := by
  have hF := hl.isConnectedSkew_compose hV
  have hsp := span_pos hF
  have hanti := caseB_anti_source hl hc hph hW hV
  by_cases hk : k = 0
  · refine ⟨fun _ => Or.inl hk, fun _ => ?_⟩
    rw [hk]
    exact zero_mem_betaY _
  · constructor
    · intro hx
      have h := (Comparison.mem_betaY_iff_Yw hF k).1 hx
      have h1 : 1 ≤ k := by omega
      refine Or.inr ⟨h1, h.2.1, ?_⟩
      rw [← hanti, betaX_antitranspose_iff hF h1 h.2.1]
      exact not_not.2 hx
    · rintro (h | ⟨h1, h2, h3⟩)
      · exact absurd h hk
      · rw [← hanti, betaX_antitranspose_iff hF h1 h2] at h3
        exact not_not.1 h3

end SourceB

end SkewRibbonRecognition.Comparison
