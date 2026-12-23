-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosNonzero.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosNonzero.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosNonzero.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.PosDegree
import SkewRibbonRecognition.Completion.SourceReductionPivotFlags
import SkewRibbonRecognition.Endpoints.CofactorDuality

/-!
# The cofactors of the marked part of a positive finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The positive finer,
intermediate width" (`rt:self-low-values`): for the marked part `W` of an ordinary finer, with
`X_W = B₊ ∪ {s}`, `Y_W = C₊ ∪ {t}`, every cofactor `C_{sc}`, `c ∈ Y_W`, is nonzero and is not
divisible by the connected prime `A = s_W`; the same holds for the cap minor `C_{vt}` when
`v = span W ∈ X_W`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

section Pos

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty)

include hl hc hph hW

/-- `A = s_W` is prime. -/
theorem pos_A_prime : Prime (cellSchur μ.W) :=
  (irreducible_cellSchur (pivot_connected_W hl hc hph hW)).prime

/-- **The mark cofactors are nonzero and not divisible by `A`.** -/
theorem pos_cofactor_ne_zero {c : ℤ} (hcY : c ∈ betaY μ.W) :
    diagramAdj μ.W s c ≠ 0 ∧ ¬ cellSchur μ.W ∣ diagramAdj μ.W s c := by
  have hBX := pivot_betaX_W hl hc hph hW
  have hsX : s ∈ betaX μ.W := by rw [hBX]; exact Finset.mem_insert_self _ _
  have hne : diagramAdj μ.W s c ≠ 0 :=
    keyedAdj_ne_zero (cellProfile μ.W).2 (Endpoints.mem_betaX_iff.1 hsX)
      (Endpoints.mem_betaY_iff.1 hcY)
  exact ⟨hne, not_dvd_diagramAdj (pivot_connected_W hl hc hph hW) s c hne⟩

/-- `v = span W` is the top row of `X_W`. -/
theorem pos_v_mem_betaX : (μ.width : ℤ) ∈ betaX μ.W := by
  have hWc := pivot_connected_W hl hc hph hW
  have hsp : (span μ.W : ℤ) = μ.width := rfl
  rw [Endpoints.mem_betaX_iff]
  exact ⟨0, by rw [← Comparison.span_eq_xi_zero hWc, hsp]⟩

/-- **The cap minor `C_{vt}` is nonzero and not divisible by `A`.** -/
theorem pos_cap_ne_zero :
    diagramAdj μ.W μ.width t ≠ 0 ∧ ¬ cellSchur μ.W ∣ diagramAdj μ.W μ.width t := by
  have hBY := pivot_betaY_W hl hc hph hW
  have htY : t ∈ betaY μ.W := by rw [hBY]; exact Finset.mem_insert_self _ _
  have hne : diagramAdj μ.W μ.width t ≠ 0 :=
    keyedAdj_ne_zero (cellProfile μ.W).2
      (Endpoints.mem_betaX_iff.1 (pos_v_mem_betaX hl hc hph hW))
      (Endpoints.mem_betaY_iff.1 htY)
  exact ⟨hne, not_dvd_diagramAdj (pivot_connected_W hl hc hph hW) μ.width t hne⟩

end Pos

end SkewRibbonRecognition
