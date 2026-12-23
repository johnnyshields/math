-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplNumeratorResp.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplNumeratorResp.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplNumeratorResp.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplLambdaOneChart
import SkewRibbonRecognition.Comparison.SplWholeRespOne

/-!
# The first whole response at a numerator input

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:endpoint-splice`: at an outside
numerator input `p` of the ordinary chart with contacts `(v, 0)`, the first whole response is
\(-\mathrm{cf}_{p-\delta}\) over the chart letters (`wholeResp_one_numerator`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Endpoints

variable {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty)
  (hph : L.μ.IsPhases (L.μ.width : ℤ) 0)
include hc hW hph

/-- **The first whole response at a numerator input.** -/
theorem wholeResp_one_numerator {k : ℕ} (B₀ C₀ : Fin k → ℤ) (hBi : Function.Injective B₀)
    (hCi : Function.Injective C₀)
    (hB : ∀ x, x ∈ Finset.univ.image B₀ ↔ x ∈ betaX L.μ.E ∧ 0 < x ∧ x < L.μ.period)
    (hC : ∀ y, y ∈ Finset.univ.image C₀ ↔
      y ∈ betaY L.μ.E ∧ 0 ≤ y ∧ y < L.μ.period ∧ y ≠ 0)
    (p : OutsideP L.μ.E L.μ.width) :
    wholeResp L L.μ.width 0 L.δ B₀ C₀ 1 (.inl p)
      = -cfK (landingBaseAlphabet L (L.μ.width : ℤ).toNat (0 : ℤ).toNat)
        (cellProfile L.μ.E).2 (((p.val.toNat : ℕ) : ℤ) - L.δ) := by
  have h := chart_lambda_order_one hc hW hph B₀ C₀ hBi hCi hB hC (((p.val.toNat : ℕ) : ℤ) - L.δ)
  rw [← h]
  simp only [wholeResp, kindF, inKind, inPos, Sum.elim_inl, if_true, ordinaryFP, coeffZ,
    Nat.cast_one, show ¬ ((1 : ℤ) < 0) from by norm_num, if_false]
  rfl

end SkewRibbonRecognition
