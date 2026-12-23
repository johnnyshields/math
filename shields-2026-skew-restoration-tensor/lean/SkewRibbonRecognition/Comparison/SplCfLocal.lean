-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplCfLocal.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplCfLocal.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplCfLocal.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplCofaceTransfer
import SkewRibbonRecognition.Comparison.SplOrderOneBridge

/-!
# The left coframe at every row over a common denominator

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:endpoint-splice`: for letters `f ∘ hR`
and `φ ∘ hR` of a common ring `R`, the left coframe of a profile at any integer `x` is
\(-(f D)^{-1} f(\nu_x)\) and \(-(\varphi D)^{-1}\varphi(\nu_x)\) for one element \(\nu_x \in R\),
with \(D\) the determinant of the rotated proper corner (`cfK_local`).  An identity among
left-coframe values over the chart letters therefore clears to an identity in `R` and pushes to
the point.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Matrix

variable {R K K' : Type*} [CommRing R] [Field K] [Field K']

/-- **The left coframe at every integer over a common denominator.** -/
theorem cfK_local (f : R →+* K) (φ : R →+* K') (hR : ℤ → R) {n : ℕ} (P : Profile n)
    (hDf : f (jtR hR (properRows P.rotate) (properCols P.rotate)).det ≠ 0)
    (hDφ : φ (jtR hR (properRows P.rotate) (properCols P.rotate)).det ≠ 0) (x : ℤ) :
    ∃ ν : R,
      cfK (fun m => f (hR m)) P x
        = -((f (jtR hR (properRows P.rotate) (properCols P.rotate)).det)⁻¹ * f ν) ∧
      cfK (fun m => φ (hR m)) P x
        = -((φ (jtR hR (properRows P.rotate) (properCols P.rotate)).det)⁻¹ * φ ν) := by
  classical
  set D := (jtR hR (properRows P.rotate) (properCols P.rotate)).det with hD
  by_cases hx : x = P.xi 0
  · refine ⟨-D, ?_, ?_⟩
    · rw [hx, cfK_xi_zero, map_neg, mul_neg, neg_neg, inv_mul_cancel₀ hDf]
    · rw [hx, cfK_xi_zero, map_neg, mul_neg, neg_neg, inv_mul_cancel₀ hDφ]
  · by_cases hex : ∃ j : Fin n, P.xi j.succ = x
    · refine ⟨(adjugate (jtR hR (properRows P.rotate) (properCols P.rotate)) *ᵥ
        fun i => hR (properRows P.rotate i)) (Fin.rev hex.choose), ?_, ?_⟩
      · unfold cfK
        rw [if_neg hx, dif_pos hex]
        exact cofaceGK_eq_adj f hR P.rotate _
      · unfold cfK
        rw [if_neg hx, dif_pos hex]
        exact cofaceGK_eq_adj φ hR P.rotate _
    · refine ⟨0, ?_, ?_⟩
      · unfold cfK; rw [if_neg hx, dif_neg hex]; simp
      · unfold cfK; rw [if_neg hx, dif_neg hex]; simp

end SkewRibbonRecognition
