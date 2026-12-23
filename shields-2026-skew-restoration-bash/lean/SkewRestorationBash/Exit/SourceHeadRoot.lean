/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryNoTailsNativeProperFrame

/-!
# The source head's Schur root is the root of the panel monic (`lem:ordinary-live-cap`)

The head of a connected panel `Q` with `Q.xi 0 = w` is the full panel matrix in the affine top raw.
Its monic Schur scalar `X - C (liveSchurRoot …)` is the intrinsic monic
`s_W / ∂_{h_w} s_W` of the panel: a root `α` of the monic in the lower field is the head's
`liveSchurRoot`.
-/

open scoped Matrix

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

variable {w : ℕ}

-- TODO-COPIED from `OrdinaryNoTailsNativeProperFrame.lean` (private there).
theorem panel_head_extrema {r : ℕ} (P : Profile r) (hP : P.xi 0 = (w : ℤ)) :
    noTailPanelRows P hP (Sum.inr ()) = Fin.last w ∧ noTailPanelCols P hP (Sum.inr ()) = 0 := by
  constructor
  · change noTailFullRows P hP ((finSuccEquiv r).symm none) = _
    rw [finSuccEquiv_symm_none]
    apply Fin.ext
    change (P.xi 0).toNat = w
    rw [hP, Int.toNat_natCast]
  · change noTailFullCols P hP (finSuccEquivLast.symm none) = _
    rw [finSuccEquivLast_symm_none]
    apply Fin.ext
    change (P.zeta (Fin.last r)).toNat = 0
    rw [P.zeta_last]
    rfl

/-- **The head's Schur root is the root of the panel monic.**  Every input of the affine head
(extreme flags, proper inverse) and the identification of its root with the lower-field root `α` of
`noTailPanelMonic`. -/
theorem source_head_inputs {r : ℕ} (Q : Profile r) (hQ : Q.xi 0 = (w : ℤ)) (hw : 0 < w)
    (α : markedCapLowerField w)
    (hα : noTailTopEval w (X - C α) = noTailPanelMonic Q) :
    noTailPanelRows Q hQ (Sum.inr ()) = Fin.last w ∧
    noTailPanelCols Q hQ (Sum.inr ()) = 0 ∧
    (Shields.toeplitzLower (livePhysicalLowerLetters w) (w + 1)).submatrix
      (noTailPanelRows Q hQ ∘ Sum.inl) (noTailPanelCols Q hQ ∘ Sum.inl) *
        (noTailProperLower Q hQ)⁻¹ = 1 ∧
    liveSchurRoot (livePhysicalLowerLetters w) (noTailPanelRows Q hQ) (noTailPanelCols Q hQ)
      (noTailProperLower Q hQ)⁻¹ = α := by
  obtain ⟨hr, hc⟩ := panel_head_extrema Q hQ
  have hb : (Shields.toeplitzLower (livePhysicalLowerLetters w) (w + 1)).submatrix
      (noTailPanelRows Q hQ ∘ Sum.inl) (noTailPanelCols Q hQ ∘ Sum.inl) *
        (noTailProperLower Q hQ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (no_tail_proper_lower_unit Q hQ hw)
  refine ⟨hr, hc, hb, ?_⟩
  have he : Function.Injective (noTailTopEval w) :=
    positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hw)
  obtain ⟨-, hx⟩ := ordinary_no_tail_intrinsic_anchor Q hQ hw
  have h1 : X - C (liveSchurRoot (livePhysicalLowerLetters w) (noTailPanelRows Q hQ)
      (noTailPanelCols Q hQ) (noTailProperLower Q hQ)⁻¹) = X - C α :=
    he (hx.trans hα.symm)
  have h2 := congrArg (fun p : (markedCapLowerField w)[X] => p.coeff 0) h1
  simpa using h2

end SkewRestorationBash
