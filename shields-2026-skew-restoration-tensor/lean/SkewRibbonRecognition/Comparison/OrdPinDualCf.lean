-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/OrdPinDualCf.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/OrdPinDualCf.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/OrdPinDualCf.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplCoframeConv
import SkewRibbonRecognition.Cofaces.TransposeProfile
import SkewRibbonRecognition.Boundary.SelfRotation

/-!
# The left coframe as the right coframe of the rotation

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:transpose`: the left coframe
`cf_x = cfK hk P x` of a profile is the full right coframe of its rotation at the reflected
position, `cf_x = gfullK hk P.rotate (N - x)` with `N = ξ₀`; over the letters of `Λ` this is the
coefficient `N - x` of the right coframe polynomial of the rotation.

* `cfK_eq_gfullK_rotate_dual`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison Endpoints

section Cf

variable {K : Type*} [Field K] (hk : ℤ → K) {n : ℕ}

/-- **The left coframe is the right coframe of the rotation.** -/
theorem cfK_eq_gfullK_rotate_dual (P : Profile n) (x : ℤ) :
    cfK hk P x = gfullK hk P.rotate (P.xi 0 - x) := by
  classical
  by_cases h0 : x = P.xi 0
  · rw [h0, cfK_xi_zero, sub_self, gfullK_zero]
  · by_cases hx : ∃ j : Fin n, P.xi j.succ = x
    · obtain ⟨j, rfl⟩ := hx
      rw [cfK_xi_succ]
      have hz : P.rotate.zeta (Fin.castSucc j.rev) = P.xi 0 - P.xi j.succ := by
        rw [Profile.zeta_rotate]
        congr 2
        simp [Fin.rev_castSucc]
      rw [← hz, gfullK_castSucc]
    · have h1 : cfK hk P x = 0 := by
        unfold cfK
        rw [if_neg h0, dif_neg hx]
      rw [h1]
      refine (gfullK_eq_zero hk _ _ fun i hi => ?_).symm
      rw [Profile.zeta_rotate] at hi
      have hxi : P.xi i.rev = x := by omega
      rcases Fin.eq_zero_or_eq_succ i.rev with hz | ⟨j, hj⟩
      · rw [hz] at hxi; exact h0 hxi.symm
      · rw [hj] at hxi; exact hx ⟨j, hxi⟩

end Cf

/-- **The profile of the antitranspose of the rotation is the rotation of the profile of the
antitranspose.** -/
theorem cellProfile_antitranspose_rotate {J : Diagram} (hJ : IsConnectedSkew J) :
    cellProfile (antitranspose (SkewGluing.rotate J)) =
      ⟨(cellProfile (antitranspose J)).1, (cellProfile (antitranspose J)).2.rotate⟩ := by
  rw [← rotate_antitranspose]
  exact cellProfile_rotate (isConnectedSkew_antitranspose hJ)

/-- **The left coframe of the antitranspose is the numerator of the rotation.**  Over the letters
of `Λ`, at a row `x ≤ N = span J` of the antitranspose,
`cf†_x = (-1)^{N-x} ι(P^{rot}_{N-x})`, with `P^{rot}` the numerator of the rotation of `J`. -/
theorem cfK_antitranspose_eq {J : Diagram} (hJ : IsConnectedSkew J) (x : ℤ)
    (hx : x ≤ (SkewGluing.span J : ℤ)) :
    cfK hΛK (cellProfile (antitranspose J)).2 x =
      (-1) ^ ((SkewGluing.span J : ℤ) - x).toNat *
        lambdaInvol ((numeratorOfProfile fracLetters
          (cellProfile (SkewGluing.rotate J)).2).coeff ((SkewGluing.span J : ℤ) - x).toNat) := by
  classical
  have hJ' : IsConnectedSkew (SkewGluing.rotate J) := isConnectedSkew_rotate hJ
  have hD' := isConnectedSkew_antitranspose hJ
  have hN : (cellProfile (antitranspose J)).2.xi 0 = (SkewGluing.span J : ℤ) := by
    rw [← span_eq_xi_zero hD', span_antitranspose]
  rw [cfK_eq_gfullK_rotate_dual, hN]
  have ha : (((SkewGluing.span J : ℤ) - x).toNat : ℤ) = (SkewGluing.span J : ℤ) - x :=
    Int.toNat_of_nonneg (by omega)
  rw [← ha, ← coeff_coframeOf_eq_gfullK]
  have hrot := cellProfile_antitranspose_rotate hJ
  have key := (transpose_coeff hJ').1 ((SkewGluing.span J : ℤ) - x).toNat
  rw [hrot] at key
  exact key

end SkewRibbonRecognition
