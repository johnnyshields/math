/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/HorizonChi.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.HorizonTurn
import SkewRestorationClock.Operators.ChiValue
import SkewRestorationClock.Domino.RotateStrip

/-!
# The common monic of the four strips of a lift context

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`): "In particular our two parents have common span `N`, area `n`, and
monic `χ`", with `[z^m] V_B = χ_B`.

`chi_equal_of_ctx`: the coefficients `[z^{2p+w}] (𝓗 U_i)` of the four strips of a lift context
agree: the source, its turn (same Schur function, same span), the mate and its turn.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

theorem chi_unitU {n : ℕ} (P : Profile n) (h0 : 0 < Prof.span P) :
    coeff (Prof.span P) (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries) =
      algebraMap Lambda LambdaField P.schur /
        algebraMap Lambda LambdaField
          (MvPolynomial.pderiv (⟨Prof.span P, h0⟩ : ℕ+) P.schur) :=
  chi_value P h0

theorem chi_unitU_eq {n n' : ℕ} (P : Profile n) (P' : Profile n') (hs : Prof.span P' = Prof.span P)
    (hS : P'.schur = P.schur) (h0 : 0 < Prof.span P) :
    coeff (Prof.span P') (jtSeries * unitU (Prof.span P') (Prof.properPaddedInverse P') jtSeries) =
      coeff (Prof.span P) (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries) := by
  have h0' : 0 < Prof.span P' := hs ▸ h0
  rw [chi_unitU P h0, chi_unitU P' h0', hS]
  have : (⟨Prof.span P', h0'⟩ : ℕ+) = ⟨Prof.span P, h0⟩ := Subtype.ext hs
  rw [this]

variable {p : ℕ}

theorem chi_equal_of_ctx {r w q h b x : ℕ} {PF PH : Profile (r + 1)} {χ χ' : Chart}
    {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : LiftContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄) :
    coeff (2 * p + w) (jtSeries * S₂.U) = coeff (2 * p + w) (jtSeries * S₁.U) ∧
    coeff (2 * p + w) (jtSeries * S₃.U) = coeff (2 * p + w) (jtSeries * S₁.U) ∧
    coeff (2 * p + w) (jtSeries * S₄.U) = coeff (2 * p + w) (jtSeries * S₁.U) := by
  obtain ⟨hm, h1, h2, h34⟩ := ctx.units
  have hspan : Prof.span PF = 2 * p + w := ctx.spanF
  have hp2 : 2 ≤ p := ctx.setting.hp
  have h0 : 0 < Prof.span PF := by omega
  have hS : PH.schur = PF.schur := ctx.base.hS.symm
  have hrotF : (PF.rotate).schur = PF.schur := (Profile.schur_rotate PF)
  have hrotH : (PH.rotate).schur = PF.schur := (Profile.schur_rotate PH).trans hS
  have idx : ∀ (a b : ℕ), a = b → ∀ F : LambdaField⟦X⟧, coeff a F = coeff b F :=
    fun a b hab F => by rw [hab]
  have v1 : coeff (2 * p + w) (jtSeries * S₁.U) =
      coeff (Prof.span PF)
        (jtSeries * unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) := by
    rw [h1]; exact idx _ _ hspan.symm _
  have v2 : coeff (2 * p + w) (jtSeries * unitU (Prof.span PF)
      (antiT (Prof.properPaddedInverse PF)) jtSeries) =
      coeff (Prof.span PF)
        (jtSeries * unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) := by
    rw [← unitU_rotate, idx _ _ hspan.symm]
    rw [← idx _ _ (span_rotate_eq PF)]
    exact chi_unitU_eq PF PF.rotate (span_rotate_eq PF) hrotF h0
  have v3 : coeff (2 * p + w) (jtSeries * unitU (Prof.span PF)
      (hm ▸ Prof.properPaddedInverse PH) jtSeries) =
      coeff (Prof.span PF)
        (jtSeries * unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) := by
    rw [unitU_cast hm, idx _ _ hspan.symm, ← idx _ _ hm]
    exact chi_unitU_eq PF PH hm hS h0
  have v4 : coeff (2 * p + w) (jtSeries * unitU (Prof.span PF)
      (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) =
      coeff (Prof.span PF)
        (jtSeries * unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) := by
    rw [unitU_antiT_cast hm, ← unitU_rotate, idx _ _ hspan.symm]
    have hsr : Prof.span PH.rotate = Prof.span PF := (span_rotate_eq PH).trans hm
    rw [← idx _ _ hsr]
    exact chi_unitU_eq PF PH.rotate hsr hrotH h0
  refine ⟨by rw [h2, v2, v1], ?_⟩
  rcases h34 with ⟨e3, e4⟩ | ⟨e3, e4⟩
  · rw [e3, e4, v3, v4, v1]; exact ⟨rfl, rfl⟩
  · rw [e3, e4, v3, v4, v1]; exact ⟨rfl, rfl⟩

/-- **The last-head geometry**: in every lift context the four strips have the head data
(`HeadData`): the selected columns of the finite proper inverse at the positions `2p + c`,
`c ≤ w`, have phase in the neutral list, the finite rows `2p + i`, `i < w`, of the neutral rows are
present, and the neutral lists have a cut after `w`. -/
def LastHeadGeometry : Prop :=
  ∀ (p r w q h b x : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
    LiftContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ →
      HeadData w S₁ ∧ HeadData w S₂ ∧ HeadData w S₃ ∧ HeadData w S₄

/-- **The last-head geometry of the strips of every lift context**: the canonical strips carry the
head data of the word-built construction (`CanonicalStrips`). -/
theorem lastHeadGeometry : LastHeadGeometry := by
  intro p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx
  obtain ⟨T₃, T₄, hcan, hor⟩ := ctx.strips
  obtain ⟨-, -, -, -, -, g1, g2, g3, g4⟩ := hcan
  have eF : Prof.span PF - 2 * p = w := by have := ctx.spanF; omega
  have eH : Prof.span PH - 2 * p = w := by have := ctx.spanH; omega
  rw [eF] at g1 g2
  rw [eH] at g3 g4
  refine ⟨g1, g2, ?_⟩
  rcases hor with ⟨e3, e4⟩ | ⟨e3, e4⟩
  · rw [e3, e4]; exact ⟨g3, g4⟩
  · rw [e3, e4]; exact ⟨g4, g3⟩

/-- **`HorizonPeriodSum` from `thm:pitch` and the last-head geometry.** -/
theorem horizonPeriodSum_of_geometry (hThm : ThmPitch) (hGeo : LastHeadGeometry) :
    HorizonPeriodSum :=
  horizonPeriodSum_of_data fun p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx hw =>
    ⟨(hGeo p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx).1,
      (hGeo p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx).2.1,
      (hGeo p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx).2.2.1,
      (hGeo p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx).2.2.2,
      (turnHead_of_ctx hThm ctx hw).1, (turnHead_of_ctx hThm ctx hw).2,
      (chi_equal_of_ctx ctx).1, (chi_equal_of_ctx ctx).2.1, (chi_equal_of_ctx ctx).2.2⟩

/-- **`HorizonPeriodSum` from `thm:pitch` alone.** -/
theorem horizonPeriodSum_of_pitch (hThm : ThmPitch) : HorizonPeriodSum :=
  horizonPeriodSum_of_geometry hThm lastHeadGeometry

end SkewRestorationClock.Domino
