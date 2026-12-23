-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActivationProofs5DualCore.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActivationProofs5DualCore.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActivationProofs5DualCore.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ActivationProofs5DualInvol

/-!
# The coframes of the antitranspose in the raw normalization

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:structured-dual` (`app:endpoints`).

The raw right vector of the antitransposed profile is `ρ 𝓘(N_R)`, `N_R` the part below the span of
`H R`, and the same for the left vector, with one constant `ρ = κ† / ι(κ)` (`RR_transport`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewRibbonRecognition.Endpoints Matrix

/-- The part of a series below `N`. -/
noncomputable def lowPart (N : ℕ) (f : PowerSeries FL) : PowerSeries FL :=
  PowerSeries.mk fun m => if m < N then PowerSeries.coeff m f else 0

/-- The part of a series from `N` on. -/
noncomputable def tailPart (N : ℕ) (f : PowerSeries FL) : PowerSeries FL :=
  PowerSeries.mk fun m => if m < N then 0 else PowerSeries.coeff m f

theorem lowPart_add_tailPart (N : ℕ) (f : PowerSeries FL) : lowPart N f + tailPart N f = f := by
  ext m
  simp only [lowPart, tailPart, map_add, PowerSeries.coeff_mk]
  split_ifs <;> simp

section Kappa

variable {n : ℕ} (P : Profile n)

/-- The constant `κ = adj(A)_{last,0}`, in the fraction field. -/
noncomputable def kap : FL := phi (rawR P (Fin.last n))

theorem properDet_unit : IsUnit (properMatrixOf fracLetters (betaDiagramOf P)).det :=
  properDet_frac_isUnit (betaDiagramOf_connected P)

theorem kap_ne : kap P ≠ 0 := by
  intro h
  have hT := properDet_unit P
  have hz : ∀ l, rawR P l = 0 := by
    intro l
    refine (IsFractionRing.injective Lambda FL) ?_
    rw [map_zero]
    refine Fin.lastCases ?_ (fun j => ?_) l
    · exact h
    · rw [rawR_castSucc P hT j]; simp [kap] at h; simp [h]
  have h0 := sum_jt_rawR P 0
  simp only [hz, mul_zero, Finset.sum_const_zero, if_true] at h0
  exact schur_ne_zero P h0.symm

theorem kap_rotate : kap P.rotate = kap P := by
  unfold kap
  rw [rawR_rotate]
  simp [← rawC_zero]

theorem numerator_coe_eq (N : ℕ) (hN : N = (P.xi 0).toNat) :
    ((numeratorOfProfile fracLetters P : Polynomial FL) : PowerSeries FL) =
      PowerSeries.C (kap P)⁻¹ * lowPart N ((RR P : PowerSeries FL) * Hs) := by
  have hT := properDet_unit P
  have hG := C_mul_rightCoframe P hT
  have hspan : SkewCoframeRigidity.Coframe.span (betaDiagramOf P) = N := by
    have := span_betaDiagramOf P
    omega
  ext m
  rw [PowerSeries.coeff_C_mul, Polynomial.coeff_coe]
  unfold numeratorOfProfile numeratorOf
  rw [hspan, PowerSeries.coeff_trunc]
  simp only [lowPart, PowerSeries.coeff_mk]
  split_ifs with hm
  · rw [← hG]
    have : ((Polynomial.C (phi (rawR P (Fin.last n))) * rightCoframe fracLetters P : Polynomial FL) :
        PowerSeries FL) * Hs = PowerSeries.C (kap P) * (seriesOf fracLetters *
          (rightCoframe fracLetters P : PowerSeries FL)) := by
      rw [Polynomial.coe_mul, Polynomial.coe_C]
      simp only [Hs, kap]
      ring
    rw [this, PowerSeries.coeff_C_mul, ← mul_assoc, inv_mul_cancel₀ (kap_ne P), one_mul]
    rfl
  · simp

/-- **The raw right vector of a transported profile.** -/
theorem RR_transport {n' : ℕ} (P' : Profile n')
    (hRR : (rightCoframe fracLetters P' : PowerSeries FL) =
      invol lambdaInvol (numeratorOfProfile fracLetters P : PowerSeries FL)) :
    (RR P' : PowerSeries FL) = PowerSeries.C (kap P' * (lambdaInvol (kap P))⁻¹) *
      invol lambdaInvol (lowPart (P.xi 0).toNat ((RR P : PowerSeries FL) * Hs)) := by
  have hG' := C_mul_rightCoframe P' (properDet_unit P')
  rw [← hG', Polynomial.coe_mul, Polynomial.coe_C, hRR,
    numerator_coe_eq P _ rfl, map_mul, invol_C, map_inv₀, ← mul_assoc, ← map_mul]
  rfl

end Kappa

end SkewRibbonRecognition
