/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Compensation.Comp2NativePairTensor

/-!
# `lem:native-pair`: the two occurrences have the same product

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`, proof): "By \eqref{eq:border} each occurrence \(C\) in reading \(\sigma\)
contributes the column \(U_C/U_{H^\sigma}\) times the reversed row of \(U_{C^*}/U_{H^{-\sigma}}\)
[...].  The products of the two series agree, being the same intrinsic product divided by the common
exterior product."

The occurrence in reading `σ` has series `X₁ / E` and `Y₁ / F` (`E = U_{H^σ}`,
`F = U_{H^{-σ}}`); the occurrence in the other reading has `X₂ / F` and `Y₂ / E`.
`occurrence_products_agree`: if the intrinsic products `X₁ Y₁`, `X₂ Y₂` agree modulo `z^{w+1}`, so
do the two products.
`residue_factors_two_of_intrinsic` is `residue_factors_two` with that hypothesis: the sum of the two
tensors equal to `2 e e_w^t` and the intrinsic products equal give all four series `≡ 1`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries

section

variable {R : Type*} [CommRing R]

/-- **The same intrinsic product divided by the common exterior product.** -/
theorem occurrence_products_agree (w : ℕ) {X₁ Y₁ X₂ Y₂ E F : PowerSeries R}
    (hE : IsUnit E) (hF : IsUnit F)
    (hint : PowerSeries.trunc (w + 1) (X₁ * Y₁) = PowerSeries.trunc (w + 1) (X₂ * Y₂)) :
    PowerSeries.trunc (w + 1)
        ((X₁ * (↑hE.unit⁻¹ : PowerSeries R)) * (Y₁ * (↑hF.unit⁻¹ : PowerSeries R))) =
      PowerSeries.trunc (w + 1)
        ((X₂ * (↑hF.unit⁻¹ : PowerSeries R)) * (Y₂ * (↑hE.unit⁻¹ : PowerSeries R))) := by
  have e1 : (X₁ * (↑hE.unit⁻¹ : PowerSeries R)) * (Y₁ * (↑hF.unit⁻¹ : PowerSeries R)) =
      (X₁ * Y₁) * ((↑hE.unit⁻¹ : PowerSeries R) * (↑hF.unit⁻¹ : PowerSeries R)) := by ring
  have e2 : (X₂ * (↑hF.unit⁻¹ : PowerSeries R)) * (Y₂ * (↑hE.unit⁻¹ : PowerSeries R)) =
      (X₂ * Y₂) * ((↑hE.unit⁻¹ : PowerSeries R) * (↑hF.unit⁻¹ : PowerSeries R)) := by ring
  rw [e1, e2, ← PowerSeries.trunc_trunc_mul, hint, PowerSeries.trunc_trunc_mul]

end

section

variable {R : Type*} [CommRing R] [IsDomain R]

/-- **Two occurrences with equal intrinsic products give all four series `≡ 1`.**  The series of the
occurrences are `a₁ = X₁/E`, `b₁ = Y₁/F`, `a₂ = X₂/F`, `b₂ = Y₂/E`. -/
theorem residue_factors_two_of_intrinsic (w : ℕ) {X₁ Y₁ X₂ Y₂ E F : PowerSeries R}
    (hE : IsUnit E) (hF : IsUnit F)
    (hint : PowerSeries.trunc (w + 1) (X₁ * Y₁) = PowerSeries.trunc (w + 1) (X₂ * Y₂))
    (ha₁ : constantCoeff (X₁ * (↑hE.unit⁻¹ : PowerSeries R)) = 1)
    (hb₁ : constantCoeff (Y₁ * (↑hF.unit⁻¹ : PowerSeries R)) = 1)
    (ha₂ : constantCoeff (X₂ * (↑hF.unit⁻¹ : PowerSeries R)) = 1)
    (hb₂ : constantCoeff (Y₂ * (↑hE.unit⁻¹ : PowerSeries R)) = 1) (h₂ : (2 : R) ≠ 0)
    (h : coframeTensor w (X₁ * (↑hE.unit⁻¹ : PowerSeries R)) (Y₁ * (↑hF.unit⁻¹ : PowerSeries R)) +
      coframeTensor w (X₂ * (↑hF.unit⁻¹ : PowerSeries R)) (Y₂ * (↑hE.unit⁻¹ : PowerSeries R)) =
      2 • coframeTensor w 1 1) :
    (PowerSeries.trunc (w + 1) (X₁ * (↑hE.unit⁻¹ : PowerSeries R)) = PowerSeries.trunc (w + 1) 1 ∧
        PowerSeries.trunc (w + 1) (Y₁ * (↑hF.unit⁻¹ : PowerSeries R)) =
          PowerSeries.trunc (w + 1) 1) ∧
      (PowerSeries.trunc (w + 1) (X₂ * (↑hF.unit⁻¹ : PowerSeries R)) =
          PowerSeries.trunc (w + 1) 1 ∧
        PowerSeries.trunc (w + 1) (Y₂ * (↑hE.unit⁻¹ : PowerSeries R)) =
          PowerSeries.trunc (w + 1) 1) :=
  residue_factors_two w ha₁ ha₂ hb₁ hb₂ h₂ h (occurrence_products_agree w hE hF hint)

end

end SkewRestorationClock.Compensation
