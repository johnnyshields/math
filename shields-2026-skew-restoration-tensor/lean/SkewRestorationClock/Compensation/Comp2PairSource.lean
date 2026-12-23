/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairSource.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2PairColumns
import SkewRestorationClock.Compensation.Comp2SumProfiles
import SkewRestorationClock.Windows.BordersWinCommon

/-!
# `lem:native-pair`: the paired sum of `K` and the native residue of the mate head

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`, proof): "The paired sum of the two-sided matrices on the free pair agrees with
the corresponding native sum off \((0,w)\)", and `lem:paired`: "Ordinary equality gives common
\(G,W\) through the terminal degree, and common \(P^++P^-\), \(\\mathcal K^++\\mathcal K^-\)."

* `common_G_of_schur_eq`: a mate profile and a source profile of equal span and equal Schur function
  have the same \(G = U^+U^-\) through degree `span` (`Ribbon.common_G`, with `hχ` from
  `chi_eq_of_schur_eq`).
* `gauge_pair_matrix_eq`: the matrix \(M_{1/U_1}M_{1/U_2}\) depends on the product \(U_1U_2\)
  through degree `w` only.
* `K_sum_eq`: if the two-sided sums agree and the right factors agree, the sums of the matrices `-K`
  agree.
* `headResidueNative_of_sum`: the mate head `Q₁` has the native residue at every pole if the sum
  `Q₁ + Q₂` is the source sum `F₁ + F₂`, the other reading `Q₂` has no pole, and the source sum has
  only the native residue `-coframeTensor w 1 1` at its poles.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open Polynomial PowerSeries SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewAreaInduction SkewGluing

/-- **The common `G` of a mate and a source of equal Schur function.** -/
theorem common_G_of_schur_eq {n n' : ℕ} (PF : Profile n) (PH : Profile n')
    (hm : Prof.span PH = Prof.span PF) (hS : PF.schur = PH.schur) (hw0 : 0 < Prof.span PF) :
    ∀ j, j ≤ Prof.span PF →
      PowerSeries.coeff j (unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries *
        unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) =
      PowerSeries.coeff j (unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries *
        unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) :=
  Windows.gOf_profile_eq PH PF hm (chi_eq_of_schur_eq PF PH rfl hm hS hw0)

theorem mulMat_inv_eq {K : Type*} [Field K] {m : ℕ} {U : K⟦X⟧}
    (hU : PowerSeries.constantCoeff U ≠ 0) : mulMat m U⁻¹ = (mulMat m U)⁻¹ :=
  (Matrix.inv_eq_right_inv (mulMat_mul_inv hU)).symm

/-- **The matrix `M_{1/U₁} M_{1/U₂}` depends on `U₁U₂` through degree `w` only.** -/
theorem gauge_pair_matrix_eq {K : Type*} [Field K] {w : ℕ} {U₁ U₂ V₁ V₂ : K⟦X⟧}
    (h1 : PowerSeries.constantCoeff U₁ ≠ 0) (h2 : PowerSeries.constantCoeff U₂ ≠ 0)
    (g1 : PowerSeries.constantCoeff V₁ ≠ 0) (g2 : PowerSeries.constantCoeff V₂ ≠ 0)
    (h : ∀ n ≤ w, PowerSeries.coeff n (U₂ * U₁) = PowerSeries.coeff n (V₂ * V₁)) :
    mulMat w U₁⁻¹ * mulMat w U₂⁻¹ = mulMat w V₁⁻¹ * mulMat w V₂⁻¹ := by
  rw [mulMat_inv_eq h1, mulMat_inv_eq h2, mulMat_inv_eq g1, mulMat_inv_eq g2,
    ← Matrix.mul_inv_rev, ← Matrix.mul_inv_rev, ← mulMat_mul, ← mulMat_mul,
    mulMat_congr (f := U₂ * U₁) (g := V₂ * V₁) h]

/-- **Equal two-sided sums and equal right factors give equal sums of `-K`.** -/
theorem K_sum_eq {R : Type*} [Ring R] {w : ℕ}
    {T₁ T₂ S₁ S₂ M : Matrix (Fin (w + 1)) (Fin (w + 1)) R} (hT : T₁ + T₂ = S₁ + S₂) :
    -(T₁ * M) + -(T₂ * M) = -(S₁ * M) + -(S₂ * M) := by
  rw [← neg_add, ← neg_add, ← Matrix.add_mul, ← Matrix.add_mul, hT]

/-- **The native residue of the mate head from the paired sum.**  `Q₁`, `Q₂` are the matrices `-K`
of the two readings of the mate at the window, `F₁`, `F₂` those of the source. -/
theorem headResidueNative_of_sum (w : ℕ)
    {Q₁ Q₂ F₁ F₂ : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
    (hsum : Q₁ + Q₂ = F₁ + F₂)
    (hQ₂ : ∀ α : markedCapLowerField w,
      HasClearedLiveMatrix (markedCapRawEval w) α Q₂ 0)
    (hF : HeadResidueNative w (F₁ + F₂)) : HeadResidueNative w Q₁ := by
  intro α V hV hVne
  have h := cleared_live_matrix_add (markedCapRawEval w) α hV (hQ₂ α)
  rw [hsum, add_zero] at h
  exact hF α V h hVne

end SkewRestorationClock.Compensation
