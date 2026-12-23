-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepMixedLam.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepMixedLam.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepMixedLam.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ToepMixedPointK
import SkewRibbonRecognition.Cofaces.FinePointExists

/-!
# The mixed amplified point over the fraction field of `Λ`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:two-copy-equation`: the instance of
`lambda_point_amp_mixedK` at the letters `hΛ` of `Frac Λ`, where the interlaced Jacobi-Trudi
determinants are nonzero by `det_jtF_ne_zero`.

* `hΛ_neg`, `hΛ_detK`, `lambda_point_amp_mixedΛ`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison

theorem hΛ_neg : ∀ m < 0, hΛ m = 0 := fun m hm => by simp [hΛ, hh_of_neg hm]

theorem hΛ_detK {k : ℕ} {ξ ζ : Fin k → ℤ} (hξ : StrictAnti ξ) (hζ : StrictAnti ζ)
    (hle : ∀ i, ζ i ≤ ξ i) : (jtK hΛ ξ ζ).det ≠ 0 := by
  rw [jtK_hΛ_eq_jtF]; exact det_jtF_ne_zero hξ hζ hle

theorem lambda_point_amp_mixedΛ {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .d) {s t : ℕ}
    (hph : μ.HasPhases (s : ℤ) (t : ℤ)) :
    ∃ (g : ℤ → FractionRing Lambda) (c : AmpCoords μ 2 → FractionRing Lambda),
      (∀ y, y ∉ mixCols μ (s : ℤ) (t : ℤ) → g y = 0) ∧
      (∀ x ∈ mixRows μ, hΛ (x - t) + ∑ y ∈ mixCols μ (s : ℤ) (t : ℤ), g y * hΛ (x - y) = 0) ∧
      ((t : ℤ) ≠ 0 → g 0 ≠ 0) ∧
      (ampGcm μ 2 c s t).coeff 0 ≠ 0 ∧ (∀ n : ℕ, (n : ℤ) ≤ 2 * μ.period + μ.width →
        PowerSeries.coeff n ((ampPcm μ 2 c s : PowerSeries (FractionRing Lambda)) *
          (ampGcm μ 2 c s t : PowerSeries (FractionRing Lambda))⁻¹) = hΛ n) ∧
      (∀ o : OutsideG μ.E μ.width, c (.inr (.inl (⟨1, by omega⟩, .inr o))) =
        g ((μ.period.toNat : ℤ) + o.val)) :=
  lambda_point_amp_mixedK hΛ hΛ_neg hΛ_detK hl hc hph

end SkewRibbonRecognition
