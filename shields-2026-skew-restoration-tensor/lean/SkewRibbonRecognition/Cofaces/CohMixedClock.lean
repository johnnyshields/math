-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/CohMixedClock.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/CohMixedClock.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/CohMixedClock.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedHighBlock
import SkewRibbonRecognition.Cofaces.MixedBasePoint

/-!
# The wave-free mixed chart at the coherent letters, with its clock

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:zero-matrix`): a point of the wave-free mixed chart over
`CohField` whose alphabet is the coherent letters on `[0, N_J]`, together with the decomposition of
its returned coordinate `R_1 = c₀ h_N + ρ`, `c₀ ≠ 0`, `c₀, ρ ∈ letterField N`.

* `coh_mixed_clock`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison SkewCoframeRigidity SkewCoframeRigidity.Coframe
open SkewCoframeRigidity.FixedCap

/-- **The coherent wave-free mixed point and its clock.** -/
theorem coh_mixed_clock {L : LandingData} (hc : L.μ.case = .d) {s t : ℤ}
    (hph : L.μ.HasPhases s t) :
    ∃ c : LandingCoords L → CohField,
      (chartBaseG L c s.toNat t.toNat).coeff 0 ≠ 0 ∧
      (∀ n : ℕ, (n : ℤ) ≤ span L.μ.E →
        PowerSeries.coeff n ((chartBaseP L c s.toNat : PowerSeries CohField) *
          (chartBaseG L c s.toNat t.toNat : PowerSeries CohField)⁻¹) = cohH n) ∧
      ∃ c0 ρ : CohField, c0 ∈ letterField (span L.μ.E) ∧ ρ ∈ letterField (span L.μ.E) ∧
        c0 ≠ 0 ∧ c (.inr (.inr (.inr 1))) = c0 * cohLetters (span L.μ.E) + ρ := by
  obtain ⟨c, h0, hal⟩ := lambda_point_mixed_base cohH cohH_neg
    (fun {_ _ _} hξ hζ hle => coh_jtK_det_ne_zero hξ hζ hle) hc hph
  exact ⟨c, h0, hal, returned_clock hc hph c h0 hal⟩

end SkewRibbonRecognition
