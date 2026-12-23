-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedBasePoint.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedBasePoint.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedBasePoint.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.LandingSupportGen
import SkewRibbonRecognition.Cofaces.LandingBasePoint

/-!
# A point of the wave-free mixed chart with the letters of an arbitrary field up to `N_J`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:source-chart`, `ph:mixed-native`, `ph:zero-matrix`): at
a mixed landing the outside waves of the source chart begin strictly above `N_J = r + v < 2r`, so
the wave-free numerator and denominator `P'`, `G'` agree with the full chart through the
coefficient of `z^{N_J}`, and the point of `lambda_point_gen` gives the wave-free alphabet the
letters `hk n` for every `n ≤ N_J`.

* `lambda_point_mixed_base`: a point `c` over `K` with nonzero constant denominator coefficient
  whose wave-free alphabet is `hk` on `[0, N_J]`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison

section Point

variable {K : Type*} [Field K] (hk : ℤ → K) (hneg : ∀ m < 0, hk m = 0)
  (hdetK : ∀ {k : ℕ} {ξ ζ : Fin k → ℤ}, StrictAnti ξ → StrictAnti ζ → (∀ i, ζ i ≤ ξ i) →
    (jtK hk ξ ζ).det ≠ 0)
variable {L : LandingData} (hc : L.μ.case = .d) {s t : ℤ} (hph : L.μ.HasPhases s t)
include hneg hdetK hc hph

/-- **A point of the wave-free mixed chart** whose denominator has a nonzero constant
coefficient and whose alphabet `P' / G'` is `hk` on `[0, N_J]`. -/
theorem lambda_point_mixed_base :
    ∃ c : LandingCoords L → K,
      (chartBaseG L c s.toNat t.toNat).coeff 0 ≠ 0 ∧ ∀ n : ℕ, (n : ℤ) ≤ span L.μ.E →
      PowerSeries.coeff n ((chartBaseP L c s.toNat : PowerSeries K) *
        (chartBaseG L c s.toNat t.toNat : PowerSeries K)⁻¹) = hk n := by
  obtain ⟨c, hc0, hcpt⟩ := lambda_point_gen hk hneg hdetK hc hph
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨hr1, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hPe : ∀ e : ℕ, (e : ℤ) ≤ span L.μ.E →
      (chartBaseP L c s.toNat).coeff e = (chartP L c s.toNat).coeff e := fun e he => by
    rw [chartP_eq_base_add, Polynomial.coeff_add, coeff_chartWavesP_le c hsp he (by omega),
      add_zero]
  have hGe : ∀ e : ℕ, (e : ℤ) ≤ span L.μ.E →
      (chartBaseG L c s.toNat t.toNat).coeff e = (chartG L c s.toNat t.toNat).coeff e :=
    fun e he => by
    rw [chartG_eq_base_add, Polynomial.coeff_add, coeff_chartWavesG_le c hsp he (by omega),
      add_zero]
  refine ⟨c, ?_, fun n hn => ?_⟩
  · rw [hGe 0 (by omega)]; exact hc0
  · rw [coeff_mul_inv_congr (m := n + 1) (P₂ := (chartP L c s.toNat : PowerSeries K))
      (G₂ := (chartG L c s.toNat t.toNat : PowerSeries K))
      (fun e he => by
        rw [Polynomial.coeff_coe, Polynomial.coeff_coe]; exact hPe e (by omega))
      (fun e he => by
        rw [Polynomial.coeff_coe, Polynomial.coeff_coe]; exact hGe e (by omega)) n (by omega)]
    exact hcpt n (by omega)

end Point

end SkewRibbonRecognition
