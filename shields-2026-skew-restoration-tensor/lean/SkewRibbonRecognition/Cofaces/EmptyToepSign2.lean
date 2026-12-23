-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/EmptyToepSign2.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/EmptyToepSign2.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/EmptyToepSign2.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.EmptyToepSign
import SkewRibbonRecognition.Cofaces.LandingBasePointH

/-!
# The structured point of the wave-free chart, and the linear relation of an active entry

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`, empty finer.

* `lambda_point_base_spec2H`: `lambda_point_baseH` with its fixed-word solution and the outside
  denominator coordinates exposed.
* `ordinary_PG_linear_pointH`: `ordinary_PG_linear_point` at any phases (`HasPhases`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison Matrix

section Point

variable {K : Type*} [Field K] (hk : ℤ → K) (hneg : ∀ m < 0, hk m = 0)
  (hdetK : ∀ {k : ℕ} {ξ ζ : Fin k → ℤ}, StrictAnti ξ → StrictAnti ζ → (∀ i, ζ i ≤ ξ i) →
    (jtK hk ξ ζ).det ≠ 0)
variable {L : LandingData} (hc : L.μ.case = .a) {s t : ℤ} (hph : L.μ.HasPhases s t)
include hneg hdetK hc hph

theorem lambda_point_base_spec2H :
    ∃ (g : ℤ → K) (c : LandingCoords L → K),
      (∀ y, y ∉ fixedColsA L.μ t → g y = 0) ∧
      (∀ x ∈ fixedRowsA L.μ s, hk (x - t) + ∑ y ∈ fixedColsA L.μ t, g y * hk (x - y) = 0) ∧
      (chartBaseG L c s.toNat t.toNat).coeff 0 ≠ 0 ∧ (∀ n : ℕ, (n : ℤ) ≤ span L.μ.E →
      PowerSeries.coeff n ((chartBaseP L c s.toNat : PowerSeries K) *
        (chartBaseG L c s.toNat t.toNat : PowerSeries K)⁻¹) = hk n) ∧
      (∀ o : OutsideG L.μ.E L.μ.width, c (landingGC L o) = g o.val) := by
  obtain ⟨g, c, hg0, hrow0, hc0, hcpt, -, -, -, -, hout, -⟩ :=
    lambda_point_ord_spec2H hk hneg hdetK hc hph
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨-, -, -, -, -, hvr, hsp, -⟩ := ordWordsH hl hc hph
  obtain ⟨hr1, hspan⟩ := period_span hl
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hPe : ∀ e : ℕ, e ≤ span L.μ.E →
      (chartBaseP L c s.toNat).coeff e = (chartP L c s.toNat).coeff e := fun e he => by
    rw [chartP_eq_base_addH, Polynomial.coeff_add, coeff_chartWavesP_leH c hsp (by exact_mod_cast he)
      (by omega), add_zero]
  have hGe : ∀ e : ℕ, e ≤ span L.μ.E →
      (chartBaseG L c s.toNat t.toNat).coeff e = (chartG L c s.toNat t.toNat).coeff e :=
    fun e he => by
    rw [chartG_eq_base_addH, Polynomial.coeff_add, coeff_chartWavesG_leH c hsp (by exact_mod_cast he)
      (by omega), add_zero]
  refine ⟨g, c, hg0, hrow0, ?_, fun n hn => ?_, hout⟩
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
