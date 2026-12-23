/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Cofaces.FixedBoardAgree
import SkewRibbonRecognition.Cofaces.MixedBasePointWeak
import SkewRibbonRecognition.Cofaces.CohChartPoint

/-!
# A coherent alphabet with a different top letter has the consumed boards nonzero

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:zero-matrix`): an alphabet `hk` that agrees with the
coherent letters `cohH` below `r` has the two fixed-word boards of `fixed_solution_gen'` nonzero,
whatever it does at or above `r`, in particular at the top letter `h_{N_J}`, `N_J = r + v`.  The
boards are block triangular (`det_jtK_eq_of_agree`), so their determinants equal the coherent ones.

* `fixed_hdetW_of_agree`: the hypothesis `hdetW` of `lambda_point_mixed_base'`.
* `neutral_mixed_point`: the point of the wave-free mixed chart with alphabet `hk` on `[0, N_J]`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison SkewCoframeRigidity SkewCoframeRigidity.Coframe

section

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .d) {s t : ℤ} (hph : μ.HasPhases s t)
include hl hc hph

/-- **The fixed-word boards of an alphabet agreeing with `cohH` below `r` are nonzero.** -/
theorem fixed_hdetW_of_agree (hk : ℤ → CohField) (hneg : ∀ m < 0, hk m = 0)
    (hag : ∀ m < μ.period, hk m = cohH m) {n : ℤ} (hn : n ∈ betaY μ.E) (hnv : n ≤ μ.width)
    (hcard : (fixedCols μ s n).card = (fixedRows μ).card) :
    (jtK hk (decEnum (fixedRows μ) rfl) (decEnum (fixedCols μ s n) hcard)).det ≠ 0 := by
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨-, hcount⟩ := fixed_counts hl hc hph hn
  rw [← fixed_det_agree hl hc hph cohH hk cohH_neg hneg (fun m hm => (hag m hm).symm) hn
    (by omega) hcard]
  exact coh_jtK_det_ne_zero (decEnum_strictAnti _ _) (decEnum_strictAnti _ _)
    (decEnum_le_of_count rfl hcard hcount)

end

/-- **The wave-free mixed point with an alphabet agreeing with `cohH` below `r`.** -/
theorem neutral_mixed_point {L : LandingData} (hc : L.μ.case = .d) {s t : ℤ}
    (hph : L.μ.HasPhases s t) (hk : ℤ → CohField) (hneg : ∀ m < 0, hk m = 0)
    (hag : ∀ m < L.μ.period, hk m = cohH m) :
    ∃ c : LandingCoords L → CohField,
      (chartBaseG L c s.toNat t.toNat).coeff 0 ≠ 0 ∧ ∀ n : ℕ, (n : ℤ) ≤ span L.μ.E →
      PowerSeries.coeff n ((chartBaseP L c s.toNat : PowerSeries CohField) *
        (chartBaseG L c s.toNat t.toNat : PowerSeries CohField)⁻¹) = hk n :=
  lambda_point_mixed_base' hk hneg hc hph (fun {_} hn hnv hcard =>
    fixed_hdetW_of_agree L.legal hc hph hk hneg hag hn hnv hcard)

end SkewRibbonRecognition
