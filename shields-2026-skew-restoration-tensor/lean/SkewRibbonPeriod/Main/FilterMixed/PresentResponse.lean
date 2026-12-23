-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterMixed/PresentResponse.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterMixed/PresentResponse.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterMixed/PresentResponse.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Response.RowExpansion

/-!
# The first-order response of a present end

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `lem:first-response`, `eq:first-response`, the case `e_R = 1`).

`row_first_response` assumes the return rows lie in the cap rows.  The present end has no such
inclusion: a return unit outside the cap is an added unit, with cap coefficient `ℓ = 0`.  Extending
the cap rows by the return rows changes neither the cap vector nor the missing cap rows, so
`T = 1 + ν⁻¹ ∑_{u ∈ U ∖ rows} G_u φ_u^∞ / l_∞ + O(ν⁻²)` holds for an arbitrary return, the sum
running over the missing cap rows only: added units contribute nothing.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open PowerSeries HahnSeries

namespace ProjSetup

/-- **`lem:first-response`, `e_R = 1`, an arbitrary return.**  The cap vector `ℓ` is supported on the
cap rows `U` and the return rows `I₀ ∪ Z` are arbitrary.  The missing cap rows `U ∖ (I₀ ∪ Z)`
carry the first response; a return row outside `U` contributes nothing. -/
theorem row_first_response_present (R : ProjSetup) (hdet : R.A.det ≠ 0) (U : Finset ℤ)
    (c : ℤ) (ℓ v y : ℤ → HahnSeries ℤ LamK) (hsupp : ∀ i, i ∉ U → ℓ i = 0)
    (hv : ∀ j ∈ R.C₀ ∪ R.Z, v j = ∑ i ∈ U, ℓ i * hnu (i - j)) (hy : R.IsProj v y)
    (G : ℤ → LamK)
    (hmiss : ∀ u ∈ U \ (R.I₀ ∪ R.Z), u ∉ R.C₀ ∪ R.Z ∧ Small 2 (ℓ u + tinv * cK (G u)))
    {lInf : PowerSeries LamK} (hl0 : PowerSeries.constantCoeff (lin U ℓ c) = 1)
    (hlInf0 : PowerSeries.constantCoeff lInf = 1)
    (hl : SmallPS 1 (lin U ℓ c - PowerSeries.map cK lInf)) :
    ∀ T : PowerSeries (HahnSeries ℤ LamK), T * lin U ℓ c = lin (R.I₀ ∪ R.Z) y c →
      SmallPS 2 (T - 1 - PowerSeries.C tinv *
        PowerSeries.map cK (R.Ninf (U \ (R.I₀ ∪ R.Z)) G c * lInf⁻¹)) := by
  classical
  have hlin : lin (U ∪ (R.I₀ ∪ R.Z)) ℓ c = lin U ℓ c := by
    rw [lin_sdiff (U ∪ (R.I₀ ∪ R.Z)) U Finset.subset_union_left]
    have : lin ((U ∪ (R.I₀ ∪ R.Z)) \ U) ℓ c = 0 := by
      unfold lin
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [hsupp i (Finset.mem_sdiff.mp hi).2]
      simp
    rw [this, add_zero]
  have hsd : (U ∪ (R.I₀ ∪ R.Z)) \ (R.I₀ ∪ R.Z) = U \ (R.I₀ ∪ R.Z) := by
    rw [Finset.union_sdiff_right]
  have hsum : ∀ j, ∑ i ∈ U ∪ (R.I₀ ∪ R.Z), ℓ i * hnu (i - j) = ∑ i ∈ U, ℓ i * hnu (i - j) := by
    intro j
    rw [← Finset.sum_sdiff (Finset.subset_union_left : U ⊆ U ∪ (R.I₀ ∪ R.Z))]
    have : ∑ i ∈ (U ∪ (R.I₀ ∪ R.Z)) \ U, ℓ i * hnu (i - j) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hsupp i (Finset.mem_sdiff.mp hi).2, zero_mul]
    rw [this, zero_add]
  have := R.row_first_response hdet (U ∪ (R.I₀ ∪ R.Z)) Finset.subset_union_right c ℓ v y
    (fun j hj => by rw [hsum]; exact hv j hj) hy G (by rw [hsd]; exact hmiss)
    (by rw [hlin]; exact hl0) hlInf0 (by rw [hlin]; exact hl)
  intro T hT
  rw [hlin] at this
  rw [hsd] at this
  exact this T hT

end ProjSetup

end SkewRibbonPeriod.Response
