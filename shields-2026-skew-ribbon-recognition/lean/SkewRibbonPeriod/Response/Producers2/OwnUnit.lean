-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Response/Producers2/OwnUnit.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Response.CapInstance

/-!
# The own-unit asymptotic of the cap vector

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `eq:own-unit`): on a unit `z` of the cap setup, the cap vector satisfies
`ℓ_z = -ν⁻¹ G_z + O(ν⁻²)`.

The residual at the column `z` vanishes; its `i = z` term is `ℓ_z ν`, the others are constants
times `ℓ_i`, and replacing `ℓ_i` by its limit leaves exactly `G_z` up to `O(ν⁻¹)`.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open PowerSeries HahnSeries

namespace ProjSetup

variable (S : ProjSetup)

theorem hK_zero : hK 0 = 0 := by unfold hK; rw [if_neg (lt_irrefl _)]

/-- **`eq:own-unit`.**  On a unit `z` of the cap setup, `ℓ_z + ν⁻¹ G_z = O(ν⁻²)`. -/
theorem capVector_unit_asymptotic (c : ℤ) (y : ℤ → HahnSeries ℤ LamK)
    (hp : S.IsProj (capRhs c) y)
    (hlim : ∀ i ∈ S.I₀ ∪ S.Z, Small 1 (y i - cK (S.capLim c i))) (z : ℤ) (hz : z ∈ S.Z) :
    Small 2 (y z + tinv * cK (S.capG c z)) := by
  have hzr : z ∈ S.I₀ ∪ S.Z := Finset.mem_union_right _ hz
  have hzc : z ∈ S.C₀ ∪ S.Z := Finset.mem_union_right _ hz
  have hres := S.capResidual_zero hp hzc
  unfold capResidual at hres
  rw [← Finset.add_sum_erase _ _ hzr, sub_self, hnu_zero] at hres
  have hrest : ∀ i ∈ (S.I₀ ∪ S.Z).erase z, hnu (i - z) = cK (hK (i - z)) := fun i hi =>
    hnu_of_ne (fun h => (Finset.mem_erase.mp hi).1 (by omega))
  rw [Finset.sum_congr rfl fun i hi => by rw [hrest i hi]] at hres
  have hG : cK (S.capG c z) = cK (hK (c - z)) +
      ∑ i ∈ (S.I₀ ∪ S.Z).erase z, cK (S.capLim c i) * cK (hK (i - z)) := by
    unfold capG
    rw [← Finset.add_sum_erase _ _ hzr, sub_self, hK_zero]
    simp only [map_add, map_sum, map_mul, mul_zero, map_zero, zero_add]
  have key : y z + tinv * cK (S.capG c z) =
      -(tinv * ∑ i ∈ (S.I₀ ∪ S.Z).erase z, (y i - cK (S.capLim c i)) * cK (hK (i - z))) := by
    have h1 : tinv * (cK (hK (c - z)) + (y z * nuS +
        ∑ i ∈ (S.I₀ ∪ S.Z).erase z, y i * cK (hK (i - z)))) = 0 := by rw [hres, mul_zero]
    have h2 : (nuS : HahnSeries ℤ LamK) * tinv = 1 := nuS_mul_tinv
    rw [hG]
    simp only [sub_mul, Finset.sum_sub_distrib, mul_add, mul_sub, Finset.mul_sum] at h1 ⊢
    have h3 : tinv * (y z * nuS) = y z := by
      calc tinv * (y z * nuS) = y z * (nuS * tinv) := by ring
        _ = y z := by rw [h2, mul_one]
    rw [h3] at h1
    linear_combination h1
  rw [key]
  refine (Small.neg ?_)
  have : Small 1 (∑ i ∈ (S.I₀ ∪ S.Z).erase z,
      (y i - cK (S.capLim c i)) * cK (hK (i - z))) :=
    Small.sum _ fun i hi => by
      simpa using (hlim i (Finset.mem_of_mem_erase hi)).mul (small_const (hK (i - z)))
  simpa using small_tinv.mul this

end ProjSetup

end SkewRibbonPeriod.Response
