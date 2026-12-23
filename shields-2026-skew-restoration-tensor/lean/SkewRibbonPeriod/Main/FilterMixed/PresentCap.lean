-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterMixed/PresentCap.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterMixed/PresentCap.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterMixed/PresentCap.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterMixed.PresentResponse
import SkewRibbonPeriod.Response.CapInstance

/-!
# The first response of a present end on a cap setup

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `lem:first-response` with `e_R = 1`, `eq:own-unit`).

`cap_unit_expansion`: a cap unit `u` has `ℓ_u = -ν⁻¹ G_u + O(ν⁻²)` (`eq:own-unit`).
`present_first_response`: for a cap setup `S` and an arbitrary return setup `R` whose rows contain
the top row `c`, the return projection of the cap residual, divided by the cap series, is
`1 + ν⁻¹ ∑_{u missing} G_u φ_u / l_∞ + O(ν⁻²)`, the sum over the cap rows outside the return rows,
which are cap units outside the return columns.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open PowerSeries HahnSeries

namespace ProjSetup

variable (S : ProjSetup)

/-- **`eq:own-unit`.**  A cap unit has `ℓ_u = -ν⁻¹ G_u + O(ν⁻²)`. -/
theorem cap_unit_expansion (c : ℤ) {y : ℤ → HahnSeries ℤ LamK} (hp : S.IsProj (capRhs c) y)
    (hy : ∀ i ∈ S.I₀ ∪ S.Z, Small 1 (y i - cK (S.capLim c i))) {u : ℤ} (hu : u ∈ S.Z) :
    Small 2 (y u + tinv * cK (S.capG c u)) := by
  classical
  have hrows : u ∈ S.I₀ ∪ S.Z := Finset.mem_union_right _ hu
  have h0 := S.capResidual_zero hp (Finset.mem_union_right _ hu)
  have huI : u ∉ S.I₀ := fun h => Finset.disjoint_left.mp S.hIZ h hu
  have hcl : S.capLim c u = 0 := by unfold capLim; rw [dif_neg huI]
  unfold capResidual at h0
  rw [← Finset.add_sum_erase _ _ hrows, sub_self, hnu_zero] at h0
  -- `h0 : cK (hK (c-u)) + (y u * nuS + ∑_{i ≠ u} y i * hnu (i-u)) = 0`
  have hrest : ∑ i ∈ (S.I₀ ∪ S.Z).erase u, y i * hnu (i - u)
      = ∑ i ∈ (S.I₀ ∪ S.Z).erase u, y i * cK (hK (i - u)) :=
    Finset.sum_congr rfl fun i hi => by
      rw [hnu_of_ne (fun h => (Finset.mem_erase.mp hi).1 (by omega))]
  rw [hrest] at h0
  have hG : cK (S.capG c u) = cK (hK (c - u)) +
      ∑ i ∈ (S.I₀ ∪ S.Z).erase u, cK (S.capLim c i) * cK (hK (i - u)) := by
    unfold capG
    rw [← Finset.add_sum_erase _ _ hrows, hcl, zero_mul, zero_add]
    simp only [map_add, map_sum, map_mul]
  have hE : Small 1 (∑ i ∈ (S.I₀ ∪ S.Z).erase u, (y i - cK (S.capLim c i)) * cK (hK (i - u))) :=
    Small.sum _ fun i hi => by
      simpa using (hy i (Finset.mem_of_mem_erase hi)).mul (small_const (hK (i - u)))
  have key : y u * nuS + cK (S.capG c u) =
      -(∑ i ∈ (S.I₀ ∪ S.Z).erase u, (y i - cK (S.capLim c i)) * cK (hK (i - u))) := by
    rw [hG]
    simp only [sub_mul, Finset.sum_sub_distrib]
    linear_combination h0
  have : y u + tinv * cK (S.capG c u) =
      -(tinv * ∑ i ∈ (S.I₀ ∪ S.Z).erase u, (y i - cK (S.capLim c i)) * cK (hK (i - u))) := by
    have hnt : tinv * nuS = (1 : HahnSeries ℤ LamK) := by rw [mul_comm]; exact nuS_mul_tinv
    calc y u + tinv * cK (S.capG c u) = tinv * (y u * nuS + cK (S.capG c u)) := by
          linear_combination (-(y u)) * hnt
      _ = _ := by rw [key]; ring
  rw [this]
  simpa using (small_tinv.mul hE).neg

theorem numer_eq_lin (c : ℤ) (y : ℤ → HahnSeries ℤ LamK) :
    S.numer c y = lin (S.I₀ ∪ S.Z) y c := by
  unfold numer lin
  rw [Finset.sum_union S.hIZ]
  congr 1
  · exact Finset.sum_coe_sort S.I₀ (fun i => PowerSeries.monomial (c - i).toNat (y i))
  · exact Finset.sum_coe_sort S.Z (fun i => PowerSeries.monomial (c - i).toNat (y i))

/-- **`lem:first-response`, `e_R = 1`, on a cap setup.**  `R` is any return setup whose rows contain
the top row `c`, with `c` not a return column; every cap row outside the return rows is a cap unit
outside the return columns.  The return projection of the cap residual, divided by the cap series
`l`, is `1 + ν⁻¹ ∑_u G_u φ_u^∞ / l_∞ + O(ν⁻²)` over those missing cap rows. -/
theorem present_first_response (hdet : S.A.det ≠ 0) (c : ℤ)
    (hlt : ∀ i ∈ S.I₀ ∪ S.Z, i < c) (R : ProjSetup) (hRdet : R.A.det ≠ 0)
    (hcR : c ∈ R.I₀) (hcc : c ∉ R.C₀ ∪ R.Z)
    (hM : ∀ u ∈ S.I₀ ∪ S.Z, u ∉ R.I₀ ∪ R.Z → u ∈ S.Z ∧ u ∉ R.C₀ ∪ R.Z) :
    ∃ y : ℤ → HahnSeries ℤ LamK, S.IsProj (capRhs c) y ∧
      ∃ yR : ℤ → HahnSeries ℤ LamK, R.IsProj (S.capResidual c y) yR ∧
        ∀ T : PowerSeries (HahnSeries ℤ LamK), T * S.capL c y = R.numer c yR →
          SmallPS 2 (T - 1 - PowerSeries.C tinv * PowerSeries.map cK
            (R.Ninf ((S.I₀ ∪ S.Z) \ (R.I₀ ∪ R.Z)) (S.capG c) c * (S.capLInf c)⁻¹)) := by
  classical
  obtain ⟨y, hp, hu, hlim⟩ := S.capVector_limit hdet c
  obtain ⟨yR, T0, hpR, -⟩ := R.proj_exists hRdet (S.capResidual c y)
  refine ⟨y, hp, yR, hpR, fun T hT => ?_⟩
  have hcn : c ∉ S.I₀ ∪ S.Z := fun h => lt_irrefl _ (hlt c h)
  set ℓ : ℤ → HahnSeries ℤ LamK := fun i => if i = c then 1 else y i with hℓ
  have hℓy : ∀ i ∈ S.I₀ ∪ S.Z, ℓ i = y i := fun i hi => by
    have hic : i ≠ c := fun h => hcn (h ▸ hi)
    simp only [hℓ, if_neg hic]
  set U : Finset ℤ := insert c (S.I₀ ∪ S.Z) with hUdef
  have hsupp : ∀ i, i ∉ U → ℓ i = 0 := fun i hi => by
    have h1 : i ≠ c := fun h => hi (h ▸ Finset.mem_insert_self _ _)
    have h2 : i ∉ S.I₀ ∪ S.Z := fun h => hi (Finset.mem_insert_of_mem h)
    simp only [hℓ, if_neg h1]
    exact hp.1 i h2
  have hv : ∀ j ∈ R.C₀ ∪ R.Z, S.capResidual c y j = ∑ i ∈ U, ℓ i * hnu (i - j) := by
    intro j hj
    rw [hUdef, Finset.sum_insert hcn]
    have hjc : j ≠ c := fun h => hcc (h ▸ hj)
    have e1 : ℓ c * hnu (c - j) = cK (hK (c - j)) := by
      simp only [hℓ, if_pos rfl, one_mul]
      exact hnu_of_ne (fun h => hjc (by omega))
    rw [e1]
    unfold capResidual
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [hℓy i hi]
  have hlinU : lin U ℓ c = S.capL c y := by
    unfold capL
    rw [numer_eq_lin, hUdef]
    unfold lin
    rw [Finset.sum_insert hcn]
    have : PowerSeries.monomial (c - c).toNat (ℓ c) = (1 : PowerSeries (HahnSeries ℤ LamK)) := by
      simp only [hℓ, if_pos rfl, sub_self, Int.toNat_zero]
      exact by ext k; simp [PowerSeries.coeff_monomial, PowerSeries.coeff_one, eq_comm]
    rw [this]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [hℓy i hi]
  have hmiss : ∀ u ∈ U \ (R.I₀ ∪ R.Z), u ∉ R.C₀ ∪ R.Z ∧
      Small 2 (ℓ u + tinv * cK (S.capG c u)) := by
    intro u hu'
    obtain ⟨huU, huR⟩ := Finset.mem_sdiff.mp hu'
    have huS : u ∈ S.I₀ ∪ S.Z := by
      rcases Finset.mem_insert.mp huU with h | h
      · exact absurd (h ▸ Finset.mem_union_left _ hcR) huR
      · exact h
    obtain ⟨hZ, hC⟩ := hM u huS huR
    refine ⟨hC, ?_⟩
    rw [hℓy u huS]
    exact S.cap_unit_expansion c hp hlim hZ
  have hsd : U \ (R.I₀ ∪ R.Z) = (S.I₀ ∪ S.Z) \ (R.I₀ ∪ R.Z) := by
    rw [hUdef, Finset.insert_sdiff_of_mem _ (Finset.mem_union_left _ hcR)]
  have hl0 : PowerSeries.constantCoeff (lin U ℓ c) = 1 := by
    rw [hlinU]; exact S.capL_const y hlt
  have hl : SmallPS 1 (lin U ℓ c - PowerSeries.map cK (S.capLInf c)) := by
    rw [hlinU]; exact S.capL_close hlim
  have := R.row_first_response_present hRdet U c ℓ (S.capResidual c y) yR hsupp hv hpR (S.capG c)
    hmiss hl0 (S.capLInf_const hlt) hl T (by rw [hlinU, hT, numer_eq_lin])
  rw [hsd] at this
  exact this

end ProjSetup

end SkewRibbonPeriod.Response
