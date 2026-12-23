-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Response/CapInstance.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Response/CapInstance.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Response/CapInstance.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Response.FirstResponse

/-!
# The cap vector, its limit, and the cap residual

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `lem:first-response`, `eq:own-unit`) and section "The complete scalar and
its second channel" (`sec:response`, `lem:boolean`), the cap data consumed by the return
projection.

For a cap setup `S` (rows `I₀ ∪ Z`, columns `C₀ ∪ Z`) and the top row `c` above every row, the
normalized cap vector is `ℓ_c = 1` together with the projection `y` of the row `-h_{c-j}`.  Its
entries are `O(ν⁻¹)` on the units and `ℓ_∞ + O(ν⁻¹)` on the core rows, with
`ℓ_∞,i = -∑_k h_{c - e k} (A⁻¹)_{k i}`.  Its residual `∑_i ℓ_i h_{i-j}` vanishes on the cap columns
and is `G_u + O(ν⁻¹)` at a column `u` outside the cap, `G_u = ∑_i ℓ_{∞,i} h_{i-u}`.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open PowerSeries HahnSeries

namespace ProjSetup

variable (S : ProjSetup)

/-- The limit `ℓ_∞` of the cap vector on the rows: `-∑_k h_{c - e k} (A⁻¹)_{k i}` on a core row,
`0` on a unit. -/
noncomputable def capLim (c : ℤ) (i : ℤ) : LamK :=
  if h : i ∈ S.I₀ then -∑ k : S.I₀, hK (c - (S.e k : ℤ)) * S.A⁻¹ k ⟨i, h⟩ else 0

/-- The cap vector with its limit: the projection of `-h_{c-j}` exists, is unique, is `O(ν⁻¹)`
on the units, and tends to `ℓ_∞` on the core rows. -/
theorem capVector_limit (hdet : S.A.det ≠ 0) (c : ℤ) :
    ∃ y : ℤ → HahnSeries ℤ LamK, S.IsProj (capRhs c) y ∧
      (∀ y', S.IsProj (capRhs c) y' → y' = y) ∧
      ∀ i ∈ S.I₀ ∪ S.Z, Small 1 (y i - cK (S.capLim c i)) := by
  obtain ⟨y, T, hp, hu, hT1, hT2, hz, hi⟩ := S.proj_exists hdet (capRhs c)
  have hTm : SmallMat 1 T := hT1
  have hA : SmallMat 0 ((S.A⁻¹).map cK) := smallMat_map_cK _
  have hX : SmallMat 0 (S.X.map cK) := smallMat_map_cK _
  have hY : SmallMat 0 (S.Y.map cK) := smallMat_map_cK _
  have m1 : SmallMat 1 ((S.A⁻¹).map cK * S.X.map cK * T) := by
    simpa using (hA.mul hX).mul hTm
  have hW : SmallMat 1 ((S.A⁻¹).map cK * S.X.map cK * T * S.Y.map cK * (S.A⁻¹).map cK) := by
    simpa using (((hA.mul hX).mul hTm).mul hY).mul hA
  have m3 : SmallMat 1 (T * S.Y.map cK * (S.A⁻¹).map cK) := by
    simpa using (hTm.mul hY).mul hA
  refine ⟨y, hp, hu, fun i hmem => ?_⟩
  by_cases hI : i ∈ S.I₀
  · have hl : S.capLim c i = -∑ k : S.I₀, hK (c - (S.e k : ℤ)) * S.A⁻¹ k ⟨i, hI⟩ := by
      unfold capLim; rw [dif_pos hI]
    have hyi := hi ⟨i, hI⟩
    have key : y i - cK (S.capLim c i)
        = ∑ k : S.I₀, capRhs c (S.e k) *
            ((S.A⁻¹).map cK * S.X.map cK * T * S.Y.map cK * (S.A⁻¹).map cK) k ⟨i, hI⟩
          - ∑ z : S.Z, capRhs c z * (T * S.Y.map cK * (S.A⁻¹).map cK) z ⟨i, hI⟩ := by
      have e1 : cK (S.capLim c i) = ∑ k : S.I₀, capRhs c (S.e k) * (S.A⁻¹).map cK k ⟨i, hI⟩ := by
        rw [hl]
        simp only [map_neg, map_sum, map_mul, capRhs, Matrix.map_apply]
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ => (neg_mul _ _).symm
      have e2 : y i = _ := hyi
      rw [e2, e1]
      simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
      ring
    rw [key]
    refine Small.sub (Small.sum _ fun k _ => ?_) (Small.sum _ fun z _ => ?_)
    · simpa using (capRhs_small c (S.e k)).mul (hW k ⟨i, hI⟩)
    · simpa using (capRhs_small c z).mul (m3 z ⟨i, hI⟩)
  · have hZ : i ∈ S.Z := by
      rcases Finset.mem_union.mp hmem with h | h
      · exact absurd h hI
      · exact h
    have hl : S.capLim c i = 0 := by unfold capLim; rw [dif_neg hI]
    rw [hl, map_zero, sub_zero]
    obtain ⟨y0, hp0, _, hz0, _⟩ := S.capVector_bound hdet c
    have h0 : y0 = y := hu y0 hp0
    subst h0
    exact hz0 ⟨i, hZ⟩

/-- The residual of the cap vector `(ℓ_c = 1, y)` at the column `j`. -/
noncomputable def capResidual (c : ℤ) (y : ℤ → HahnSeries ℤ LamK) (j : ℤ) : HahnSeries ℤ LamK :=
  cK (hK (c - j)) + ∑ i ∈ S.I₀ ∪ S.Z, y i * hnu (i - j)

/-- The limiting forcing `G_j = ∑_i ℓ_{∞,i} h_{i-j}` (with `ℓ_c = 1`). -/
noncomputable def capG (c : ℤ) (j : ℤ) : LamK :=
  hK (c - j) + ∑ i ∈ S.I₀ ∪ S.Z, S.capLim c i * hK (i - j)

/-- The cap residual vanishes on the columns of the cap (`v_L(j) = 0`, `j ∈ C₀ ∪ Z`). -/
theorem capResidual_zero {c : ℤ} {y : ℤ → HahnSeries ℤ LamK} (hp : S.IsProj (capRhs c) y)
    {j : ℤ} (hj : j ∈ S.C₀ ∪ S.Z) : S.capResidual c y j = 0 := by
  have := hp.2 j hj
  unfold capResidual
  rw [this]
  unfold capRhs
  ring

/-- At a column `u` outside the rows, the residual is `G_u + O(ν⁻¹)` (`eq:own-unit`'s forcing). -/
theorem capResidual_G {c : ℤ} {y : ℤ → HahnSeries ℤ LamK}
    (hy : ∀ i ∈ S.I₀ ∪ S.Z, Small 1 (y i - cK (S.capLim c i)))
    {u : ℤ} (hu : u ∉ S.I₀ ∪ S.Z) :
    Small 1 (S.capResidual c y u - cK (S.capG c u)) := by
  have e : S.capResidual c y u - cK (S.capG c u)
      = ∑ i ∈ S.I₀ ∪ S.Z, (y i - cK (S.capLim c i)) * cK (hK (i - u)) := by
    unfold capResidual capG
    simp only [map_add, map_sum, map_mul, sub_mul, Finset.sum_sub_distrib]
    have : ∀ i ∈ S.I₀ ∪ S.Z, hnu (i - u) = cK (hK (i - u)) := fun i hi =>
      hnu_of_ne (fun h => hu (by
        have e2 : i = u := by omega
        exact e2 ▸ hi))
    rw [Finset.sum_congr rfl fun i hi => by rw [this i hi]]
    ring
  rw [e]
  exact Small.sum _ fun i hi => by simpa using (hy i hi).mul (small_const (hK (i - u)))

/-- The cap polynomial `l = 1 + ∑ y_i z^{c-i}`. -/
noncomputable def capL (c : ℤ) (y : ℤ → HahnSeries ℤ LamK) : PowerSeries (HahnSeries ℤ LamK) :=
  1 + S.numer c y

/-- The limiting cap series `l_∞ = 1 + ∑ ℓ_{∞,i} z^{c-i}`. -/
noncomputable def capLInf (c : ℤ) : PowerSeries LamK :=
  1 + (∑ i : S.I₀, PowerSeries.monomial (c - (i : ℤ)).toNat (S.capLim c i)
    + ∑ z : S.Z, PowerSeries.monomial (c - (z : ℤ)).toNat (S.capLim c z))

theorem capL_const {c : ℤ} (y : ℤ → HahnSeries ℤ LamK) (hlt : ∀ i ∈ S.I₀ ∪ S.Z, i < c) :
    PowerSeries.constantCoeff (S.capL c y) = 1 := by
  have hz : ∀ i ∈ S.I₀ ∪ S.Z, (c - i).toNat ≠ 0 := fun i hi => by have := hlt i hi; omega
  have h0 : PowerSeries.coeff 0 (S.numer c y) = 0 := by
    unfold numer
    simp only [map_add, map_sum, PowerSeries.coeff_monomial]
    rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
    · intro z _
      rw [if_neg (Ne.symm (hz z (Finset.mem_union_right _ z.2)))]
    · intro i _
      rw [if_neg (Ne.symm (hz i (Finset.mem_union_left _ i.2)))]
  unfold capL
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_add, h0, PowerSeries.coeff_zero_one,
    add_zero]

theorem capLInf_const {c : ℤ} (hlt : ∀ i ∈ S.I₀ ∪ S.Z, i < c) :
    PowerSeries.constantCoeff (S.capLInf c) = 1 := by
  have hz : ∀ i ∈ S.I₀ ∪ S.Z, (c - i).toNat ≠ 0 := fun i hi => by have := hlt i hi; omega
  have h0 : PowerSeries.coeff 0 (∑ i : S.I₀, PowerSeries.monomial (c - (i : ℤ)).toNat
        (S.capLim c i) + ∑ z : S.Z, PowerSeries.monomial (c - (z : ℤ)).toNat (S.capLim c z)) = 0 := by
    simp only [map_add, map_sum, PowerSeries.coeff_monomial]
    rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
    · intro z _
      rw [if_neg (Ne.symm (hz z (Finset.mem_union_right _ z.2)))]
    · intro i _
      rw [if_neg (Ne.symm (hz i (Finset.mem_union_left _ i.2)))]
  unfold capLInf
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_add, h0, PowerSeries.coeff_zero_one,
    add_zero]

theorem capL_close {c : ℤ} {y : ℤ → HahnSeries ℤ LamK}
    (hy : ∀ i ∈ S.I₀ ∪ S.Z, Small 1 (y i - cK (S.capLim c i))) :
    SmallPS 1 (S.capL c y - PowerSeries.map cK (S.capLInf c)) := by
  have e : S.capL c y - PowerSeries.map cK (S.capLInf c)
      = ∑ i : S.I₀, PowerSeries.monomial (c - (i : ℤ)).toNat (y i - cK (S.capLim c i))
        + ∑ z : S.Z, PowerSeries.monomial (c - (z : ℤ)).toNat (y z - cK (S.capLim c z)) := by
    unfold capL capLInf numer
    simp only [map_add, map_sum, map_one, map_sub, map_monomial_cK, Finset.sum_sub_distrib]
    abel
  rw [e]
  exact (smallPS_sum _ fun (i : S.I₀) _ => smallPS_monomial _ (hy (i : ℤ) (Finset.mem_union_left _ i.2))).add
    (smallPS_sum _ fun (z : S.Z) _ => smallPS_monomial _ (hy (z : ℤ) (Finset.mem_union_right _ z.2)))

/-- The return setup over the same core with units `ZR`. -/
def retSetup (ZR : Finset ℤ) (hIZ : Disjoint S.I₀ ZR) (hCZ : Disjoint S.C₀ ZR) : ProjSetup :=
  { I₀ := S.I₀, C₀ := S.C₀, Z := ZR, hIZ := hIZ, hCZ := hCZ, hIC := S.hIC, e := S.e }

/-- The forcing on the return units: `G_u` at a column outside the cap, `0` on cap columns. -/
noncomputable def retForcing (c : ℤ) (ZR : Finset ℤ) (u : ℤ) : LamK :=
  if u ∈ S.C₀ ∪ S.Z then 0 else S.capG c u

/-- **`lem:first-response` on the cap.**  The cap vector `ℓ` has residual `v` on the columns of the
return setup with units `ZR` and the same core.  The return projection `x_R`, divided by the cap
series `l`, is `ν⁻¹ ∑_u G_u φ_u / l_∞ + O(ν⁻²)`, where only the units `u` outside the cap
columns contribute. -/
theorem upper_first_response (hdet : S.A.det ≠ 0) (c : ℤ) (hlt : ∀ i ∈ S.I₀ ∪ S.Z, i < c)
    (ZR : Finset ℤ) (hIZ : Disjoint S.I₀ ZR) (hCZ : Disjoint S.C₀ ZR) :
    ∃ y : ℤ → HahnSeries ℤ LamK, S.IsProj (capRhs c) y ∧
      ∃ yR : ℤ → HahnSeries ℤ LamK, (S.retSetup ZR hIZ hCZ).IsProj (S.capResidual c y) yR ∧
        ∀ T : PowerSeries (HahnSeries ℤ LamK), T * S.capL c y = (S.retSetup ZR hIZ hCZ).numer c yR →
          SmallPS 2 (T - PowerSeries.C tinv * PowerSeries.map cK
            ((S.retSetup ZR hIZ hCZ).phiSum c
              (fun u : (S.retSetup ZR hIZ hCZ).Z => S.retForcing c ZR u) * (S.capLInf c)⁻¹)) := by
  obtain ⟨y, hp, hu, hlim⟩ := S.capVector_limit hdet c
  set R := S.retSetup ZR hIZ hCZ with hR
  have hRdet : R.A.det ≠ 0 := hdet
  have hv0 : ∀ k : R.I₀, S.capResidual c y (R.e k) = 0 := fun k =>
    S.capResidual_zero hp (Finset.mem_union_left _ (S.e k).2)
  have hvG : ∀ z : R.Z, Small 1 (S.capResidual c y z - cK (S.retForcing c ZR z)) := fun z => by
    by_cases hz : (z : ℤ) ∈ S.C₀ ∪ S.Z
    · rw [S.capResidual_zero hp hz]
      simp only [retForcing, if_pos hz, map_zero, sub_zero]
      exact Small.zero 1
    · have hnI : (z : ℤ) ∉ S.I₀ := fun h => Finset.disjoint_left.mp hIZ h z.2
      have hnZ : (z : ℤ) ∉ S.Z := fun h => hz (Finset.mem_union_right _ h)
      simp only [retForcing, if_neg hz]
      exact S.capResidual_G hlim (fun h => by
        rcases Finset.mem_union.mp h with h | h
        exacts [hnI h, hnZ h])
  obtain ⟨yR, hpR, huR, hT⟩ := R.first_response hRdet c (S.capResidual c y)
    (fun z => S.retForcing c ZR z) hv0 hvG (S.capL_const y hlt) (S.capLInf_const hlt)
    (S.capL_close hlim)
  exact ⟨y, hp, yR, hpR, hT⟩

/-- **`lem:first-response` on the cap, general return core.**  `R` is any return setup whose core
columns are cap columns and whose units outside the cap columns are not cap rows.  The return
projection of the cap residual, divided by `l`, is `ν⁻¹ ∑_u G_u φ_u / l_∞ + O(ν⁻²)`. -/
theorem upper_first_response_gen (hdet : S.A.det ≠ 0) (c : ℤ)
    (hlt : ∀ i ∈ S.I₀ ∪ S.Z, i < c) (R : ProjSetup) (hRdet : R.A.det ≠ 0)
    (hcore : ∀ k : R.I₀, (R.e k : ℤ) ∈ S.C₀ ∪ S.Z)
    (hvac : ∀ z : R.Z, (z : ℤ) ∉ S.C₀ ∪ S.Z → (z : ℤ) ∉ S.I₀ ∪ S.Z) :
    ∃ y : ℤ → HahnSeries ℤ LamK, S.IsProj (capRhs c) y ∧
      ∃ yR : ℤ → HahnSeries ℤ LamK, R.IsProj (S.capResidual c y) yR ∧
        ∀ T : PowerSeries (HahnSeries ℤ LamK), T * S.capL c y = R.numer c yR →
          SmallPS 2 (T - PowerSeries.C tinv * PowerSeries.map cK
            (R.phiSum c (fun u : R.Z => if (u : ℤ) ∈ S.C₀ ∪ S.Z then 0 else S.capG c u)
              * (S.capLInf c)⁻¹)) := by
  obtain ⟨y, hp, hu, hlim⟩ := S.capVector_limit hdet c
  have hv0 : ∀ k : R.I₀, S.capResidual c y (R.e k) = 0 := fun k =>
    S.capResidual_zero hp (hcore k)
  have hvG : ∀ z : R.Z, Small 1 (S.capResidual c y z -
      cK (if (z : ℤ) ∈ S.C₀ ∪ S.Z then 0 else S.capG c z)) := fun z => by
    by_cases hz : (z : ℤ) ∈ S.C₀ ∪ S.Z
    · rw [S.capResidual_zero hp hz, if_pos hz, map_zero, sub_zero]
      exact Small.zero 1
    · rw [if_neg hz]
      exact S.capResidual_G hlim (hvac z hz)
  obtain ⟨yR, hpR, huR, hT⟩ := R.first_response hRdet c (S.capResidual c y)
    (fun z => if (z : ℤ) ∈ S.C₀ ∪ S.Z then 0 else S.capG c z) hv0 hvG
    (S.capL_const y hlt) (S.capLInf_const hlt) (S.capL_close hlim)
  exact ⟨y, hp, yR, hpR, hT⟩

end ProjSetup

end SkewRibbonPeriod.Response
