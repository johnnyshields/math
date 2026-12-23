-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Response/Boolean.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Response/Boolean.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Response/Boolean.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Response.CapInstance

/-!
# The Boolean limit of the upper cap response

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `lem:boolean`, the Boolean limit `T_R → e_R ∈ {0, 1}`).

The cap vector `ℓ` of a cap setup `S` with top row `c` (`ℓ_c = 1`) has the full residual
`v_j = ∑_i ℓ_i h_{i-j}` over the cap rows and `c` (`fullResidual`).  On every column other than `c`
it is the `capResidual` of `CapInstance.lean`; at the column `c` itself the top row contributes
`ℓ_c h_0 = ν`, which is the order-`ν` vacancy entry of the proof.

* `proj_zeroth_order`: a residual vanishing on the core columns and equal to `ν a_z + O(1)` on the
  unit `z` has its projection equal to `a_z + O(ν⁻¹)` on the units and
  `-∑_z a_z (Y A⁻¹)_{z i} + O(ν⁻¹)` on the core rows.
* `zeroth_order_quotient`: `x = N + O(ν⁻¹)` and `l = l_∞ + O(ν⁻¹)` give `x / l = N / l_∞ + O(ν⁻¹)`.
* `upper_boolean_absent`: the vacancy `c` is not a return column, and `T_R → 0`.
* `upper_boolean_present`: the vacancy `c` is a return unit over the core of the cap, and `T_R → 1`.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open PowerSeries HahnSeries

theorem small_nuS : Small (-1) (nuS : HahnSeries ℤ LamK) := fun j hj => by
  unfold nuS; rw [coeff_single, if_neg (by omega)]

/-- **Zeroth-order quotient.**  If `l = l_∞ + O(ν⁻¹)` with `l(0) = l_∞(0) = 1`, `x = N + O(ν⁻¹)`
and `T * l = x`, then `T = N / l_∞ + O(ν⁻¹)`. -/
theorem zeroth_order_quotient {l T x : PowerSeries (HahnSeries ℤ LamK)}
    {lInf N : PowerSeries LamK}
    (hl0 : PowerSeries.constantCoeff l = 1) (hlInf0 : PowerSeries.constantCoeff lInf = 1)
    (hl : SmallPS 1 (l - PowerSeries.map cK lInf))
    (hx : SmallPS 1 (x - PowerSeries.map cK N)) (hT : T * l = x) :
    SmallPS 1 (T - PowerSeries.map cK (N * lInf⁻¹)) := by
  have hlInfne : PowerSeries.constantCoeff lInf ≠ 0 := by rw [hlInf0]; exact one_ne_zero
  have hinv : lInf * lInf⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hlInfne
  set M : PowerSeries (HahnSeries ℤ LamK) := PowerSeries.map cK lInf with hM
  set T0 : PowerSeries (HahnSeries ℤ LamK) := PowerSeries.map cK (N * lInf⁻¹) with hT0
  have hT0M : T0 * M = PowerSeries.map cK N := by
    rw [hT0, hM, ← map_mul, mul_assoc, mul_comm lInf⁻¹ lInf, hinv, mul_one]
  have hlbd : SmallPS 0 l := by
    have : l = (l - M) + M := by ring
    rw [this]; exact (hl.mono (by norm_num)).add (smallPS_map 0 lInf)
  have e : (T - T0) * l = (x - PowerSeries.map cK N) - T0 * (l - M) := by
    rw [sub_mul, hT, mul_sub, hT0M]; ring
  have hR : SmallPS 1 ((x - PowerSeries.map cK N) - T0 * (l - M)) :=
    hx.sub (by have := (smallPS_map 0 (N * lInf⁻¹)).mul hl; rwa [zero_add] at this)
  exact SmallPS.quot_order hl0 hlbd hR e

namespace ProjSetup

variable (S : ProjSetup)

/-- **Zeroth-order projection.**  If `v` vanishes on the core columns and `v_z = ν a_z + O(1)` on
the units, the projection `y` of `v` is `a_z + O(ν⁻¹)` on the unit `z` and
`-∑_z a_z (Y A⁻¹)_{z i} + O(ν⁻¹)` on the core row `i`. -/
theorem proj_zeroth_order (hdet : S.A.det ≠ 0) (v : ℤ → HahnSeries ℤ LamK) (a : S.Z → LamK)
    (hv0 : ∀ k : S.I₀, v (S.e k) = 0) (hv : ∀ z : S.Z, Small 0 (v z - nuS * cK (a z))) :
    ∃ y : ℤ → HahnSeries ℤ LamK, S.IsProj v y ∧ (∀ y', S.IsProj v y' → y' = y) ∧
      (∀ z : S.Z, Small 1 (y z - cK (a z))) ∧
      (∀ i : S.I₀, Small 1 (y i + ∑ z : S.Z, cK (a z) * (S.Y * S.A⁻¹).map cK z i)) := by
  obtain ⟨y, T, hp, hu, hT1, hT2, hz, hi⟩ := S.proj_exists hdet v
  have hnt : (tinv : HahnSeries ℤ LamK) * nuS = 1 := by rw [mul_comm]; exact nuS_mul_tinv
  -- `ν⁻¹ v_z - a_z = ν⁻¹ (v_z - ν a_z)`
  have hta : ∀ z : S.Z, Small 1 (tinv * v z - cK (a z)) := fun z => by
    have e : tinv * v z - cK (a z) = tinv * (v z - nuS * cK (a z)) := by
      rw [mul_sub, ← mul_assoc, hnt, one_mul]
    rw [e]; simpa using small_tinv.mul (hv z)
  have hvm : ∀ z : S.Z, Small (-1) (v z) := fun z => by
    have e : v z = (v z - nuS * cK (a z)) + nuS * cK (a z) := by ring
    rw [e]
    exact ((hv z).mono (by norm_num)).add (by simpa using small_nuS.mul (small_const (a z)))
  refine ⟨y, hp, hu, fun z => ?_, fun i => ?_⟩
  · rw [hz z]
    simp only [hv0, zero_mul, Finset.sum_const_zero, sub_zero]
    have e : ∑ z' : S.Z, v z' * T z' z - cK (a z)
        = ∑ z' : S.Z, v z' * (T z' z - if z' = z then tinv else 0)
          + (tinv * v z - cK (a z)) := by
      simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      ring
    rw [e]
    refine Small.add (Small.sum _ fun z' _ => ?_) (hta z)
    simpa using (hvm z').mul (hT2 z' z)
  · rw [hi i]
    simp only [hv0, zero_mul, Finset.sum_const_zero, zero_sub]
    have hW : (S.Y * S.A⁻¹).map cK = S.Y.map cK * (S.A⁻¹).map cK := Matrix.map_mul
    have e1 : ∀ z : S.Z, (T * S.Y.map cK * (S.A⁻¹).map cK) z i
        = ∑ m : S.Z, T z m * (S.Y * S.A⁻¹).map cK m i := by
      intro z
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      simp only [hW]
    have e : -∑ z : S.Z, v z * (T * S.Y.map cK * (S.A⁻¹).map cK) z i
        + ∑ z : S.Z, cK (a z) * (S.Y * S.A⁻¹).map cK z i
        = -(∑ z : S.Z, v z * ∑ m : S.Z, (T z m - if z = m then tinv else 0)
            * (S.Y * S.A⁻¹).map cK m i)
          - ∑ z : S.Z, (tinv * v z - cK (a z)) * (S.Y * S.A⁻¹).map cK z i := by
      simp only [e1, sub_mul, Finset.sum_sub_distrib, mul_sub, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
      have : ∀ z : S.Z, v z * (tinv * (S.Y * S.A⁻¹).map cK z i)
          = tinv * v z * (S.Y * S.A⁻¹).map cK z i := fun z => by ring
      simp only [this]
      ring
    rw [e]
    refine Small.sub (Small.neg (Small.sum _ fun z _ => ?_)) (Small.sum _ fun z _ => ?_)
    · have := (hvm z).mul (Small.sum Finset.univ fun m _ =>
        (hT2 z m).mul (small_const ((S.Y * S.A⁻¹) m i)))
      simpa using this
    · simpa using (hta z).mul (small_const ((S.Y * S.A⁻¹) z i))

/-- The full residual of the cap vector `(ℓ_c = 1, y)` at the column `j`: the top row contributes
`h_{c-j}`, with `h_0 = ν` at the column `c` itself. -/
noncomputable def fullResidual (c : ℤ) (y : ℤ → HahnSeries ℤ LamK) (j : ℤ) : HahnSeries ℤ LamK :=
  hnu (c - j) + ∑ i ∈ S.I₀ ∪ S.Z, y i * hnu (i - j)

theorem fullResidual_of_ne {c j : ℤ} (y : ℤ → HahnSeries ℤ LamK) (h : j ≠ c) :
    S.fullResidual c y j = S.capResidual c y j := by
  unfold fullResidual capResidual
  rw [hnu_of_ne (by omega)]

/-- At the column `c` the full residual is `ν`: every cap row lies below `c`. -/
theorem fullResidual_self {c : ℤ} (y : ℤ → HahnSeries ℤ LamK) (hlt : ∀ i ∈ S.I₀ ∪ S.Z, i < c) :
    S.fullResidual c y c = nuS := by
  unfold fullResidual
  rw [sub_self, hnu_zero, Finset.sum_eq_zero fun i hi => by rw [hnu_of_neg (by
    have := hlt i hi; omega), mul_zero], add_zero]

/-- **`lem:boolean`, upper end, vacancy absent.**  Let the return setup `R` have its core columns
among the cap columns, every unit outside the cap columns off the cap rows, and the top `c` not a
return column.  The return projection of the full cap residual, divided by the cap series `l`,
tends to `0`. -/
theorem upper_boolean_absent (hdet : S.A.det ≠ 0) (c : ℤ)
    (hlt : ∀ i ∈ S.I₀ ∪ S.Z, i < c) (R : ProjSetup) (hRdet : R.A.det ≠ 0)
    (hcore : ∀ k : R.I₀, (R.e k : ℤ) ∈ S.C₀ ∪ S.Z)
    (hvac : ∀ z : R.Z, (z : ℤ) ∉ S.C₀ ∪ S.Z → (z : ℤ) ∉ S.I₀ ∪ S.Z)
    (hc : c ∉ R.C₀ ∪ R.Z) :
    ∃ y : ℤ → HahnSeries ℤ LamK, S.IsProj (capRhs c) y ∧
      ∃ yR : ℤ → HahnSeries ℤ LamK, R.IsProj (S.fullResidual c y) yR ∧
        ∀ T : PowerSeries (HahnSeries ℤ LamK), T * S.capL c y = R.numer c yR →
          BooleanLimit T := by
  obtain ⟨y, hp, yR, hpR, hT⟩ := S.upper_first_response_gen hdet c hlt R hRdet hcore hvac
  have hres : ∀ j ∈ R.C₀ ∪ R.Z, S.fullResidual c y j = S.capResidual c y j := fun j hj =>
    S.fullResidual_of_ne y (fun h => hc (h ▸ hj))
  refine ⟨y, hp, yR, ⟨hpR.1, fun j hj => (hpR.2 j hj).trans (hres j hj).symm⟩, fun T hTl => ?_⟩
  refine ⟨0, Or.inl rfl, ?_⟩
  set X := PowerSeries.C tinv * PowerSeries.map cK
      (R.phiSum c (fun u : R.Z => if (u : ℤ) ∈ S.C₀ ∪ S.Z then 0 else S.capG c u)
        * (S.capLInf c)⁻¹) with hX
  have h2 : SmallPS 2 (T - X) := hT T hTl
  have hC : SmallPS 1 (PowerSeries.C (tinv : HahnSeries ℤ LamK)) := fun k => by
    rw [PowerSeries.coeff_C]
    split_ifs
    · exact small_tinv
    · exact Small.zero 1
  have hN : SmallPS 1 X := by
    have := hC.mul (smallPS_map 0 (R.phiSum c (fun u : R.Z =>
      if (u : ℤ) ∈ S.C₀ ∪ S.Z then 0 else S.capG c u) * (S.capLInf c)⁻¹))
    rwa [add_zero] at this
  have h1 := (h2.mono (by norm_num : (1 : ℤ) ≤ 2)).add hN
  rw [sub_add_cancel] at h1
  rw [map_zero, map_zero, sub_zero]
  exact h1

/-- The limit numerator of the return setup over the core of the cap, with the single forcing `1`
at the top unit `c`, is the limiting cap series `l_∞`. -/
theorem phiSum_top_eq_capLInf (c : ℤ) (ZR : Finset ℤ) (hIZ : Disjoint S.I₀ ZR)
    (hCZ : Disjoint S.C₀ ZR) (hcZ : c ∈ ZR) :
    (S.retSetup ZR hIZ hCZ).phiSum c (fun u => if (u : ℤ) = c then 1 else 0) = S.capLInf c := by
  unfold phiSum capLInf
  have h1 : ∑ z : (S.retSetup ZR hIZ hCZ).Z, PowerSeries.monomial (c - (z : ℤ)).toNat
      (if (z : ℤ) = c then (1 : LamK) else 0) = 1 := by
    rw [Finset.sum_eq_single (⟨c, hcZ⟩ : (S.retSetup ZR hIZ hCZ).Z)]
    · simp
    · intro b _ hb
      have : (b : ℤ) ≠ c := fun h => hb (Subtype.ext h)
      simp [this]
    · simp
  have h2 : ∀ i : S.I₀, (∑ z : (S.retSetup ZR hIZ hCZ).Z, (if (z : ℤ) = c then (1 : LamK) else 0) *
      ((S.retSetup ZR hIZ hCZ).Y * (S.retSetup ZR hIZ hCZ).A⁻¹) z i) = -S.capLim c i := by
    intro i
    rw [Finset.sum_eq_single (⟨c, hcZ⟩ : (S.retSetup ZR hIZ hCZ).Z)]
    · rw [if_pos rfl, one_mul]
      simp only [capLim, dif_pos i.2, neg_neg]
      rfl
    · intro b _ hb
      have : (b : ℤ) ≠ c := fun h => hb (Subtype.ext h)
      simp [this]
    · simp
  have h3 : ∑ z : S.Z, PowerSeries.monomial (c - (z : ℤ)).toNat (S.capLim c z) = 0 := by
    refine Finset.sum_eq_zero fun z _ => ?_
    have : (z : ℤ) ∉ S.I₀ := fun h => Finset.disjoint_left.mp S.hIZ h z.2
    simp [capLim, this]
  rw [h1, h3, add_zero]
  change 1 - ∑ i : S.I₀, _ = _
  simp_rw [h2]
  simp [sub_eq_add_neg]

/-- **`lem:boolean`, upper end, vacancy present.**  Let the return setup `R` share the core of the
cap and carry the top `c` as a unit, with its other units either cap columns or off the cap rows.
The return projection of the full cap residual reconstructs the cap vector, and divided by the cap
series `l` it tends to `1`. -/
theorem upper_boolean_present (hdet : S.A.det ≠ 0) (c : ℤ)
    (hlt : ∀ i ∈ S.I₀ ∪ S.Z, i < c) (hcC : c ∉ S.C₀) (ZR : Finset ℤ) (hIZ : Disjoint S.I₀ ZR)
    (hCZ : Disjoint S.C₀ ZR) (hcZ : c ∈ ZR)
    (hvac : ∀ z ∈ ZR, z ≠ c → z ∉ S.C₀ ∪ S.Z → z ∉ S.I₀ ∪ S.Z) :
    ∃ y : ℤ → HahnSeries ℤ LamK, S.IsProj (capRhs c) y ∧
      ∃ yR : ℤ → HahnSeries ℤ LamK, (S.retSetup ZR hIZ hCZ).IsProj (S.fullResidual c y) yR ∧
        ∀ T : PowerSeries (HahnSeries ℤ LamK),
          T * S.capL c y = (S.retSetup ZR hIZ hCZ).numer c yR → BooleanLimit T := by
  set R := S.retSetup ZR hIZ hCZ with hR
  obtain ⟨y, hp, hu, hlim⟩ := S.capVector_limit hdet c
  have hRdet : R.A.det ≠ 0 := hdet
  set a : R.Z → LamK := fun u => if (u : ℤ) = c then 1 else 0 with ha
  have hv0 : ∀ k : R.I₀, S.fullResidual c y (R.e k) = 0 := by
    intro k
    have hk : (R.e k : ℤ) ∈ S.C₀ ∪ S.Z := Finset.mem_union_left _ (S.e k).2
    have hne : (R.e k : ℤ) ≠ c := fun h => hcC (h ▸ (S.e k).2)
    rw [S.fullResidual_of_ne y hne]
    exact S.capResidual_zero hp hk
  have hv : ∀ z : R.Z, Small 0 (S.fullResidual c y z - nuS * cK (a z)) := by
    intro z
    by_cases hzc : (z : ℤ) = c
    · rw [hzc, S.fullResidual_self y hlt]
      simp [a, hzc, Small.zero]
    · have ha0 : a z = 0 := by simp [a, hzc]
      rw [ha0, map_zero, mul_zero, sub_zero, S.fullResidual_of_ne y hzc]
      by_cases hz : (z : ℤ) ∈ S.C₀ ∪ S.Z
      · rw [S.capResidual_zero hp hz]; exact Small.zero 0
      · have h := S.capResidual_G hlim (hvac z z.2 hzc hz)
        have e : S.capResidual c y z
            = (S.capResidual c y z - cK (S.capG c z)) + cK (S.capG c z) := by ring
        rw [e]; exact (h.mono (by norm_num)).add (small_const _)
  obtain ⟨yR, hpR, -, hz, hi⟩ := R.proj_zeroth_order hRdet (S.fullResidual c y) a hv0 hv
  refine ⟨y, hp, yR, hpR, fun T hT => ⟨1, Or.inr rfl, ?_⟩⟩
  -- the numerator tends to `φ(a) = l_∞`
  have hx : SmallPS 1 (R.numer c yR - PowerSeries.map cK (R.phiSum c a)) := by
    have e : R.numer c yR - PowerSeries.map cK (R.phiSum c a)
        = ∑ i : R.I₀, PowerSeries.monomial (c - (i : ℤ)).toNat
            (yR i + ∑ z : R.Z, cK (a z) * (R.Y * R.A⁻¹).map cK z i)
          + ∑ z : R.Z, PowerSeries.monomial (c - (z : ℤ)).toNat (yR z - cK (a z)) := by
      unfold numer phiSum
      simp only [map_sub, map_add, map_sum, map_monomial_cK, map_mul, Matrix.map_apply,
        Finset.sum_add_distrib, Finset.sum_sub_distrib]
      abel
    rw [e]
    exact (smallPS_sum _ fun i _ => smallPS_monomial _ (hi i)).add
      (smallPS_sum _ fun z _ => smallPS_monomial _ (hz z))
  have hphi : R.phiSum c a = S.capLInf c := S.phiSum_top_eq_capLInf c ZR hIZ hCZ hcZ
  rw [hphi] at hx
  have hq := zeroth_order_quotient (S.capL_const y hlt) (S.capLInf_const hlt) (S.capL_close hlim)
    hx hT
  have hcne : PowerSeries.constantCoeff (S.capLInf c) ≠ 0 := by
    rw [S.capLInf_const hlt]; exact one_ne_zero
  rw [PowerSeries.mul_inv_cancel _ hcne, map_one] at hq
  simpa [map_one] using hq

end ProjSetup

end SkewRibbonPeriod.Response
