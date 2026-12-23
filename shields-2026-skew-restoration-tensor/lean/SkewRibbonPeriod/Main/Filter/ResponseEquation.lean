-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/Filter/ResponseEquation.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/Filter/ResponseEquation.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/Filter/ResponseEquation.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.Filter.EndTemplate

/-!
# The coefficient of the complementary response

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `lem:first-response`; input of `thm:end-filter`: "the input to
`thm:end-filter` is the complementary response `T_R + T_L = 0`").

At finite `ν` the two cap responses `T_R = x_R / l` and `T_L = y_L / r` are power series over the
Laurent series in `ν⁻¹`.  By `lem:first-response` each is `ν⁻¹ φ / l_∞ + O(ν⁻²)`, with `φ` the
limiting numerator of its return setup.  If the complementary response `T_R + T_L = 0` holds, its
constant `z`-coefficient has vanishing `ν⁻¹` part, which is the equation
`[z⁰] φ_R + [z⁰] φ_L = 0` consumed by `end_filter_template`.

* `phi_coeff_zero_add`: the `[ν⁻¹][z⁰]` extraction for two series with a vanishing sum.
* `end_filter_of_complementary`: `thm:end-filter` for an actual cap template, with the coefficient
  equation produced from the exact complementary response of the two ends.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open Finset HahnSeries

/-- The constant coefficient of `φ * l⁻¹` is that of `φ` when `l` has unit constant term. -/
theorem coeff_zero_mul_inv {φ l : PowerSeries LamK} (hl : PowerSeries.constantCoeff l = 1) :
    PowerSeries.coeff 0 (φ * l⁻¹) = PowerSeries.coeff 0 φ := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_inv, hl]
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- The `ν⁻¹` coefficient of the constant `z`-coefficient of `ν⁻¹ φ / l_∞ + O(ν⁻²)`. -/
theorem first_coeff_of_small {T : PowerSeries (HahnSeries ℤ LamK)} {φ l : PowerSeries LamK}
    (hl : PowerSeries.constantCoeff l = 1)
    (h : SmallPS 2 (T - PowerSeries.C tinv * PowerSeries.map cK (φ * l⁻¹))) :
    ∀ x : HahnSeries ℤ LamK, PowerSeries.coeff 0 T = x →
      Small 2 (x - tinv * cK (PowerSeries.coeff 0 φ)) := by
  intro x hx
  have h0 := h 0
  rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, coeff_zero_mul_inv hl, hx]
    at h0
  exact h0

theorem coeff_tinv_mul_cK (a : LamK) :
    (tinv * cK a : HahnSeries ℤ LamK).coeff 1 = a := by
  unfold tinv cK
  rw [HahnSeries.coeff_single_mul]
  simp

/-- **The `[ν⁻¹]` coefficient of the complementary response.**  If `T_R + T_L = 0` through the
constant `z`-coefficient and each `T` is `ν⁻¹ φ / l_∞ + O(ν⁻²)`, then
`[z⁰] φ_R + [z⁰] φ_L = 0`. -/
theorem phi_coeff_zero_add {TR TL : PowerSeries (HahnSeries ℤ LamK)}
    {φR φL lR lL : PowerSeries LamK}
    (hR : PowerSeries.constantCoeff lR = 1) (hL : PowerSeries.constantCoeff lL = 1)
    (hTR : SmallPS 2 (TR - PowerSeries.C tinv * PowerSeries.map cK (φR * lR⁻¹)))
    (hTL : SmallPS 2 (TL - PowerSeries.C tinv * PowerSeries.map cK (φL * lL⁻¹)))
    (hsum : PowerSeries.coeff 0 TR + PowerSeries.coeff 0 TL = 0) :
    PowerSeries.coeff 0 φR + PowerSeries.coeff 0 φL = 0 := by
  have h1 := first_coeff_of_small hR hTR _ rfl
  have h2 := first_coeff_of_small hL hTL _ rfl
  have h3 : Small 2 (-(tinv * cK (PowerSeries.coeff 0 φR + PowerSeries.coeff 0 φL))) := by
    have := h1.add h2
    have e : PowerSeries.coeff 0 TR - tinv * cK (PowerSeries.coeff 0 φR) +
        (PowerSeries.coeff 0 TL - tinv * cK (PowerSeries.coeff 0 φL)) =
        -(tinv * cK (PowerSeries.coeff 0 φR + PowerSeries.coeff 0 φL)) := by
      rw [map_add]
      have : PowerSeries.coeff 0 TL = -PowerSeries.coeff 0 TR := eq_neg_of_add_eq_zero_right hsum
      rw [this]; ring
    rwa [e] at this
  have h4 := h3 1 (by norm_num)
  rw [HahnSeries.coeff_neg, coeff_tinv_mul_cK] at h4
  exact neg_eq_zero.mp h4


open CapTemplate in
/-- **`lem:first-response` on the upper cap of a row-kind template.**  The return projection of
the anchored cap residual on the core setup with return units `ZR` exists, and every quotient `T`
of its numerator by the cap series is `ν⁻¹ φ / l_∞ + O(ν⁻²)`, with `φ` the limiting numerator of
the forcing `capCut`.  The return units outside the cap columns are not cap rows. -/
theorem upper_phi_small (T : CapTemplate) (hA : T.ActiveUp) (hrow : T.kind = .ordinaryRow)
    (hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u) (hc : T.c ∈ T.I₀)
    (ZR : Finset ℤ) (hIZ : Disjoint T.I₀ ZR) (hCZ : Disjoint T.C₀ ZR)
    (hZR : ∀ z ∈ ZR, z ∈ T.capCols ∨ z ∉ T.capRows) :
    ∃ y yR : ℤ → HahnSeries ℤ LamK,
      (capSetup T hA hc).IsProj (ProjSetup.capRhs T.c) y ∧
      (coreSetup T ZR hIZ hCZ).IsProj ((capSetup T hA hc).capResidual T.c y) yR ∧
      ∀ TT : PowerSeries (HahnSeries ℤ LamK),
        TT * (capSetup T hA hc).capL T.c y = (coreSetup T ZR hIZ hCZ).numer T.c yR →
        SmallPS 2 (TT - PowerSeries.C tinv * PowerSeries.map cK
          ((coreSetup T ZR hIZ hCZ).phiSum T.c
            (fun z => capCut (capSetup T hA hc) T.c (z : ℤ)) *
            ((capSetup T hA hc).capLInf T.c)⁻¹)) := by
  have hdet := capSetup_det_ne_zero T hA hc hU
  have hRdet : (coreSetup T ZR hIZ hCZ).A.det ≠ 0 :=
    projA_det_ne_zero _ (coreSetup_e_mono T ZR hIZ hCZ)
      (coreSetup_e_le T (T.feas_core hA hU) ZR hIZ hCZ)
  have hcore : ∀ k : (coreSetup T ZR hIZ hCZ).I₀,
      ((coreSetup T ZR hIZ hCZ).e k : ℤ) ∈ (capSetup T hA hc).C₀ ∪ (capSetup T hA hc).Z := by
    intro k
    have h1 : ((coreSetup T ZR hIZ hCZ).e k : ℤ) ∈ T.capCols :=
      mem_capCols.mpr ⟨Or.inl ((coreSetup T ZR hIZ hCZ).e k).2, Or.inl hrow⟩
    rw [capCols_eq] at h1
    exact h1
  have hvac : ∀ z : (coreSetup T ZR hIZ hCZ).Z, (z : ℤ) ∉ (capSetup T hA hc).C₀ ∪
      (capSetup T hA hc).Z → (z : ℤ) ∉ (capSetup T hA hc).I₀ ∪ (capSetup T hA hc).Z := by
    intro z hz hz'
    have hz1 : (z : ℤ) ∉ T.capCols := by rw [capCols_eq]; exact hz
    have hz2 : (z : ℤ) ∈ T.capRows := by
      rcases Finset.mem_union.mp hz' with h | h
      · exact (mem_capCoreRows.mp h).2.1
      · exact unitSet_subset_rows h
    rcases hZR z z.2 with h | h
    · exact hz1 h
    · exact h hz2
  obtain ⟨y, hp, yR, hpR, hT⟩ := (capSetup T hA hc).upper_first_response_gen hdet T.c
    (capSetup_rows_lt T hA hc) _ hRdet hcore hvac
  exact ⟨y, yR, hp, hpR, hT⟩

end SkewRibbonPeriod.Response
