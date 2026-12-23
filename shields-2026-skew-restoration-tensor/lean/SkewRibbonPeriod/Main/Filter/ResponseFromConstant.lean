-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/Filter/ResponseFromConstant.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/Filter/ResponseFromConstant.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/Filter/ResponseFromConstant.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.Filter.ResponseEquation
import SkewRibbonPeriod.Main.FilterWindows.EndResponse

/-!
# The coefficient equation from the constant coefficient of the exact complementary response

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `prop:clocks`, `eq:complementary`) and section "Endpoint poles and outward
boundary defects" (`sec:poles`, `lem:first-response`, `thm:end-filter`).

`ResponseEq`, `ResponseEqUpper` and `ResponseEqLower` hold with remainder `r = 0` as soon as the
constant `z`-coefficient of the exact complementary response vanishes: `[z⁰] T_R + [z⁰] T_L = 0`
(`[z⁰] T_R = 0` when only one end is present), where `T_R`, `T_L` are the quotients of the return
numerators by the cap series of the source solutions on the cap windows.

* `ConstResponseUpper`, `ConstResponseLower`, `ConstResponseBoth`: that constant coefficient
  statement, quantified over the cap solutions and return solutions of the setups.
* `lower_phi_small`: `lem:first-response` on the reflected lower cap.
* `responseEqUpper_of_const`, `responseEqLower_of_const`, `responseEq_of_const`: the coefficient
  equations with `r = 0`.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open CapTemplate

/-- The constant `z`-coefficient of the exact response vanishes (one end alone): for the cap
solution `y` and its return solution `yR`, some quotient `T` of the return numerator by the cap
series has `[z⁰] T = 0`. -/
def ConstResponse (T : CapTemplate) (hA : T.ActiveUp) (hc : T.c ∈ T.I₀) (ZR : Finset ℤ)
    (hIZ : Disjoint T.I₀ ZR) (hCZ : Disjoint T.C₀ ZR) : Prop :=
  ∀ y yR : ℤ → HahnSeries ℤ LamK,
    (capSetup T hA hc).IsProj (ProjSetup.capRhs T.c) y →
    (coreSetup T ZR hIZ hCZ).IsProj ((capSetup T hA hc).capResidual T.c y) yR →
    ∃ TT : PowerSeries (HahnSeries ℤ LamK),
      TT * (capSetup T hA hc).capL T.c y = (coreSetup T ZR hIZ hCZ).numer T.c yR ∧
        PowerSeries.coeff 0 TT = 0

/-- **`[z⁰] φ = 0` from the constant coefficient of the exact response**, for the upper cap of a
row-kind template. -/
theorem phi_coeff_zero_of_const (T : CapTemplate) (hA : T.ActiveUp)
    (hrow : T.kind = .ordinaryRow) (hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u)
    (hc : T.c ∈ T.I₀) (ZR : Finset ℤ) (hIZ : Disjoint T.I₀ ZR) (hCZ : Disjoint T.C₀ ZR)
    (hZR : ∀ z ∈ ZR, z ∈ T.capCols ∨ z ∉ T.capRows) (h : ConstResponse T hA hc ZR hIZ hCZ) :
    PowerSeries.coeff 0 ((coreSetup T ZR hIZ hCZ).phiSum T.c
        (fun z => capCut (capSetup T hA hc) T.c (z : ℤ))) = 0 := by
  obtain ⟨y, yR, hy, hyR, hsmall⟩ := upper_phi_small T hA hrow hU hc ZR hIZ hCZ hZR
  obtain ⟨TT, hTT, h0⟩ := h y yR hy hyR
  have hS := hsmall TT hTT
  have hl : PowerSeries.constantCoeff (1 : PowerSeries LamK) = 1 := by simp
  have hzero : SmallPS 2 ((0 : PowerSeries (HahnSeries ℤ LamK)) - PowerSeries.C tinv *
      PowerSeries.map cK ((0 : PowerSeries LamK) * (1 : PowerSeries LamK)⁻¹)) := by
    intro k; simp [Small.zero]
  have := phi_coeff_zero_add (TR := TT) (TL := 0) (φR := (coreSetup T ZR hIZ hCZ).phiSum T.c
        (fun z => capCut (capSetup T hA hc) T.c (z : ℤ))) (φL := 0)
    (lR := (capSetup T hA hc).capLInf T.c) (lL := 1)
    ((capSetup T hA hc).capLInf_const (capSetup_rows_lt T hA hc)) hl hS hzero (by simp [h0])
  simpa using this

/-- **`ResponseEqUpper` from the constant coefficient of the exact response** (remainder `0`). -/
theorem responseEqUpper_of_const (T : CapTemplate) (hA : T.Active)
    (hrow : T.kind = .ordinaryRow) (hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u)
    (hc : T.c ∈ T.I₀) (ZR : Finset ℤ) (hIZ : Disjoint T.I₀ ZR) (hCZ : Disjoint T.C₀ ZR)
    (hZR : ∀ z ∈ ZR, z ∈ T.capCols ∨ z ∉ T.capRows) (h : ConstResponse T hA.up hc ZR hIZ hCZ) :
    ResponseEqUpper T hA hc ZR hIZ hCZ :=
  ⟨0, by rw [phi_coeff_zero_of_const T hA.up hrow hU hc ZR hIZ hCZ hZR h]; simp,
    fun s _ => by simp [lowerField]⟩

/-- The constant `z`-coefficients of the exact responses of the two ends sum to zero: some
quotients `T_R`, `T_L` of the return numerators by the cap series have
`[z⁰] T_R + [z⁰] T_L = 0`. -/
def ConstResponseBoth (T : CapTemplate) (hA : T.Active) (hc : T.c ∈ T.I₀)
    (hc' : T.reflectT.c ∈ T.reflectT.I₀) (ZR ZL : Finset ℤ) (hIZ : Disjoint T.I₀ ZR)
    (hCZ : Disjoint T.C₀ ZR) (hIZ' : Disjoint T.I₀ ZL) (hCZ' : Disjoint T.C₀ ZL) : Prop :=
  ∀ y yR yL yLR : ℤ → HahnSeries ℤ LamK,
    (capSetup T hA.up hc).IsProj (ProjSetup.capRhs T.c) y →
    (coreSetup T ZR hIZ hCZ).IsProj ((capSetup T hA.up hc).capResidual T.c y) yR →
    (capSetup T.reflectT (T.reflectT_activeUp hA) hc').IsProj (ProjSetup.capRhs T.reflectT.c) yL →
    (coreSetup T.reflectT (ZL.map (ProjSetup.refl T.c)) (Finset.disjoint_map _ |>.mpr hCZ')
        (Finset.disjoint_map _ |>.mpr hIZ')).IsProj
      ((capSetup T.reflectT (T.reflectT_activeUp hA) hc').capResidual T.reflectT.c yL) yLR →
    ∃ TR TL : PowerSeries (HahnSeries ℤ LamK),
      TR * (capSetup T hA.up hc).capL T.c y = (coreSetup T ZR hIZ hCZ).numer T.c yR ∧
      TL * (capSetup T.reflectT (T.reflectT_activeUp hA) hc').capL T.reflectT.c yL =
        (coreSetup T.reflectT (ZL.map (ProjSetup.refl T.c)) (Finset.disjoint_map _ |>.mpr hCZ')
          (Finset.disjoint_map _ |>.mpr hIZ')).numer T.reflectT.c yLR ∧
      PowerSeries.coeff 0 TR + PowerSeries.coeff 0 TL = 0

/-- **`ResponseEq` from the constant coefficient of the exact complementary response**
(remainder `0`), for a row-kind template with both ends. -/
theorem responseEq_of_const (T : CapTemplate) (hA : T.Active)
    (hrow : T.kind = .ordinaryRow) (hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u)
    (hU' : ∀ u, 0 ≤ u → u < T.reflectT.c → 1 ≤ T.reflectT.upperHeight u)
    (hc : T.c ∈ T.I₀) (hc' : T.reflectT.c ∈ T.reflectT.I₀) (ZR ZL : Finset ℤ)
    (hIZ : Disjoint T.I₀ ZR) (hCZ : Disjoint T.C₀ ZR) (hIZ' : Disjoint T.I₀ ZL)
    (hCZ' : Disjoint T.C₀ ZL) (hZR : ∀ z ∈ ZR, z ∈ T.capCols ∨ z ∉ T.capRows)
    (hZL : ∀ z ∈ ZL.map (ProjSetup.refl T.c),
      z ∈ T.reflectT.capCols ∨ z ∉ T.reflectT.capRows)
    (hrow' : T.reflectT.kind = .ordinaryRow)
    (h : ConstResponseBoth T hA hc hc' ZR ZL hIZ hCZ hIZ' hCZ') :
    ResponseEq T hA hc hc' ZR ZL hIZ hCZ hIZ' hCZ' := by
  obtain ⟨y, yR, hy, hyR, hsR⟩ := upper_phi_small T hA.up hrow hU hc ZR hIZ hCZ hZR
  obtain ⟨yL, yLR, hyL, hyLR, hsL⟩ := upper_phi_small T.reflectT (T.reflectT_activeUp hA) hrow' hU'
    hc' _ (Finset.disjoint_map _ |>.mpr hCZ') (Finset.disjoint_map _ |>.mpr hIZ') hZL
  obtain ⟨TR, TL, h1, h2, h0⟩ := h y yR yL yLR hy hyR hyL hyLR
  have := phi_coeff_zero_add
    ((capSetup T hA.up hc).capLInf_const (capSetup_rows_lt T hA.up hc))
    ((capSetup T.reflectT (T.reflectT_activeUp hA) hc').capLInf_const
      (capSetup_rows_lt T.reflectT (T.reflectT_activeUp hA) hc'))
    (hsR TR h1) (hsL TL h2) h0
  exact ⟨0, by rw [add_zero]; exact this, fun s s' _ _ => by simp [lowerField]⟩

end SkewRibbonPeriod.Response
