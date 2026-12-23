-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/TemplateReading.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/TemplateReading.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/TemplateReading.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.HighPair

/-!
# The return projections of a template are projections of the first-window readings

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `eq:base-residuals`, `eq:cap-high`).

For an actual template `T` of a connected `S` with the cap lists of `S`, the cap vector of either
end is the source solution (`leftCapVec`, `rightCapVec`), and its residual on a relative column
`0 ≤ j < c` is the reading `∑_{e ≤ c - j} h^ν_{c-j-e} L⁰_e` of the first-window coframe
(`capResidual_leftCap`, `capResidual_rightCap`).  Hence a projection of the cap residual over the
core setup of `T` is a projection of the reading vector `x ↦ readNu L⁰ (c - x)`, whenever every
relative column of the setup lies in `[0, c)`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor Response CapTemplate

section Reading

variable {S : Diagram}

/-- **Upper end.**  A projection of the cap residual of the upper cap solution is a projection of
the reading of the first-window left coframe. -/
theorem upper_isProj_reading (hS : IsConnectedSkew S) (T : CapTemplate) (hA : T.ActiveUp)
    (hc : T.c ∈ T.I₀) (hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u)
    (hrows : T.capRows = Ucap S T.c) (hcols : T.capCols = Cplus S T.c) (hcS : T.c ≤ span S)
    (a : ℤ) (hca : T.c < a) (ZR : Finset ℤ) (hIZ : Disjoint T.I₀ ZR) (hCZ : Disjoint T.C₀ ZR)
    (hrange : ∀ j ∈ T.C₀ ∪ ZR, 0 ≤ j ∧ j < T.c) (y yR : ℤ → HahnSeries ℤ LamK)
    (hy : (capSetup T hA hc).IsProj (ProjSetup.capRhs T.c) y)
    (hyR : (coreSetup T ZR hIZ hCZ).IsProj ((capSetup T hA hc).capResidual T.c y) yR) :
    (coreSetup T ZR hIZ hCZ).IsProj (fun x => readNu
      ((leftBase (srcRows S) (srcCols S) (span S : ℤ) a).map nuScaleK) (T.c - x)) yR := by
  have hdet := capSetup_det_ne_zero T hA hc hU
  obtain ⟨y0, -, hu, -⟩ := (capSetup T hA hc).capVector_limit hdet T.c
  have hy0 : y = leftCapVec S T.c :=
    (hu y hy).trans (hu _ (leftCapVec_isProj hS T hA hc hrows hcols hcS a hca)).symm
  subst hy0
  refine ⟨hyR.1, fun j hj => (hyR.2 j hj).trans ?_⟩
  obtain ⟨h0, h1⟩ := hrange j hj
  exact capResidual_leftCap hS T hA hc hrows hcS a hca h0 h1

/-- **Lower end.**  A projection of the cap residual of the reflected lower cap solution is a
projection of the reading of the first-window right coframe. -/
theorem lower_isProj_reading (hS : IsConnectedSkew S) (T : CapTemplate) (hA : T.reflectT.ActiveUp)
    (hc : T.reflectT.c ∈ T.reflectT.I₀)
    (hU : ∀ u, 0 ≤ u → u < T.reflectT.c → 1 ≤ T.reflectT.upperHeight u)
    (hcols : T.lowCapCols = Vcap S T.c) (hrows : T.lowCapRows = Iminus S T.c) (a : ℤ)
    (hca : T.c < a) (ZL : Finset ℤ) (hIZ : Disjoint T.reflectT.I₀ ZL)
    (hCZ : Disjoint T.reflectT.C₀ ZL) (hrange : ∀ j ∈ T.reflectT.C₀ ∪ ZL, 0 ≤ j ∧ j < T.c)
    (y yLR : ℤ → HahnSeries ℤ LamK)
    (hy : (capSetup T.reflectT hA hc).IsProj (ProjSetup.capRhs T.c) y)
    (hyR : (coreSetup T.reflectT ZL hIZ hCZ).IsProj
      ((capSetup T.reflectT hA hc).capResidual T.c y) yLR) :
    (coreSetup T.reflectT ZL hIZ hCZ).IsProj (fun x => readNu
      ((rightBase (srcRows S) (srcCols S) a).map nuScaleK) (T.c - x)) yLR := by
  have hdet := capSetup_det_ne_zero T.reflectT hA hc hU
  obtain ⟨y0, -, hu, -⟩ := (capSetup T.reflectT hA hc).capVector_limit hdet T.reflectT.c
  have hy0 : y = rightCapVec S T.c :=
    (hu y hy).trans (hu _ (rightCapVec_isProj hS T hA hc hcols hrows a hca)).symm
  subst hy0
  refine ⟨hyR.1, fun j hj => (hyR.2 j hj).trans ?_⟩
  obtain ⟨h0, h1⟩ := hrange j hj
  exact capResidual_rightCap hS T hA hc hcols a hca h0 h1

end Reading

end SkewRibbonPeriod
