-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/BooleanLimitReading.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/BooleanLimitReading.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/BooleanLimitReading.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.BooleanLimitTemplate

/-!
# The weighted residual of the cap vector is the clocked reading at `λ = 0`

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `eq:base-residuals`, `eq:cap-high`).

For the connected source `S`, the weighted residual `u⁰(j) = ∑_i (i - j) ℓ_i h_{i-j}` of the cap
vector `leftCapVec S c` on a relative column `j ∈ [0, c)` is the reading
`∑_{e ≤ c - j} (c - j - e) h^ν_{c-j-e} L⁰_e` of the first-window left coframe (the clocked reading
at `λ = 0`), and likewise for the reflected lower cap against `R⁰`.  Hence a projection of the
`λ = 0` reading over the return window of the template is a projection of the weighted residual.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor Response CapTemplate

theorem cK_intCast (z : ℤ) : cK ((z : LamK)) = (z : HahnSeries ℤ LamK) := by
  simp [cK]

section Upper

variable {S : Diagram} (hS : IsConnectedSkew S)

include hS

/-- **The weighted cap residual of the left source solution is the clocked reading at
`λ = 0`.** -/
theorem weightedResidual_leftCap (T : CapTemplate) (hA : T.ActiveUp) (hc : T.c ∈ T.I₀)
    (hrows : T.capRows = Ucap S T.c) (hcS : T.c ≤ span S) (a : ℤ) (hca : T.c < a) {j : ℤ}
    (hj0 : 0 ≤ j) (hjc : j < T.c) :
    (capSetup T hA hc).weightedResidual T.c (leftCapVec S T.c) j =
      obsReadNu 0 ((leftBase (srcRows S) (srcCols S) (span S : ℤ) a).map nuScaleK) (T.c - j) := by
  unfold ProjSetup.weightedResidual
  rw [capSetup_rows_eq T hA hc hrows hcS, sum_Iplus_eq hS T.c, obsReadNu_zero_eq,
    readGen_leftBase (srcRows S) (srcCols S) (span S : ℤ) (fun z => ((z : ℤ) : HahnSeries ℤ LamK))
      (fun i => (srcRows_lt_span hS i).le) a (by omega : 0 ≤ T.c - j),
    hnu_of_ne (by omega : T.c - j ≠ 0), map_mul, cK_intCast]
  have key : ∑ i ∈ Finset.univ.filter (fun i => (span S : ℤ) - T.c ≤ srcRows S i),
        cK (((srcRows S i - ((span S : ℤ) - T.c) - j : ℤ) : LamK)) *
          (leftCapVec S T.c (srcRows S i - ((span S : ℤ) - T.c)) *
            hnu (srcRows S i - ((span S : ℤ) - T.c) - j)) =
      -∑ i ∈ Finset.univ.filter
        (fun i => (span S : ℤ) - a < srcRows S i ∧ (span S : ℤ) - srcRows S i ≤ T.c - j),
        (((T.c - j - ((span S : ℤ) - srcRows S i) : ℤ) : HahnSeries ℤ LamK) *
          hnu (T.c - j - ((span S : ℤ) - srcRows S i))) *
          nuScaleK (srcV (srcRows S) (srcCols S) (span S : ℤ) i) := by
    rw [← Finset.sum_neg_distrib]
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter
        (fun i => (span S : ℤ) - a < srcRows S i ∧ (span S : ℤ) - srcRows S i ≤ T.c - j))]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := (Finset.mem_filter.mp hi).2
      rw [leftCapVec_of_row hS T.c i (by omega), cK_intCast,
        show srcRows S i - ((span S : ℤ) - T.c) - j =
          T.c - j - ((span S : ℤ) - srcRows S i) by ring]
      ring
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      omega
    · intro i hi hn
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_le] at hi hn
      rw [leftCapVec_of_row hS T.c i hi, hnu_of_neg (by have := hn (by omega); omega)]
      ring
  rw [key]
  ring

end Upper

section Lower

variable {S : Diagram} (hS : IsConnectedSkew S)

include hS

/-- **The weighted cap residual of the right source solution is the clocked reading at `λ = 0`.** -/
theorem weightedResidual_rightCap (T : CapTemplate) (hA : T.reflectT.ActiveUp)
    (hc : T.reflectT.c ∈ T.reflectT.I₀) (hcols : T.lowCapCols = Vcap S T.c) (a : ℤ)
    (hca : T.c < a) {j : ℤ} (hj0 : 0 ≤ j) (hjc : j < T.c) :
    (capSetup T.reflectT hA hc).weightedResidual T.c (rightCapVec S T.c) j =
      obsReadNu 0 ((rightBase (srcRows S) (srcCols S) a).map nuScaleK) (T.c - j) := by
  unfold ProjSetup.weightedResidual
  have hcc : T.reflectT.c = T.c := rfl
  rw [capSetup_rows_eq_reflect T hA hc hcols, sum_Cminus_eq hS T.c, obsReadNu_zero_eq,
    readGen_rightBase (srcRows S) (srcCols S) (fun z => ((z : ℤ) : HahnSeries ℤ LamK))
      (fun j => (srcCols_pos hS j).trans' (by norm_num)) a (by omega : 0 ≤ T.c - j),
    hnu_of_ne (by omega : T.c - j ≠ 0), map_mul, cK_intCast]
  have key : ∑ i ∈ Finset.univ.filter (fun i => srcCols S i ≤ T.c),
        cK (((T.c - srcCols S i - j : ℤ) : LamK)) *
          (rightCapVec S T.c (T.c - srcCols S i) * hnu (T.c - srcCols S i - j)) =
      -∑ i ∈ Finset.univ.filter (fun i => srcCols S i < a ∧ srcCols S i ≤ T.c - j),
        (((T.c - j - srcCols S i : ℤ) : HahnSeries ℤ LamK) * hnu (T.c - j - srcCols S i)) *
          nuScaleK (srcU (srcRows S) (srcCols S) i) := by
    rw [← Finset.sum_neg_distrib]
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter
        (fun i => srcCols S i < a ∧ srcCols S i ≤ T.c - j))]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := (Finset.mem_filter.mp hi).2
      rw [rightCapVec_of_col hS T.c i (by omega), cK_intCast,
        show T.c - srcCols S i - j = T.c - j - srcCols S i by ring]
      ring
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      omega
    · intro i hi hn
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_le] at hi hn
      rw [rightCapVec_of_col hS T.c i hi, hnu_of_neg (by have := hn (by omega); omega)]
      ring
  rw [key]
  ring

end Lower

end SkewRibbonPeriod
