-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/BooleanLimitApprox.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/BooleanLimitApprox.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/BooleanLimitApprox.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Response.WeightedCore
import SkewRibbonPeriod.Response.Boolean

/-!
# A projection is determined up to `O(ν⁻¹)` by an approximate solution

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `lem:boolean`).

If a vector `yt` supported on the rows of a return setup `R` solves the return system against `v` up
to a defect that is `O(ν⁻¹)` on the core columns and `O(1)` on the units, then the projection of `v`
is `yt + O(ν⁻¹)` (`proj_of_approx`).  Every limit of `lem:boolean` is an instance: the candidate `yt`
is the cap vector (or its index-weighted form) restricted to the rows of `R`.

**Differs from the paper's route.**  The paper expands the projection through the block inverse in
each of the reference-core cases; here the cases differ only in which rows of the cap lie outside
`R`, and the defect of the restricted cap vector is read off directly.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open PowerSeries HahnSeries

theorem small_hnu (z : ℤ) : Small (-1) (hnu z) := by
  by_cases h : z = 0
  · rw [h, hnu_zero]; exact small_nuS
  · rw [hnu_of_ne h]; exact (small_const (hK z)).mono (by norm_num)

namespace ProjSetup

variable (R : ProjSetup)

/-- The return system evaluated on a vector. -/
noncomputable def sysVec (yt : ℤ → HahnSeries ℤ LamK) (j : ℤ) : HahnSeries ℤ LamK :=
  ∑ i ∈ R.I₀ ∪ R.Z, yt i * hnu (i - j)

/-- **A projection is an approximate solution plus `O(ν⁻¹)`.** -/
theorem proj_of_approx (hdet : R.A.det ≠ 0) (v yt : ℤ → HahnSeries ℤ LamK)
    (hsupp : ∀ i, i ∉ R.I₀ ∪ R.Z → yt i = 0)
    (hcore : ∀ k : R.I₀, Small 1 (v (R.e k) - R.sysVec yt (R.e k)))
    (hunit : ∀ z : R.Z, Small 0 (v z - R.sysVec yt z)) :
    ∀ yR, R.IsProj v yR → ∀ i : ℤ, Small 1 (yR i - yt i) := by
  intro yR hyR i
  obtain ⟨y0, hp0, hu0, hz0, hi0⟩ := R.proj_core_limit hdet (fun j => v j - R.sysVec yt j)
    (fun _ => 0) (fun k => by simpa using hcore k) hunit
  have hdiff : R.IsProj (fun j => v j - R.sysVec yt j) (fun i => yR i - yt i) := by
    refine ⟨fun i hi => by
      show yR i - yt i = 0
      rw [hyR.1 i hi, hsupp i hi, sub_zero], fun j hj => ?_⟩
    have := hyR.2 j hj
    simp only [sub_mul, Finset.sum_sub_distrib, this]
    rfl
  have heq : (fun i => yR i - yt i) = y0 := hu0 _ hdiff
  have hi : yR i - yt i = y0 i := congrFun heq i
  rw [hi]
  by_cases hI : i ∈ R.I₀
  · have := hi0 ⟨i, hI⟩
    simpa using this
  · by_cases hZ : i ∈ R.Z
    · exact hz0 ⟨i, hZ⟩
    · rw [hp0.1 i (fun h => by
        rcases Finset.mem_union.mp h with h | h
        exacts [hI h, hZ h])]
      exact Small.zero 1

end ProjSetup

end SkewRibbonPeriod.Response
