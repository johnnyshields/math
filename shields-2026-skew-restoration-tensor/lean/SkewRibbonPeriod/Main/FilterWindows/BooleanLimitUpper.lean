-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/BooleanLimitUpper.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/BooleanLimitUpper.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/BooleanLimitUpper.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.BooleanLimitApprox

/-!
# The Boolean limit and the weighted limit of an upper cap, by the restricted cap vector

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `lem:boolean`).

Let `S` be a cap setup with cap vector `ℓ = (ℓ_c = 1, y)` and `R` a return setup whose core contains
the top row `c`, with `c` not a return column.  The restriction `ℓ|_R` of the cap vector to the rows
of `R` solves the return system against the cap residual up to the rows of `S` outside `R`
(`defect_unw`), and its index-weighted form `(i - σ) ℓ_i` solves it against the weighted residual up
to the same rows and the cap residual weighted by `σ - j` (`defect_w`).  So:

* `upper_one_limit` (`e_R = 1`): if the core rows of `S` all lie in `R` and a unit of `S` outside `R`
  is not a core column of `R`, the projection of the cap residual tends to `1` at the top row.
* `upper_weighted_top` (`x_R⁰ → c - σ`): if a core row of `S` outside `R` is the anchor `σ`, a unit
  of `S` outside `R` that is a core column of `R` is `σ`, every core column of `R` is a cap column or
  `σ`, and a unit of `R` that is a core row of `S` is `σ`, the projection of the weighted residual
  tends to `c - σ` at the top row.

**Differs from the paper's route.**  The paper treats the vacancy-present, vacancy-absent and
core-anchor cases by separate block-inverse expansions; here the same restricted vector serves all
of them, and the weight `i - σ` vanishes at the one row that may be missing.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open PowerSeries HahnSeries

namespace ProjSetup

variable (S R : ProjSetup)

/-- The candidate solution: the cap vector restricted to the rows of `R`, with the top row `c`
carrying `ε c`. -/
noncomputable def candVec (c : ℤ) (ε y : ℤ → HahnSeries ℤ LamK) (i : ℤ) : HahnSeries ℤ LamK :=
  if i = c then ε c else if i ∈ R.I₀ ∪ R.Z then ε i * y i else 0

variable {S R}

theorem sysVec_cand {c : ℤ} (hc : c ∈ R.I₀ ∪ R.Z) (hcS : c ∉ S.I₀ ∪ S.Z)
    (y : ℤ → HahnSeries ℤ LamK) (hy : ∀ i, i ∉ S.I₀ ∪ S.Z → y i = 0)
    (ε : ℤ → HahnSeries ℤ LamK) (j : ℤ) :
    R.sysVec (R.candVec c ε y) j = ε c * hnu (c - j) +
      ∑ i ∈ (S.I₀ ∪ S.Z) ∩ (R.I₀ ∪ R.Z), ε i * (y i * hnu (i - j)) := by
  classical
  have hcR : c ∈ R.I₀ ∪ R.Z := hc
  unfold sysVec
  rw [← Finset.add_sum_erase _ _ hcR]
  have h1 : R.candVec c ε y c = ε c := by simp [candVec]
  rw [h1]
  congr 1
  have h2 : ∑ i ∈ (R.I₀ ∪ R.Z).erase c, R.candVec c ε y i * hnu (i - j) =
      ∑ i ∈ (R.I₀ ∪ R.Z).erase c, ε i * (y i * hnu (i - j)) :=
    Finset.sum_congr rfl fun i hi => by
      have hic := Finset.ne_of_mem_erase hi
      have hiR := Finset.mem_of_mem_erase hi
      simp [candVec, hic, hiR, mul_assoc]
  rw [h2, Finset.sum_erase _ (by rw [hy c hcS]; simp)]
  rw [← Finset.sum_inter_add_sum_sdiff (R.I₀ ∪ R.Z) (S.I₀ ∪ S.Z), Finset.inter_comm]
  have : ∑ i ∈ (R.I₀ ∪ R.Z) \ (S.I₀ ∪ S.Z), ε i * (y i * hnu (i - j)) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [hy i (Finset.mem_sdiff.mp hi).2]; simp
  rw [this, add_zero]

theorem sum_split (f : ℤ → HahnSeries ℤ LamK) :
    ∑ i ∈ S.I₀ ∪ S.Z, f i =
      ∑ i ∈ (S.I₀ ∪ S.Z) ∩ (R.I₀ ∪ R.Z), f i + ∑ i ∈ (S.I₀ ∪ S.Z) \ (R.I₀ ∪ R.Z), f i :=
  (Finset.sum_inter_add_sum_sdiff _ _ f).symm

/-- The defect of the restricted cap vector against the full residual. -/
theorem defect_unw {c : ℤ} (hc : c ∈ R.I₀ ∪ R.Z) (hcS : c ∉ S.I₀ ∪ S.Z)
    (y : ℤ → HahnSeries ℤ LamK) (hy : ∀ i, i ∉ S.I₀ ∪ S.Z → y i = 0) (j : ℤ) :
    S.fullResidual c y j - R.sysVec (R.candVec c (fun _ => 1) y) j =
      ∑ i ∈ (S.I₀ ∪ S.Z) \ (R.I₀ ∪ R.Z), y i * hnu (i - j) := by
  rw [sysVec_cand hc hcS y hy, fullResidual, sum_split (S := S) (R := R)]
  simp only [one_mul]
  ring

/-- The defect of the weighted restricted cap vector against the weighted residual. -/
theorem defect_w {c : ℤ} (σ : ℤ) (hc : c ∈ R.I₀ ∪ R.Z) (hcS : c ∉ S.I₀ ∪ S.Z)
    (y : ℤ → HahnSeries ℤ LamK) (hy : ∀ i, i ∉ S.I₀ ∪ S.Z → y i = 0) {j : ℤ} (hj : j ≠ c ∨ σ = c) :
    S.weightedResidual c y j -
        R.sysVec (R.candVec c (fun i => cK (((i - σ : ℤ) : LamK))) y) j =
      cK (((σ - j : ℤ) : LamK)) * S.capResidual c y j +
        ∑ i ∈ (S.I₀ ∪ S.Z) \ (R.I₀ ∪ R.Z), cK (((i - σ : ℤ) : LamK)) * (y i * hnu (i - j)) := by
  have ht : cK (((c - σ : ℤ) : LamK)) * hnu (c - j) =
      cK (((c - σ : ℤ) : LamK)) * cK (hK (c - j)) := by
    rcases hj with hj | rfl
    · rw [hnu_of_ne (sub_ne_zero.mpr hj.symm)]
    · simp
  rw [sysVec_cand hc hcS y hy, capResidual, weightedResidual,
    sum_split (S := S) (R := R), sum_split (S := S) (R := R), ht]
  have hs : ∀ t : Finset ℤ, ∑ i ∈ t, cK (((i - j : ℤ) : LamK)) * (y i * hnu (i - j)) =
      cK (((σ - j : ℤ) : LamK)) * ∑ i ∈ t, y i * hnu (i - j) +
        ∑ i ∈ t, cK (((i - σ : ℤ) : LamK)) * (y i * hnu (i - j)) := fun t => by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_mul, ← map_add]
    congr 2
    push_cast; ring
  have e0 : cK ((((c - j : ℤ) : LamK)) * hK (c - j)) =
      (cK (((σ - j : ℤ) : LamK)) + cK (((c - σ : ℤ) : LamK))) * cK (hK (c - j)) := by
    rw [← map_add, ← map_mul]
    congr 2
    push_cast; ring
  rw [hs, hs, e0]
  simp only [Finset.mul_sum, add_mul, mul_add, Finset.sum_add_distrib]
  ring

variable (S)

theorem small_cap_unit (hdet : S.A.det ≠ 0) (c : ℤ) {y : ℤ → HahnSeries ℤ LamK}
    (hy : S.IsProj (capRhs c) y) {i : ℤ} (hi : i ∈ S.Z) : Small 1 (y i) := by
  obtain ⟨y0, hp0, hu0, hlim⟩ := S.capVector_limit hdet c
  have := hlim i (Finset.mem_union_right _ hi)
  have hn : i ∉ S.I₀ := fun h => Finset.disjoint_left.mp S.hIZ h hi
  rw [← hu0 y hy] at this
  simpa [capLim, hn] using this

variable {S}

/-- **`e_R = 1`.**  The projection of the cap residual onto a return setup containing every core
row of the cap tends to `1` at the top row. -/
theorem upper_one_limit (hdet : S.A.det ≠ 0) (c : ℤ) (hlt : ∀ i ∈ S.I₀ ∪ S.Z, i < c)
    (hRdet : R.A.det ≠ 0) (hc : c ∈ R.I₀ ∪ R.Z)
    (hU1 : ∀ i ∈ S.I₀, i ∈ R.I₀ ∪ R.Z)
    (hU2 : ∀ i ∈ S.Z, i ∉ R.I₀ ∪ R.Z → i ∉ R.C₀)
    {y : ℤ → HahnSeries ℤ LamK} (hy : S.IsProj (capRhs c) y) {yR : ℤ → HahnSeries ℤ LamK}
    (hyR : R.IsProj (S.fullResidual c y) yR) : Small 1 (yR c - 1) := by
  have hcS : c ∉ S.I₀ ∪ S.Z := fun h => lt_irrefl _ (hlt c h)
  have hy0 : ∀ i, i ∉ S.I₀ ∪ S.Z → y i = 0 := hy.1
  have key := R.proj_of_approx hRdet (S.fullResidual c y) (R.candVec c (fun _ => 1) y)
    (fun i hi => by
      have : i ≠ c := fun h => hi (h ▸ hc)
      simp [candVec, this, hi])
    (fun k => by
      rw [defect_unw hc hcS y hy0]
      refine Small.sum _ fun i hi => ?_
      have hi' := Finset.mem_sdiff.mp hi
      have hiZ : i ∈ S.Z := by
        rcases Finset.mem_union.mp hi'.1 with h | h
        · exact absurd (hU1 i h) hi'.2
        · exact h
      have hne : i - (R.e k : ℤ) ≠ 0 := fun h => hU2 i hiZ hi'.2 (by
        have : i = (R.e k : ℤ) := by omega
        exact this ▸ (R.e k).2)
      rw [hnu_of_ne hne]
      simpa using (small_cap_unit S hdet c hy hiZ).mul (small_const (hK (i - (R.e k : ℤ))))
        )
    (fun z => by
      rw [defect_unw hc hcS y hy0]
      refine Small.sum _ fun i hi => ?_
      have hi' := Finset.mem_sdiff.mp hi
      have hiZ : i ∈ S.Z := by
        rcases Finset.mem_union.mp hi'.1 with h | h
        · exact absurd (hU1 i h) hi'.2
        · exact h
      simpa using (small_cap_unit S hdet c hy hiZ).mul (small_hnu (i - (z : ℤ))))
    yR hyR c
  simpa [candVec] using key

theorem small_cap_row (hdet : S.A.det ≠ 0) (c : ℤ) {y : ℤ → HahnSeries ℤ LamK}
    (hy : S.IsProj (capRhs c) y) {i : ℤ} (hi : i ∈ S.I₀ ∪ S.Z) : Small 0 (y i) := by
  obtain ⟨y0, hp0, hu0, hlim⟩ := S.capVector_limit hdet c
  have := hlim i hi
  rw [← hu0 y hy] at this
  have e : y i = (y i - cK (S.capLim c i)) + cK (S.capLim c i) := by ring
  rw [e]
  exact (this.mono (by norm_num)).add (small_const _)

/-- The cap residual is `O(1)` at a column that is not a core row of the cap. -/
theorem small_cap_residual (hdet : S.A.det ≠ 0) (c : ℤ) {y : ℤ → HahnSeries ℤ LamK}
    (hy : S.IsProj (capRhs c) y) {j : ℤ} (hj : j ∉ S.I₀) : Small 0 (S.capResidual c y j) := by
  unfold capResidual
  refine (small_const _).add (Small.sum _ fun i hi => ?_)
  by_cases hiI : i ∈ S.I₀
  · have hne : i - j ≠ 0 := fun h => hj (by
      have : i = j := by omega
      exact this ▸ hiI)
    rw [hnu_of_ne hne]
    simpa using (small_cap_row hdet c hy hi).mul (small_const (hK (i - j)))
  · have hZ : i ∈ S.Z := (Finset.mem_union.mp hi).resolve_left hiI
    simpa using (small_cap_unit S hdet c hy hZ).mul (small_hnu (i - j))

/-- **`x_R⁰ → c - σ`.**  The projection of the weighted residual onto a return setup tends to
`c - σ` at the top row, when the rows of the cap outside the return setup are units or the anchor
`σ`. -/
theorem upper_weighted_top (hdet : S.A.det ≠ 0) (c : ℤ) (hlt : ∀ i ∈ S.I₀ ∪ S.Z, i < c) (σ : ℤ)
    (hRdet : R.A.det ≠ 0) (hc : c ∈ R.I₀ ∪ R.Z) (hcR : c ∈ R.C₀ ∪ R.Z → σ = c)
    (hW1 : ∀ i ∈ S.I₀, i ∉ R.I₀ ∪ R.Z → i = σ)
    (hW2 : ∀ i ∈ S.Z, i ∉ R.I₀ ∪ R.Z → i ∈ R.C₀ → i = σ)
    (hW3 : ∀ j ∈ R.C₀, j ∈ S.C₀ ∪ S.Z ∨ j = σ)
    (hW4 : ∀ z ∈ R.Z, z ∉ S.I₀ ∨ z = σ)
    {y : ℤ → HahnSeries ℤ LamK} (hy : S.IsProj (capRhs c) y) {yw : ℤ → HahnSeries ℤ LamK}
    (hyw : R.IsProj (S.weightedResidual c y) yw) :
    Small 1 (yw c - cK (((c - σ : ℤ) : LamK))) := by
  have hcS : c ∉ S.I₀ ∪ S.Z := fun h => lt_irrefl _ (hlt c h)
  have hy0 : ∀ i, i ∉ S.I₀ ∪ S.Z → y i = 0 := hy.1
  have hz0 : cK (((σ - σ : ℤ) : LamK)) = 0 := by simp
  have hsum_core : ∀ j ∈ R.C₀, Small 1 (∑ i ∈ (S.I₀ ∪ S.Z) \ (R.I₀ ∪ R.Z),
      cK (((i - σ : ℤ) : LamK)) * (y i * hnu (i - j))) := by
    intro j hj
    refine Small.sum _ fun i hi => ?_
    have hi' := Finset.mem_sdiff.mp hi
    by_cases hiσ : i = σ
    · rw [hiσ, hz0, zero_mul]; exact Small.zero 1
    · have hiZ : i ∈ S.Z := by
        rcases Finset.mem_union.mp hi'.1 with h | h
        · exact absurd (hW1 i h hi'.2) hiσ
        · exact h
      have hne : i - j ≠ 0 := fun h => hiσ (hW2 i hiZ hi'.2 (by
        have : i = j := by omega
        exact this ▸ hj))
      rw [hnu_of_ne hne]
      have := (small_const (((i - σ : ℤ) : LamK))).mul
        ((small_cap_unit S hdet c hy hiZ).mul (small_const (hK (i - j))))
      simpa using this
  have hsum_unit : ∀ j : ℤ, Small 0 (∑ i ∈ (S.I₀ ∪ S.Z) \ (R.I₀ ∪ R.Z),
      cK (((i - σ : ℤ) : LamK)) * (y i * hnu (i - j))) := by
    intro j
    refine Small.sum _ fun i hi => ?_
    have hi' := Finset.mem_sdiff.mp hi
    by_cases hiσ : i = σ
    · rw [hiσ, hz0, zero_mul]; exact Small.zero 0
    · have hiZ : i ∈ S.Z := by
        rcases Finset.mem_union.mp hi'.1 with h | h
        · exact absurd (hW1 i h hi'.2) hiσ
        · exact h
      have := (small_const (((i - σ : ℤ) : LamK))).mul
        ((small_cap_unit S hdet c hy hiZ).mul (small_hnu (i - j)))
      simpa using this
  have key := R.proj_of_approx hRdet (S.weightedResidual c y)
    (R.candVec c (fun i => cK (((i - σ : ℤ) : LamK))) y)
    (fun i hi => by
      have : i ≠ c := fun h => hi (h ▸ hc)
      simp [candVec, this, hi])
    (fun k => by
      have hj : (R.e k : ℤ) ≠ c ∨ σ = c := by
        by_cases h : (R.e k : ℤ) = c
        · exact Or.inr (hcR (h ▸ Finset.mem_union_left _ (R.e k).2))
        · exact Or.inl h
      rw [defect_w σ hc hcS y hy0 hj]
      refine Small.add ?_ (hsum_core _ (R.e k).2)
      rcases hW3 _ (R.e k).2 with h | h
      · rw [S.capResidual_zero hy h, mul_zero]; exact Small.zero 1
      · rw [h, hz0, zero_mul]; exact Small.zero 1)
    (fun z => by
      have hj : (z : ℤ) ≠ c ∨ σ = c := by
        by_cases h : (z : ℤ) = c
        · exact Or.inr (hcR (h ▸ Finset.mem_union_right _ z.2))
        · exact Or.inl h
      rw [defect_w σ hc hcS y hy0 hj]
      refine Small.add ?_ (hsum_unit _)
      rcases hW4 _ z.2 with h | h
      · simpa using (small_const (((σ - (z : ℤ) : ℤ) : LamK))).mul (small_cap_residual hdet c hy h)
      · rw [h, show ((σ - σ : ℤ) : LamK) = 0 by simp, map_zero, zero_mul]; exact Small.zero 0)
    yw hyw c
  simpa [candVec] using key

end ProjSetup

end SkewRibbonPeriod.Response
