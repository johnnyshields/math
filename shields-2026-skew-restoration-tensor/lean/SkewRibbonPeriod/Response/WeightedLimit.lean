-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Response/WeightedLimit.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Response/WeightedLimit.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Response/WeightedLimit.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Response.Boolean

/-!
# The weighted limit of the upper cap response

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `lem:boolean`, the weighted limit `x_R⁰ → (c - σ) l_∞ - Θ_z l_∞` in the
reference-core case `I₀ = J₀ ∖ {σ}`, `C₀ = K₀`, with the active row `σ` the top `c`).

The weighted residual of the cap vector `(ℓ_c = 1, y)` is `u⁰(j) = ∑_i (i - j) ℓ_i h_{i-j}`
(`weightedResidual`).  The equal-slot coefficient `i - j = 0` multiplies the only `ν`, so `u⁰` is
`O(1)` on every column.

* `proj_core_limit`: a residual `v` with `v(e k) → a_k` on the core columns and `v = O(1)` on the
  units has its projection `O(ν⁻¹)` on the units and `→ ∑_k a_k (A⁻¹)_{k i}` on the core rows.
* `upper_weighted_limit`: over a return setup with the core of the cap, the projection of `u⁰` tends
  to `(i - c) ℓ_{∞,i}` on the core rows and to `0` on the units, so the weighted numerator
  `x_R⁰ = ∑ y_i z^{c-i}` tends to `∑_{i ∈ I₀} (i - c) ℓ_{∞,i} z^{c-i}`, which is `-Θ_z l_∞`
  (`weightedLim`).

**Differs from the paper's route.**  The paper takes the limit of `u_L⁰(C₀) A₀⁻¹` and rewrites it
through `ℓ A₀ = f e_σᵗ`; here the limit of `u⁰` on a core column `j` is computed directly, and the
difference from `∑_i (i - c) ℓ_{∞,i} h_{i-j}` is `(c - j) G_j`, which vanishes since the limiting
forcing `G` is zero on the cap columns.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open PowerSeries HahnSeries

namespace ProjSetup

variable (S : ProjSetup)

/-- **Projection limit.**  If `v(e k) → a_k` on the core columns and `v = O(1)` on the units, the
projection of `v` exists uniquely, is `O(ν⁻¹)` on the units and tends to `∑_k a_k (A⁻¹)_{k i}`
on the core row `i`. -/
theorem proj_core_limit (hdet : S.A.det ≠ 0) (v : ℤ → HahnSeries ℤ LamK) (a : S.I₀ → LamK)
    (hva : ∀ k : S.I₀, Small 1 (v (S.e k) - cK (a k))) (hv : ∀ z : S.Z, Small 0 (v z)) :
    ∃ y : ℤ → HahnSeries ℤ LamK, S.IsProj v y ∧ (∀ y', S.IsProj v y' → y' = y) ∧
      (∀ z : S.Z, Small 1 (y z)) ∧
      ∀ i : S.I₀, Small 1 (y i - cK (∑ k : S.I₀, a k * S.A⁻¹ k i)) := by
  obtain ⟨y, T, hp, hu, hT1, hT2, hz, hi⟩ := S.proj_exists hdet v
  have hTm : SmallMat 1 T := hT1
  have hA : SmallMat 0 ((S.A⁻¹).map cK) := smallMat_map_cK _
  have hX : SmallMat 0 (S.X.map cK) := smallMat_map_cK _
  have hY : SmallMat 0 (S.Y.map cK) := smallMat_map_cK _
  have m1 : SmallMat 1 ((S.A⁻¹).map cK * S.X.map cK * T) := by
    simpa using (hA.mul hX).mul hTm
  have m2 : SmallMat 1 ((S.A⁻¹).map cK * S.X.map cK * T * S.Y.map cK * (S.A⁻¹).map cK) := by
    simpa using (((hA.mul hX).mul hTm).mul hY).mul hA
  have m3 : SmallMat 1 (T * S.Y.map cK * (S.A⁻¹).map cK) := by
    simpa using (hTm.mul hY).mul hA
  have hvk : ∀ k : S.I₀, Small 0 (v (S.e k)) := fun k => by
    have e : v (S.e k) = (v (S.e k) - cK (a k)) + cK (a k) := by ring
    rw [e]; exact ((hva k).mono (by norm_num)).add (small_const _)
  refine ⟨y, hp, hu, fun z => ?_, fun i => ?_⟩
  · rw [hz z]
    refine Small.sub (Small.sum _ fun z' _ => ?_) (Small.sum _ fun k _ => ?_)
    · simpa using (hv z').mul (hT1 z' z)
    · simpa using (hvk k).mul (m1 k z)
  · rw [hi i]
    have e : ∑ k : S.I₀, v (S.e k) * ((S.A⁻¹).map cK
          + (S.A⁻¹).map cK * S.X.map cK * T * S.Y.map cK * (S.A⁻¹).map cK) k i
        - ∑ z : S.Z, v z * (T * S.Y.map cK * (S.A⁻¹).map cK) z i
        - cK (∑ k : S.I₀, a k * S.A⁻¹ k i)
        = ∑ k : S.I₀, (v (S.e k) - cK (a k)) * cK (S.A⁻¹ k i)
          + ∑ k : S.I₀, v (S.e k) *
              ((S.A⁻¹).map cK * S.X.map cK * T * S.Y.map cK * (S.A⁻¹).map cK) k i
          - ∑ z : S.Z, v z * (T * S.Y.map cK * (S.A⁻¹).map cK) z i := by
      simp only [Matrix.add_apply, Matrix.map_apply, mul_add, Finset.sum_add_distrib, sub_mul,
        Finset.sum_sub_distrib, map_sum, map_mul]
      ring
    rw [e]
    refine Small.sub (Small.add (Small.sum _ fun k _ => ?_) (Small.sum _ fun k _ => ?_))
      (Small.sum _ fun z _ => ?_)
    · simpa using (hva k).mul (small_const (S.A⁻¹ k i))
    · simpa using (hvk k).mul (m2 k i)
    · simpa using (hv z).mul (m3 z i)

/-- The weighted residual `u⁰(j) = ∑_i (i - j) ℓ_i h_{i-j}` of the cap vector `(ℓ_c = 1, y)`. -/
noncomputable def weightedResidual (c : ℤ) (y : ℤ → HahnSeries ℤ LamK) (j : ℤ) :
    HahnSeries ℤ LamK :=
  cK (((c - j : ℤ) : LamK) * hK (c - j)) +
    ∑ i ∈ S.I₀ ∪ S.Z, cK ((i - j : ℤ) : LamK) * (y i * hnu (i - j))

/-- The weighted limit series `∑_{i ∈ I₀} (i - c) ℓ_{∞,i} z^{c-i}`, which is `-Θ_z l_∞`. -/
noncomputable def weightedLim (c : ℤ) : PowerSeries LamK :=
  ∑ i : S.I₀, PowerSeries.monomial (c - (i : ℤ)).toNat (((i : ℤ) - c : ℤ) * S.capLim c i)

/-- The equal-slot term carries the only `ν`, with coefficient zero. -/
theorem intCast_mul_hnu (i j : ℤ) (x : HahnSeries ℤ LamK) :
    cK ((i - j : ℤ) : LamK) * (x * hnu (i - j)) =
      cK ((i - j : ℤ) : LamK) * (x * cK (hK (i - j))) := by
  by_cases h : i - j = 0
  · rw [h]; simp
  · rw [hnu_of_ne h]

/-- The limiting forcing vanishes on a column of the cap that is not a cap row. -/
theorem capG_eq_zero {c : ℤ} (hdet : S.A.det ≠ 0) {j : ℤ} (hj : j ∈ S.C₀ ∪ S.Z)
    (hjr : j ∉ S.I₀ ∪ S.Z) : S.capG c j = 0 := by
  obtain ⟨y, hp, -, hlim⟩ := S.capVector_limit hdet c
  have h := S.capResidual_G hlim hjr
  rw [S.capResidual_zero hp hj, zero_sub] at h
  have h0 := h 0 (by norm_num)
  rw [coeff_neg] at h0
  have e : (cK (S.capG c j)).coeff 0 = S.capG c j := by
    change (HahnSeries.C (S.capG c j)).coeff 0 = _
    rw [HahnSeries.C_apply, coeff_single_same]
  rw [e] at h0
  exact neg_eq_zero.mp h0

/-- **`lem:boolean`, the upper weighted limit.**  Over the return setup with the core of the cap
and units `ZR`, the projection of the weighted residual `u⁰` tends to `(i - c) ℓ_{∞,i}` on the core
rows and to `0` on the units; the weighted numerator `x_R⁰` tends to `-Θ_z l_∞`. -/
theorem upper_weighted_limit (hdet : S.A.det ≠ 0) (c : ℤ) (ZR : Finset ℤ)
    (hIZ : Disjoint S.I₀ ZR) (hCZ : Disjoint S.C₀ ZR) :
    ∃ y : ℤ → HahnSeries ℤ LamK, S.IsProj (capRhs c) y ∧
      ∃ yR : ℤ → HahnSeries ℤ LamK,
        (S.retSetup ZR hIZ hCZ).IsProj (S.weightedResidual c y) yR ∧
        (∀ y', (S.retSetup ZR hIZ hCZ).IsProj (S.weightedResidual c y) y' → y' = yR) ∧
        (∀ z ∈ ZR, Small 1 (yR z)) ∧
        (∀ i : S.I₀, Small 1 (yR i - cK ((((i : ℤ) - c : ℤ) : LamK) * S.capLim c i))) ∧
        WeightedLimit ((S.retSetup ZR hIZ hCZ).numer c yR) (S.weightedLim c) := by
  set R := S.retSetup ZR hIZ hCZ with hR
  obtain ⟨y, hp, -, hlim⟩ := S.capVector_limit hdet c
  have hRdet : R.A.det ≠ 0 := hdet
  have hy0 : ∀ i ∈ S.I₀ ∪ S.Z, Small 0 (y i) := fun i hi => by
    have e : y i = (y i - cK (S.capLim c i)) + cK (S.capLim c i) := by ring
    rw [e]; exact ((hlim i hi).mono (by norm_num)).add (small_const _)
  -- `u⁰` is `O(1)` on every column
  have hO : ∀ j, Small 0 (S.weightedResidual c y j) := fun j => by
    unfold weightedResidual
    refine Small.add (small_const _) (Small.sum _ fun i hi => ?_)
    rw [intCast_mul_hnu]
    simpa using (small_const ((i - j : ℤ) : LamK)).mul
      ((hy0 i hi).mul (small_const (hK (i - j))))
  -- the core-column limit `a_k = ∑_{i ∈ I₀} (i - c) ℓ_{∞,i} A_{i k}`
  set a : S.I₀ → LamK := fun k =>
    ∑ i : S.I₀, ((((i : ℤ) - c : ℤ) : LamK) * S.capLim c i) * S.A i k with ha
  have hva : ∀ k : R.I₀, Small 1 (S.weightedResidual c y (R.e k) - cK (a k)) := fun k => by
    change Small 1 (S.weightedResidual c y (S.e k : ℤ) - cK (a k))
    set j : ℤ := (S.e k : ℤ) with hj
    have hjC : j ∈ S.C₀ ∪ S.Z := Finset.mem_union_left _ (S.e k).2
    have hjr : j ∉ S.I₀ ∪ S.Z := by
      intro h
      rcases Finset.mem_union.mp h with h | h
      · exact Finset.disjoint_left.mp S.hIC h (S.e k).2
      · exact Finset.disjoint_left.mp S.hCZ (S.e k).2 h
    have hG := S.capG_eq_zero (c := c) hdet hjC hjr
    -- the limit of `u⁰(j)` differs from `a_k` by `(c - j) G_j = 0`
    have hlimj : ((c - j : ℤ) : LamK) * hK (c - j) +
        ∑ i ∈ S.I₀ ∪ S.Z, ((i - j : ℤ) : LamK) * (S.capLim c i * hK (i - j)) = a k := by
      have e1 : ∑ i ∈ S.I₀ ∪ S.Z, ((i - j : ℤ) : LamK) * (S.capLim c i * hK (i - j)) =
          ∑ i ∈ S.I₀ ∪ S.Z, ((i - c : ℤ) : LamK) * (S.capLim c i * hK (i - j)) +
            ((c - j : ℤ) : LamK) * ∑ i ∈ S.I₀ ∪ S.Z, S.capLim c i * hK (i - j) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by push_cast; ring
      have e2 : ∑ i ∈ S.I₀ ∪ S.Z, ((i - c : ℤ) : LamK) * (S.capLim c i * hK (i - j)) = a k := by
        rw [Finset.sum_union S.hIZ]
        have hz0 : ∑ i ∈ S.Z, ((i - c : ℤ) : LamK) * (S.capLim c i * hK (i - j)) = 0 :=
          Finset.sum_eq_zero fun z hz => by
            have : z ∉ S.I₀ := fun h => Finset.disjoint_left.mp S.hIZ h hz
            simp [capLim, this]
        rw [hz0, add_zero, ha, ← Finset.sum_coe_sort S.I₀]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show S.A i k = hK (i - j) from rfl]
        ring
      have hGj : hK (c - j) + ∑ i ∈ S.I₀ ∪ S.Z, S.capLim c i * hK (i - j) = 0 := hG
      rw [e1, e2]
      linear_combination ((c - j : ℤ) : LamK) * hGj
    rw [← hlimj]
    unfold weightedResidual
    have e3 : cK (((c - j : ℤ) : LamK) * hK (c - j)) +
          ∑ i ∈ S.I₀ ∪ S.Z, cK ((i - j : ℤ) : LamK) * (y i * hnu (i - j)) -
        cK (((c - j : ℤ) : LamK) * hK (c - j) +
          ∑ i ∈ S.I₀ ∪ S.Z, ((i - j : ℤ) : LamK) * (S.capLim c i * hK (i - j))) =
        ∑ i ∈ S.I₀ ∪ S.Z, cK ((i - j : ℤ) : LamK) *
          ((y i - cK (S.capLim c i)) * cK (hK (i - j))) := by
      rw [Finset.sum_congr rfl fun i _ => intCast_mul_hnu i j (y i)]
      simp only [map_add, map_sum, map_mul]
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e3]
    refine Small.sum _ fun i hi => ?_
    simpa using (small_const ((i - j : ℤ) : LamK)).mul ((hlim i hi).mul (small_const (hK (i - j))))
  obtain ⟨yR, hpR, huR, hzR, hiR⟩ :=
    R.proj_core_limit hRdet (S.weightedResidual c y) a hva fun z => hO z
  -- `∑_k a_k (A⁻¹)_{k i} = (i - c) ℓ_{∞,i}`
  have hinv : ∀ i : S.I₀,
      ∑ k : S.I₀, a k * S.A⁻¹ k i = (((i : ℤ) - c : ℤ) : LamK) * S.capLim c i := fun i => by
    set w : S.I₀ → LamK := fun i => (((i : ℤ) - c : ℤ) : LamK) * S.capLim c i with hw
    have hAA : S.A * S.A⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
    have h1 : Matrix.vecMul (Matrix.vecMul w S.A) S.A⁻¹ = w := by
      rw [Matrix.vecMul_vecMul, hAA, Matrix.vecMul_one]
    have h2 := congrFun h1 i
    simpa [Matrix.vecMul, dotProduct, ha, hw] using h2
  refine ⟨y, hp, yR, hpR, huR, fun z hz => hzR ⟨z, hz⟩, fun i => ?_, ?_⟩
  · have := hiR i
    change Small 1 (yR i - cK (∑ k, a k * S.A⁻¹ k i)) at this
    rwa [hinv i] at this
  · -- the numerator
    unfold WeightedLimit
    have e : R.numer c yR - PowerSeries.map cK (S.weightedLim c)
        = ∑ i : R.I₀, PowerSeries.monomial (c - (i : ℤ)).toNat
            (yR i - cK ((((i : ℤ) - c : ℤ) : LamK) * S.capLim c i))
          + ∑ z : R.Z, PowerSeries.monomial (c - (z : ℤ)).toNat (yR z) := by
      unfold numer weightedLim
      simp only [map_sum, map_monomial_cK, map_sub, Finset.sum_sub_distrib]
      abel
    rw [e]
    refine (smallPS_sum _ fun i _ => smallPS_monomial _ ?_).add
      (smallPS_sum _ fun z _ => smallPS_monomial _ (hzR z))
    have := hiR i
    change Small 1 (yR i - cK (∑ k, a k * S.A⁻¹ k i)) at this
    rwa [hinv i] at this

end ProjSetup

end SkewRibbonPeriod.Response
