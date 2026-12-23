-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Response/WeightedCore.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Response/WeightedCore.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Response/WeightedCore.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Response.WeightedLimit

/-!
# The weighted limit at a core-column anchor

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `lem:boolean`, the weighted limit `x_R⁰ → (c - σ) l_∞ - Θ_z l_∞` in the
second reference-core case `I₀ = J₀`, `C₀ = K₀ ∪ {σ}`, with `σ` outside both cap lists).

The return frame `R` has core rows `{c} ∪ I₀`, the top row of the cap together with its core rows,
and core columns among the cap columns `C₀` and the anchor `σ`.  The limiting cap vector
`ℓ = (ℓ_c = 1, ℓ_∞)` annihilates every cap column (`capG_eq_zero`), so `ℓ A_R = f e_σᵗ`.

* `upper_weighted_limit_core`: the projection of the weighted residual `u⁰` onto `R` tends to
  `(i - σ) ℓ_i` on the core rows and to `0` on the units; the weighted numerator
  `x_R⁰ = ∑ y_i z^{c-i}` tends to `∑_i (i - σ) ℓ_i z^{c-i} = (c - σ) l_∞ - Θ_z l_∞`
  (`weightedLimCore`).

**Differs from the paper's route.**  The paper writes
`u_L⁰(C₀) A₀⁻¹ → ℓ X_{J₀} - f e_σᵗ Y_{C₀} A₀⁻¹`; here the limit row
`a = ∑_i (i - j) ℓ_i h_{i-j}` is rewritten as `((i - σ) ℓ_i) A_R` plus `(σ - j) (ℓ A_R)_j`, which
vanishes column by column, before multiplying by `A_R⁻¹`.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open PowerSeries HahnSeries

namespace ProjSetup

variable (S : ProjSetup)

/-- The limiting cap vector with its top: `ℓ_c = 1`, `ℓ_i = ℓ_{∞,i}` otherwise. -/
noncomputable def topLim (c : ℤ) (i : ℤ) : LamK := if i = c then 1 else S.capLim c i

/-- The weighted limit series at a core-column anchor `σ`: `∑_i (i - σ) ℓ_i z^{c-i}` over the core
rows of the return frame. -/
noncomputable def weightedLimCore (c σ : ℤ) (R : ProjSetup) : PowerSeries LamK :=
  ∑ i : R.I₀, PowerSeries.monomial (c - (i : ℤ)).toNat (((i : ℤ) - σ : ℤ) * S.topLim c i)

/-- The limit of the weighted residual at a column `j`. -/
theorem weightedResidual_limit (c : ℤ) {y : ℤ → HahnSeries ℤ LamK}
    (hlim : ∀ i ∈ S.I₀ ∪ S.Z, Small 1 (y i - cK (S.capLim c i))) (j : ℤ) :
    Small 1 (S.weightedResidual c y j - cK (((c - j : ℤ) : LamK) * hK (c - j) +
      ∑ i ∈ S.I₀ ∪ S.Z, ((i - j : ℤ) : LamK) * (S.capLim c i * hK (i - j)))) := by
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

/-- A sum over `{c} ∪ I₀` against `topLim` is the top term plus the sum against `ℓ_∞` over the rows
of the cap. -/
theorem sum_topLim (c : ℤ) (hc : c ∉ S.I₀) (f : ℤ → LamK) :
    ∑ i ∈ insert c S.I₀, S.topLim c i * f i =
      f c + ∑ i ∈ S.I₀ ∪ S.Z, S.capLim c i * f i := by
  rw [Finset.sum_insert hc, Finset.sum_union S.hIZ]
  have hz : ∑ i ∈ S.Z, S.capLim c i * f i = 0 := Finset.sum_eq_zero fun z hz => by
    have : z ∉ S.I₀ := fun h => Finset.disjoint_left.mp S.hIZ h hz
    simp [capLim, this]
  have hI : ∑ i ∈ S.I₀, S.topLim c i * f i = ∑ i ∈ S.I₀, S.capLim c i * f i :=
    Finset.sum_congr rfl fun i hi => by
      have : i ≠ c := fun h => hc (h ▸ hi)
      simp [topLim, this]
  rw [hz, add_zero, hI]
  simp [topLim]

/-- **`lem:boolean`, the upper weighted limit at a core-column anchor.**  Let the return frame `R`
have core rows `{c} ∪ I₀` and every core column either a cap column or the anchor `σ`.  The
projection of the weighted residual `u⁰` onto `R` tends to `(i - σ) ℓ_i` on the core rows and to
`0` on the units, and the weighted numerator tends to `(c - σ) l_∞ - Θ_z l_∞`. -/
theorem upper_weighted_limit_core (hdet : S.A.det ≠ 0) (c σ : ℤ)
    (hlt : ∀ i ∈ S.I₀ ∪ S.Z, i < c) (R : ProjSetup) (hRdet : R.A.det ≠ 0)
    (hrows : R.I₀ = insert c S.I₀)
    (hcols : ∀ k : R.I₀, (R.e k : ℤ) ∈ S.C₀ ∨ (R.e k : ℤ) = σ) :
    ∃ y : ℤ → HahnSeries ℤ LamK, S.IsProj (capRhs c) y ∧
      ∃ yR : ℤ → HahnSeries ℤ LamK, R.IsProj (S.weightedResidual c y) yR ∧
        (∀ y', R.IsProj (S.weightedResidual c y) y' → y' = yR) ∧
        (∀ z : R.Z, Small 1 (yR z)) ∧
        (∀ i : R.I₀, Small 1 (yR i - cK ((((i : ℤ) - σ : ℤ) : LamK) * S.topLim c i))) ∧
        WeightedLimit (R.numer c yR) (S.weightedLimCore c σ R) := by
  obtain ⟨y, hp, -, hlim⟩ := S.capVector_limit hdet c
  have hcI : c ∉ S.I₀ := fun h => by have := hlt c (Finset.mem_union_left _ h); omega
  have hy0 : ∀ i ∈ S.I₀ ∪ S.Z, Small 0 (y i) := fun i hi => by
    have e : y i = (y i - cK (S.capLim c i)) + cK (S.capLim c i) := by ring
    rw [e]; exact ((hlim i hi).mono (by norm_num)).add (small_const _)
  have hO : ∀ j, Small 0 (S.weightedResidual c y j) := fun j => by
    unfold weightedResidual
    refine Small.add (small_const _) (Small.sum _ fun i hi => ?_)
    rw [intCast_mul_hnu]
    simpa using (small_const ((i - j : ℤ) : LamK)).mul
      ((hy0 i hi).mul (small_const (hK (i - j))))
  have hsumI : ∀ f : ℤ → LamK, ∑ i : R.I₀, f i = ∑ i ∈ insert c S.I₀, f i := fun f => by
    rw [Finset.sum_coe_sort R.I₀ f, hrows]
  -- the limit row on the core columns of `R`
  set w : R.I₀ → LamK := fun i => (((i : ℤ) - σ : ℤ) : LamK) * S.topLim c i with hw
  set a : R.I₀ → LamK := fun k => ∑ i : R.I₀, w i * R.A i k with ha
  -- `ℓ A_R` vanishes on the cap columns
  have hG : ∀ k : R.I₀, (R.e k : ℤ) ∈ S.C₀ →
      ∑ i : R.I₀, S.topLim c i * hK ((i : ℤ) - (R.e k : ℤ)) = 0 := fun k hk => by
    have hjr : (R.e k : ℤ) ∉ S.I₀ ∪ S.Z := by
      intro h
      rcases Finset.mem_union.mp h with h | h
      · exact Finset.disjoint_left.mp S.hIC h hk
      · exact Finset.disjoint_left.mp S.hCZ hk h
    have h0 := S.capG_eq_zero (c := c) hdet (Finset.mem_union_left _ hk) hjr
    rw [hsumI (fun i => S.topLim c i * hK (i - (R.e k : ℤ))), sum_topLim S c hcI]
    exact h0
  have hva : ∀ k : R.I₀, Small 1 (S.weightedResidual c y (R.e k) - cK (a k)) := fun k => by
    set j : ℤ := (R.e k : ℤ) with hj
    have h1 := S.weightedResidual_limit c hlim j
    -- the limit equals `a k`
    have hsum : ((c - j : ℤ) : LamK) * hK (c - j) +
        ∑ i ∈ S.I₀ ∪ S.Z, ((i - j : ℤ) : LamK) * (S.capLim c i * hK (i - j)) =
        ∑ i : R.I₀, (((i : ℤ) - j : ℤ) : LamK) * (S.topLim c i * hK ((i : ℤ) - j)) := by
      rw [hsumI (fun i => ((i - j : ℤ) : LamK) * (S.topLim c i * hK (i - j)))]
      have := sum_topLim S c hcI (fun i => ((i - j : ℤ) : LamK) * hK (i - j))
      simp only [mul_left_comm (S.topLim c _), mul_left_comm (S.capLim c _)] at this ⊢
      rw [this]
    have hak : ∑ i : R.I₀, (((i : ℤ) - j : ℤ) : LamK) * (S.topLim c i * hK ((i : ℤ) - j)) =
        a k := by
      have hsplit : ∑ i : R.I₀, (((i : ℤ) - j : ℤ) : LamK) * (S.topLim c i * hK ((i : ℤ) - j)) =
          a k + ((σ - j : ℤ) : LamK) * ∑ i : R.I₀, S.topLim c i * hK ((i : ℤ) - j) := by
        rw [ha, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [hw, show R.A i k = hK ((i : ℤ) - j) from rfl]
        push_cast; ring
      rw [hsplit]
      rcases hcols k with hk | hk
      · rw [hG k hk, mul_zero, add_zero]
      · rw [← hj] at hk; rw [hk, sub_self]; simp
    rw [hsum, hak] at h1
    exact h1
  obtain ⟨yR, hpR, huR, hzR, hiR⟩ := R.proj_core_limit hRdet (S.weightedResidual c y) a hva
    fun z => hO z
  have hinv : ∀ i : R.I₀, ∑ k : R.I₀, a k * R.A⁻¹ k i = w i := fun i => by
    have hAA : R.A * R.A⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hRdet)
    have h1 : Matrix.vecMul (Matrix.vecMul w R.A) R.A⁻¹ = w := by
      rw [Matrix.vecMul_vecMul, hAA, Matrix.vecMul_one]
    have h2 := congrFun h1 i
    simpa [Matrix.vecMul, dotProduct, ha] using h2
  have hi : ∀ i : R.I₀, Small 1 (yR i - cK (w i)) := fun i => by
    have := hiR i
    rwa [hinv i] at this
  refine ⟨y, hp, yR, hpR, huR, hzR, hi, ?_⟩
  unfold WeightedLimit
  have e : R.numer c yR - PowerSeries.map cK (S.weightedLimCore c σ R)
      = ∑ i : R.I₀, PowerSeries.monomial (c - (i : ℤ)).toNat (yR i - cK (w i))
        + ∑ z : R.Z, PowerSeries.monomial (c - (z : ℤ)).toNat (yR z) := by
    unfold numer weightedLimCore
    simp only [map_sum, map_monomial_cK, map_sub, Finset.sum_sub_distrib, hw]
    abel
  rw [e]
  exact (smallPS_sum _ fun i _ => smallPS_monomial _ (hi i)).add
    (smallPS_sum _ fun z _ => smallPS_monomial _ (hzR z))

end ProjSetup

end SkewRibbonPeriod.Response
